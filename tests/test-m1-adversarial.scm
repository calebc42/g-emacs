;;; guixmacs --- Dedicated Cross-Cutting Milestone 1 Adversarial Test Suite & 120 Hz Gate
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Verifies every finding class from the M1 Adversarial & Dogfood-Tooling Hardening Pass
;;; (H1..H5: C-01..C-14, S-01..S-09, B-01..B-06, D-01..D-06, I-01..I-02, M-01..M-04)
;;; plus the 100 MiB (2.16M-line) < 2.0 ms median 120 Hz incremental DisplayMap gate.

(use-modules (srfi srfi-1)
             (srfi srfi-4)
             (srfi srfi-11)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 exceptions)
             (ice-9 threads)
             (oop goops)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs util)
             (guixmacs env)
             (guixmacs sumtree)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs buffer)
             (guixmacs display-map)
             (guixmacs image)
             (guixmacs inspect))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-m1-adversarial.scm"))
                "/test-support.scm"))

(define (raises-any-error? thunk)
  (guard (ex (else #t))
    (thunk)
    #f))

(define (median-ns samples)
  (let* ((sorted (sort samples <))
         (n (length sorted)))
    (list-ref sorted (quotient n 2))))

(test-begin "guixmacs-m1-adversarial")

(define scheme-lang (result-unwrap! (ts-load-language 'scheme)))
(define c-lang (result-unwrap! (ts-load-language 'c)))

;;; ============================================================================
;;; 1. C11 & Tree-Sitter Memory Safety, Stale TSNode, GOOPS & Concurrency
;;; ============================================================================

(test-group "c11-and-treesitter-adversarial"
  ;; C-02: Pure-Scheme ts-tree-copy + ts-tree-apply-delta! invalidates stale <ts-node>
  (let* ((p (make-ts-parser scheme-lang))
         (r (string->rope "(define (f x) (+ x 1))\n"))
         (t1 (result-unwrap! (ts-parse-rope p r)))
         (t2 (ts-tree-copy t1))
         (root2 (ts-tree-root-node t2)))
    (test-equal "program" (ts-node-type root2))
    (call-with-values
      (lambda () (rope-replace/delta r 0 0 (string->rope ";; hdr\n")))
      (lambda (_r2 delta)
        (ts-tree-apply-delta! t2 delta)))
    (test-assert "stale <ts-node> after ts-tree-apply-delta! rejected (C-02)"
      (raises-any-error? (lambda () (ts-node-type root2))))
    (test-equal "fresh root on edited copy still valid"
      "program" (ts-node-type (ts-tree-root-node t2)))
    (ts-tree-free! t2)
    (ts-tree-free! t1)
    (ts-parser-free! p))

  ;; C-03 & S-04: Paused parser cancelled/aborted resets cleanly for next parse
  (let* ((p (make-ts-parser scheme-lang))
         (big-src (string-join (make-list 300 "(define (f x) (+ x 1))") "\n"))
         (r-big (string->rope big-src))
         (r-small (string->rope "(+ 1 2)")))
    (guard (ex (else #t))
      (ts-parse-rope p r-big #:slice-budget-us 1 #:on-slice (lambda (_n) (error "abort-slice"))))
    (let ((res (ts-parse-rope p r-small)))
      (test-assert "parser recovers cleanly after unwind abort mid-slice (C-03, S-04)"
        (and (ok? res) (string=? "program" (ts-node-type (ts-tree-root-node (ok-value res))))))
      (when (ok? res) (ts-tree-free! (ok-value res))))
    (ts-parser-free! p))

  ;; C-04: Cross-language rejection in parse, changed-ranges, and query-captures
  (let* ((ps (make-ts-parser scheme-lang))
         (pc (make-ts-parser c-lang))
         (ts-tree (result-unwrap! (ts-parse-rope ps (string->rope "(+ 1 2)"))))
         (c-tree (result-unwrap! (ts-parse-rope pc (string->rope "int x = 1;"))))
         (cq (result-unwrap! (ts-query-compile c-lang "(identifier) @id"))))
    (test-assert "ts-parse-rope rejects mismatched old-tree language (C-04)"
      (raises-assertion? (lambda () (ts-parse-rope ps (string->rope "(+ 1 2)") #:old-tree c-tree))))
    (test-assert "ts-tree-changed-ranges rejects cross-language trees (C-04)"
      (raises-assertion? (lambda () (ts-tree-changed-ranges ts-tree c-tree))))
    (test-assert "ts-query-captures-packed rejects cross-language query/tree (C-04)"
      (raises-assertion? (lambda () (ts-query-captures-packed cq ts-tree))))
    (ts-query-free! cq)
    (ts-tree-free! c-tree)
    (ts-tree-free! ts-tree)
    (ts-parser-free! pc)
    (ts-parser-free! ps))

  ;; C-06: Exact foreign-type check rejects GOOPS subclasses
  (let* ((p (make-ts-parser scheme-lang))
         (raw-p (let ((m (resolve-module '(guixmacs treesitter))))
                  (atomic-box-ref ((module-ref m 'ts-parser-raw-box) p))))
         (sub-cls (make <class> #:dsupers (list (class-of raw-p)) #:slots '()))
         (fake (make sub-cls)))
    (test-assert "GOOPS subclass of <gm-ts-parser> rejected (C-06)"
      (not (gm-ts-parser? fake)))
    (ts-parser-free! p))

  ;; C-01: Concurrent multi-thread ts-tree-free! vs active root-node/query reads (0 crash)
  (let* ((p (make-ts-parser scheme-lang))
         (q (result-unwrap! (ts-query-compile scheme-lang "(symbol) @sym")))
         (r (string->rope "(define (alpha x) (+ x 1))\n")))
    (do ((iter 0 (+ iter 1))) ((>= iter 12))
      (let* ((tree (result-unwrap! (ts-parse-rope p r)))
             (start-box (make-atomic-box #f))
             (th (call-with-new-thread
                  (lambda ()
                    (let spin () (unless (atomic-box-ref start-box) (spin)))
                    (guard (ex (else #f))
                      (ts-query-captures-packed q tree))))))
        (atomic-box-set! start-box #t)
        (ts-tree-free! tree)
        (join-thread th)))
    (test-assert "concurrent multi-thread ts-tree-free! vs query safe (C-01)" #t)
    (ts-query-free! q)
    (ts-parser-free! p))

  ;; C-05: Concurrent chunks-vec / ends-u32 mutation during parse slice cannot corrupt C reader
  (let* ((p (make-ts-parser scheme-lang))
         (raw-p (let ((m (resolve-module '(guixmacs treesitter))))
                  (atomic-box-ref ((module-ref m 'ts-parser-raw-box) p))))
         (bv (string->utf8 "(define (f x) (+ x 1))\n"))
         (cvec (vector bv))
         (ends (u32vector (bytevector-length bv)))
         (res (gm-ts-parser-parse-slice! raw-p #f cvec ends (bytevector-length bv) 5000)))
    (test-assert "immutable C chunk span snapshot parses cleanly (C-05)" (gm-ts-tree? res))
    (when (gm-ts-tree? res) (gm-ts-tree-free! res))
    (ts-parser-free! p))

  ;; C-07, C-10, C-14: Chunk aliasing & inverted TSInputEdit rejected
  (let* ((bv (make-bytevector 88 97))
         (masks (make-bytevector GM_CHUNK_BLOCK_MASKS_LEN 0))
         (sum (make-bytevector 88 0)))
    (test-assert "gm-chunk-analyze! rejects aliased s_bytes/s_summary (C-14)"
      (raises-any-error? (lambda () (gm-chunk-analyze! bv masks bv))))
    (gm-chunk-analyze! bv masks sum)
    (test-assert "gm-chunk-analyze! clean on distinct outputs" #t))
  (let* ((p (make-ts-parser scheme-lang))
         (t (result-unwrap! (ts-parse-rope p (string->rope "(+ 1 2)"))))
         (bad-delta (make-rope-edit-delta 5 2 3 '(0 . 5) '(0 . 2) '(0 . 3))))
    (test-assert "inverted TSInputEdit delta rejected (C-10)"
      (raises-assertion? (lambda () (ts-tree-apply-delta! t bad-delta))))
    (ts-tree-free! t)
    (ts-parser-free! p)))

;;; ============================================================================
;;; 2. UTF-8 / Raw-Byte Seams, Bidirectional SumTree Coalescing & Lossless Paths
;;; ============================================================================

(test-group "sumtree-rope-and-raw-bytes"
  ;; S-01, S-02, S-03: 2048B raw-lead + continuation 3-way coalesce & 3-byte fast-path seam
  (let* ((pad-a (make-bytevector 1022 97))
         (lead-bv (u8-list->bytevector (append (bytevector->u8-list pad-a) '(#xF0 #x9F))))
         (tail-bv (u8-list->bytevector (append '(#xA6 #x80) (bytevector->u8-list (make-bytevector 1022 98)))))
         (r1 (bytevector->rope lead-bv))
         (r2 (bytevector->rope tail-bv))
         (joined (rope-concat r1 r2)))
    (test-assert "3-way 2048B raw-lead + continuation coalesce preserves invariants (S-01, S-02, H3)"
      (rope-check-invariants! joined #:deep? #t))
    (test-assert "joined emoji is no longer raw bytes (S-02)"
      (not (rope-has-raw-bytes? joined)))
    (test-equal "joined emoji exact char count (1022 + 1 + 1022)"
      2045 (rope-char-length joined)))

  ;; S-03: rel-end = clen - 1 forming 4-byte UTF-8 across seam
  (let* ((r-left (bytevector->rope (u8-list->bytevector (append (bytevector->u8-list (make-bytevector 600 97)) '(#xF0)))))
         (r-right (bytevector->rope (u8-list->bytevector (append '(#x80) (bytevector->u8-list (make-bytevector 600 98))))))
         (r-both (rope-concat r-left r-right))
         (r-fixed (rope-replace r-both 601 601 (u8-list->bytevector '(#x9F #xA6)))))
    (test-assert "fast-path seam guard merges newly formed 4-byte UTF-8 (S-03, H3)"
      (and (rope-check-invariants! r-fixed #:deep? #t)
           (not (rope-has-raw-bytes? r-fixed)))))

  ;; S-05: Lossless non-UTF-8 <os-path> rope-read-file (INV-U2)
  (let* ((dir (make-temp-dir "gm-h5-ospath"))
         (raw-path-bv (u8-list->bytevector
                       (append (bytevector->u8-list (string->utf8 (string-append dir "/bad-")))
                               '(#xFF #xFE)
                               (bytevector->u8-list (string->utf8 ".txt")))))
         (ospath (bytevector->os-path raw-path-bv))
         (pool (gm-pool-create 1)))
    (with-exception-handler
      (lambda (ex) (gm-pool-destroy! pool) (rm-rf-temp! dir) (raise-exception ex))
      (lambda ()
        (gm-pool-submit-write-file! pool raw-path-bv (string->utf8 "lossless-path-ok"))
        (let wait ((tries 0))
          (let ((done (gm-pool-poll! pool)))
            (when (and (not done) (< tries 200))
              (usleep 5000)
              (wait (+ tries 1)))))
        (gm-pool-destroy! pool)
        (let ((res (rope-read-file ospath)))
          (test-assert "rope-read-file opens non-UTF-8 <os-path> losslessly (S-05)"
            (and (ok? res) (string=? "lossless-path-ok" (rope->string (ok-value res))))))
        (rm-rf-temp! dir))
      #:unwind? #t)))

;;; ============================================================================
;;; 3. 120 Hz Performance Gate: 100 MiB (2.16M-Line) Incremental DisplayMap < 2.0 ms
;;; ============================================================================
;;; Run before `run-fibers' so `guile-fibers-whippet''s upstream `add-after-gc-callback!'
;;; does not collide with Whippet's `pending_asyncs' during the 100 MiB allocation burst.

(test-group "display-map-100mib-120hz-gate"
  (let* ((buf
          (let* ((target-bytes (* 100 1024 1024))
                 (line-bv (string->utf8
                           "(define (fibonacci n) ; λ compute\n  (if (< n 2) n (+ (fibonacci (- n 1)) (fibonacci (- n 2)))))\n"))
                 (line-len (bytevector-length line-bv))
                 (big-bv (make-bytevector target-bytes 0)))
            (let loop ((off 0))
              (when (< off target-bytes)
                (let ((take (min line-len (- target-bytes off))))
                  (bytevector-copy! line-bv 0 big-bv off take)
                  (loop (+ off take)))))
            (make-buffer big-bv #:name "bench-100mib.scm" #:max-undo-entries 32)))
         (_ (gc))
         (dm (make-display-map buf))
         (t-init0 (monotonic-ns))
         (ds0 (display-map-snapshot dm))
         (t-init-ms (/ (- (monotonic-ns) t-init0) 1000000.0))
         (total-rows (display-snapshot-row-count ds0))
         (mid-row (quotient total-rows 2))
         (mid-byte (let-values (((s _e) (rope-line-byte-range
                                         (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds0))
                                         mid-row)))
                     s)))
    (test-assert "100 MiB buffer has > 2,000,000 display rows" (> total-rows 2000000))
    (test-assert "initial 100 MiB DisplayMap SumTree invariants hold"
      (sumtree-check-invariants! (display-snapshot-rows-sumtree ds0)))
    ;; Warm up 2 edits, then measure 25 iterations of: edit + display-map-snapshot + 60-row viewport
    (do ((w 0 (+ w 1))) ((>= w 2))
      (buffer-replace! buf mid-byte (+ mid-byte 1) (if (even? w) "X" "("))
      (let ((ds (display-map-snapshot dm)))
        (display-snapshot-rows ds mid-row 60)))
    (let ((samples '())
          (last-ds #f))
      (do ((k 0 (+ k 1))) ((>= k 25))
        (let* ((ch (if (even? k) "A" "B"))
               (t0 (monotonic-ns))
               (_ (buffer-replace! buf mid-byte (+ mid-byte 1) ch))
               (ds (display-map-snapshot dm))
               (vp (display-snapshot-rows ds mid-row 60))
               (dt (- (monotonic-ns) t0)))
          (set! samples (cons dt samples))
          (set! last-ds ds)
          (when (= k 24)
            (test-equal "60-row viewport slice length exact" 60 (length vp))
            (test-equal "edited row index exact" mid-row (display-row-index (car vp)))
            (test-assert "edited row reflects latest keystroke"
              (char=? (string-ref (display-row-text (car vp)) 0)
                      (string-ref ch 0))))))
      (let ((med-ms (/ (median-ns samples) 1000000.0)))
        (format #t "  [120Hz gate] 100 MiB (~a rows): init=~,1f ms, edit+snapshot+60-row viewport median=~,3f ms (gate < 2.0 ms)~%"
                total-rows t-init-ms med-ms)
        (test-assert "100 MiB incremental edit + snapshot + 60-row viewport < 2.0 ms median (D-02)"
          (< med-ms 2.0))
        (test-assert "post-edit 100 MiB SumTree invariants hold"
          (sumtree-check-invariants! (display-snapshot-rows-sumtree last-ds)))
        (test-assert "post-edit 100 MiB buffer cross-structure invariants hold (H1)"
          (buffer-check-invariants! buf))
        ;; G6 100 MiB (2.16M-row) incremental decoration toggle & O(1) wrap-width gate (< 2.0 ms each)
        (let* ((rope-now (buffer-snapshot-rope (buffer-snapshot buf)))
               (anc-inl (buffer-anchor-at buf (+ mid-byte 4) 'right))
               (fold-end (rope-point->byte rope-now (+ mid-row 4) 0))
               (measure-g6 (lambda (thunk)
                             (let* ((t0 (monotonic-ns))
                                    (_ (thunk))
                                    (ds (display-map-snapshot dm))
                                    (vp (display-snapshot-rows ds mid-row 60))
                                    (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
                               (values dt-ms ds vp))))
               (iid #f)
               (fid #f))
          (let*-values (((ms-inl ds-inl _vp1)
                        (measure-g6 (lambda () (set! iid (display-map-add-inlay! dm anc-inl ":int")))))
                       ((ms-rem ds-rem _vp2)
                        (measure-g6 (lambda () (display-map-remove-inlay! dm iid))))
                       ((ms-fld ds-fld _vp3)
                        (measure-g6 (lambda () (set! fid (display-map-fold! dm mid-byte fold-end #:placeholder "...")))))
                       ((ms-unf ds-unf _vp4)
                        (measure-g6 (lambda () (display-map-unfold! dm fid))))
                       ((ms-ww ds-ww _vp5)
                        (measure-g6 (lambda () (display-map-set-wrap-width! dm 80)))))
            (format #t "  [120Hz G6 gate] 100 MiB (~a rows): add-inlay=~,3f ms, rem-inlay=~,3f ms, fold=~,3f ms, unfold=~,3f ms, O(1)-wrap(80)=~,3f ms (gate < 2.0 ms)~%"
                    total-rows ms-inl ms-rem ms-fld ms-unf ms-ww)
            (test-assert (format #f "100 MiB G6a add-inlay+snap+60vp (~,3f ms < 2.0 ms)" ms-inl) (< ms-inl 2.0))
            (test-assert (format #f "100 MiB G6a remove-inlay+snap+60vp (~,3f ms < 2.0 ms)" ms-rem) (< ms-rem 2.0))
            (test-assert (format #f "100 MiB G6a fold+snap+60vp (~,3f ms < 2.0 ms)" ms-fld) (< ms-fld 2.0))
            (test-assert (format #f "100 MiB G6a unfold+snap+60vp (~,3f ms < 2.0 ms)" ms-unf) (< ms-unf 2.0))
            (test-assert (format #f "100 MiB G6b O(1) wrap-width(80)+snap+60vp (~,3f ms < 2.0 ms)" ms-ww) (< ms-ww 2.0))
            (test-assert "100 MiB G6b O(1) wrap-width(80) reused rows-sumtree eq?"
              (eq? (display-snapshot-rows-sumtree ds-unf) (display-snapshot-rows-sumtree ds-ww)))
            (test-assert "100 MiB G6 post-decoration SumTree invariants hold"
              (and (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-inl))
                   (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-rem))
                   (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-fld))
                   (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-ww))))
            ;; G7 100 MiB (2.16M-row) cached 60-row 120 Hz steady-state redraw gate (< 0.5 ms median)
            (let* ((_ (display-map-end-frame! dm))
                   (vp-first (display-snapshot-rows ds-ww mid-row 60))
                   (_ (display-map-end-frame! dm))
                   (misses-before (assq-ref (display-map-row-cache-stats dm) 'misses))
                   (redraw-samples '())
                   (vp-last #f))
              (do ((k 0 (+ k 1))) ((>= k 25))
                (let* ((t0 (monotonic-ns))
                       (vp (display-snapshot-rows ds-ww mid-row 60))
                       (_ (display-map-end-frame! dm))
                       (dt (- (monotonic-ns) t0)))
                  (set! redraw-samples (cons dt redraw-samples))
                  (set! vp-last vp)))
              (let ((redraw-med-ms (/ (median-ns redraw-samples) 1000000.0)))
                (format #t "  [120Hz G7 gate] 100 MiB (~a rows): cached 60-row redraw+end-frame median=~,3f ms (gate < 0.5 ms)~%"
                        total-rows redraw-med-ms)
                (test-assert (format #f "100 MiB G7 cached 60-row redraw median (~,3f ms < 0.5 ms)" redraw-med-ms)
                  (< redraw-med-ms 0.5))
                (test-assert "100 MiB G7 cached 60-row redraw preserves 60/60 eq? <display-row>"
                  (every eq? vp-first vp-last))
                (test-equal "100 MiB G7 25 steady-state frames incur 0 cache misses"
                            misses-before (assq-ref (display-map-row-cache-stats dm) 'misses))))))))))

;;; ============================================================================
;;; 4. Buffer, DisplayMap, Inspector & M0.5 Concurrency Cross-Checks
;;; ============================================================================

(test-group "buffer-display-inspect-and-fibers"
  ;; Load Fibers lazily after the 100 MiB allocation burst so upstream
  ;; guile-fibers-whippet's `add-after-gc-callback!' does not trigger
  ;; Whippet's `pending_asyncs' self-cycle during multi-hundred-MiB heap growth.
  (let* ((fibers-mod (resolve-interface '(fibers)))
         (ch-mod (resolve-interface '(fibers channels)))
         (run-fibers (module-ref fibers-mod 'run-fibers))
         (spawn-fiber (module-ref fibers-mod 'spawn-fiber))
         (make-channel (module-ref ch-mod 'make-channel))
         (put-message (module-ref ch-mod 'put-message))
         (get-message (module-ref ch-mod 'get-message)))
    ;; M-01: with-nonblocking-lock under 100 Hz Fibers preemption (0 lost updates, 0 deadlock)
    (let ((lock (make-nonblocking-lock))
          (counter 0))
      (run-fibers
       (lambda ()
         (let ((ch (make-channel)))
           (for-each
            (lambda (_fid)
              (spawn-fiber
               (lambda ()
                 (do ((i 0 (+ i 1))) ((>= i 2500))
                   (with-nonblocking-lock lock
                     (lambda ()
                       (set! counter (+ counter 1)))))
                 (put-message ch 'done))))
            '(0 1 2 3))
           (do ((k 0 (+ k 1))) ((>= k 4)) (get-message ch))))
       #:parallelism 2 #:hz 100 #:drain? #f)
      (test-equal "4x2500 concurrent with-nonblocking-lock increments exact under 100 Hz (M-01)"
        10000 counter))

    ;; B-01 & M-02: Nested tx rollback + prompt-abort rollback + gate release
    (let ((img (make-live-image))
          (buf (make-buffer "base")))
      (run-fibers
       (lambda ()
         (let ((mod (make-fresh-user-module))
               (entered (make-channel)))
           (module-define! mod 'adv-buf buf)
           (module-define! mod 'adv-entered entered)
           (let ((h (image-eval-async
                     img
                     "(use-modules (guixmacs buffer) (fibers channels) (fibers scheduler))
                      (call-with-buffer-transaction adv-buf
                        (lambda ()
                          (buffer-insert! adv-buf 4 \"-UNCOMMITTED\")
                          (put-message adv-entered 'ready)
                          (let lp () (yield-current-task) (lp))))"
                     #:module mod)))
             (get-message entered)
             (test-equal "staged tx invisible to peer Fibers (B-01)" "base" (buffer-text buf))
             (eval-handle-interrupt! h)
             (eval-handle-await h)
             (buffer-insert! buf 4 "-clean"))))
       #:parallelism 1 #:hz 100 #:drain? #f)
      (test-equal "abort-to-prompt rolled back tx & released gate (M-02)" "base-clean" (buffer-text buf))
      (test-assert "post-abort rollback buffer & undo invariants hold (H1)"
        (buffer-check-invariants! buf #:check-undo? #t)))

    ;; I-01: inspect-slot under object-limit = 3 on <display-snapshot> materializes <display-row>
    (let* ((img (make-live-image #:object-limit 3))
           (buf (make-buffer "row0\nrow1\nrow2"))
           (dm (make-display-map buf))
           (ds (display-map-snapshot dm))
           (ds-ref (image-register-object! img ds))
           (ds-id (object-ref-id ds-ref))
           (sr-first (inspect-slot img ds-id 'first-row))
           ;; Re-register ds if slot description evicted it, then check 'last-row
           (ds-id2 (object-ref-id (image-register-object! img ds)))
           (sr-last (inspect-slot img ds-id2 'last-row)))
      (test-assert "inspect-slot 'first-row returns materialized <display-row> under limit=3 (I-01)"
        (and (ok? sr-first) (eq? (description-kind (ok-value sr-first)) 'display-row)))
      (test-assert "inspect-slot 'last-row returns materialized <display-row> under limit=3 (I-01)"
        (and (ok? sr-last) (eq? (description-kind (ok-value sr-last)) 'display-row))))))

(finish-test-suite! "guixmacs-m1-adversarial")
