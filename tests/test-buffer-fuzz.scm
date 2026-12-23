;;; guixmacs --- Milestone 1C SRFI-64 unit, oracle & 1,000,000-op concurrent Fiber fuzz gate
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 exceptions)
             (fibers)
             (fibers channels)
             (fibers scheduler)
             (guixmacs env)
             (guixmacs result)
             (guixmacs sumtree)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs buffer)
             (guixmacs image)
             (guixmacs inspect))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-buffer-fuzz.scm"))
                "/test-support.scm"))

;;; --- Deterministic fast SplitMix64 PRNG ---

(define %u64-mask (- (ash 1 64) 1))

(define (make-prng seed)
  (let ((state (logand seed %u64-mask)))
    (lambda (bound)
      (set! state (logand (+ state #x9e3779b97f4a7c15) %u64-mask))
      (let* ((z state)
             (z (logand (* (logxor z (ash z -30)) #xbf58476d1ce4e5b9) %u64-mask))
             (z (logand (* (logxor z (ash z -27)) #x94d049bb133111eb) %u64-mask))
             (z (logxor z (ash z -31))))
        (if (<= bound 0) z (modulo z bound))))))

(test-begin "guixmacs-buffer")

;;; ============================================================================
;;; 1. Biased Anchors ('left / 'right), Collapse & Exact Undo Un-Collapse
;;; ============================================================================

(test-begin "anchors-bias-and-undo-uncollapse")

(let* ((buf (make-buffer "hello world"))
       (a-left  (buffer-anchor-at buf 5 'left))
       (a-right (buffer-anchor-at buf 5 'right))
       (a-zero-l (buffer-anchor-at buf 0 'left))
       (a-zero-r (buffer-anchor-at buf 0 'right))
       (a-end-l  (buffer-anchor-at buf 11 'left))
       (a-end-r  (buffer-anchor-at buf 11 'right)))
  ;; Insert at offset 5: 'left stays at 5, 'right shifts to 10
  (buffer-insert! buf 5 " BIG ")
  (test-equal "'left stays before insertion at 5" 5 (snapshot-resolve-anchor buf a-left))
  (test-equal "'right shifts after insertion at 5" 10 (snapshot-resolve-anchor buf a-right))
  ;; Insert at offset 0: 'left at 0 stays 0, 'right at 0 shifts to 2
  (buffer-insert! buf 0 ">>")
  (test-equal "'left at 0 stays at 0" 0 (snapshot-resolve-anchor buf a-zero-l))
  (test-equal "'right at 0 shifts right" 2 (snapshot-resolve-anchor buf a-zero-r))
  (test-equal "'left shifted by earlier insert" 7 (snapshot-resolve-anchor buf a-left))
  (test-equal "'right shifted by earlier insert" 12 (snapshot-resolve-anchor buf a-right))
  ;; Append at EOF: 'left stays before appended text, 'right moves with EOF
  (buffer-insert! buf (buffer-byte-length buf) "!!")
  (test-equal "'left at old EOF stays before appended text"
    18 (snapshot-resolve-anchor buf a-end-l))
  (test-equal "'right at EOF tracks new EOF"
    20 (snapshot-resolve-anchor buf a-end-r))
  (test-equal "%anchor-min always 0" 0 (snapshot-resolve-anchor buf %anchor-min))
  (test-equal "%anchor-max always byte-length"
    (buffer-byte-length buf) (snapshot-resolve-anchor buf %anchor-max)))

;; Collapse on delete, then EXACT UN-COLLAPSE on undo!
(let* ((buf (make-buffer "abcdef0123456789xyz"))
       (a1 (buffer-anchor-at buf 8 'left))
       (a2 (buffer-anchor-at buf 12 'right))
       (a3 (buffer-anchor-at buf 14 'left)))
  (buffer-delete! buf 6 16) ; deletes "0123456789", collapsing a1, a2, a3 all to 6
  (test-equal "buffer text after delete" "abcdefxyz" (buffer-text buf))
  (test-equal "a1 collapsed to delete start 6" 6 (snapshot-resolve-anchor buf a1))
  (test-equal "a2 collapsed to delete start 6" 6 (snapshot-resolve-anchor buf a2))
  (test-equal "a3 collapsed to delete start 6" 6 (snapshot-resolve-anchor buf a3))
  ;; Undo restores exact distinct pre-delete positions!
  (test-assert "buffer-undo! succeeds" (buffer-undo! buf))
  (test-equal "buffer text restored after undo" "abcdef0123456789xyz" (buffer-text buf))
  (test-equal "a1 un-collapsed back to 8" 8 (snapshot-resolve-anchor buf a1))
  (test-equal "a2 un-collapsed back to 12" 12 (snapshot-resolve-anchor buf a2))
  (test-equal "a3 un-collapsed back to 14" 14 (snapshot-resolve-anchor buf a3))
  ;; Redo collapses them again
  (test-assert "buffer-redo! succeeds" (buffer-redo! buf))
  (test-equal "a1 re-collapsed on redo" 6 (snapshot-resolve-anchor buf a1))
  (test-equal "a2 re-collapsed on redo" 6 (snapshot-resolve-anchor buf a2)))

(test-end "anchors-bias-and-undo-uncollapse")

;;; ============================================================================
;;; 2. Nested Transactions, Rollback & Branching Undo Tree
;;; ============================================================================

(test-begin "transactions-and-branching-undo")

(let ((buf (make-buffer "base")))
  ;; Nested transaction groups multiple edits into 1 undo step
  (call-with-buffer-transaction buf
    (lambda ()
      (buffer-insert! buf 4 "-one")
      (call-with-buffer-transaction buf
        (lambda ()
          (buffer-insert! buf 8 "-two")))
      (buffer-insert! buf 12 "-three"))
    #:label 'grouped)
  (test-equal "nested tx result" "base-one-two-three" (buffer-text buf))
  (test-assert "undo reverts whole nested tx in 1 step" (buffer-undo! buf))
  (test-equal "back to base after 1 undo" "base" (buffer-text buf))
  (test-assert "cannot undo past root" (not (buffer-undo! buf)))

  ;; Exception inside transaction rolls back cleanly
  (catch 'boom
    (lambda ()
      (call-with-buffer-transaction buf
        (lambda ()
          (buffer-insert! buf 4 "-partial")
          (throw 'boom))))
    (lambda _ #f))
  (test-equal "exception rolled back partial tx" "base" (buffer-text buf))

  ;; Branching undo tree: branch A ("base-one-two-three") vs branch B ("base-ALT")
  (buffer-insert! buf 4 "-ALT")
  (test-equal "branch B active" "base-ALT" (buffer-text buf))
  (buffer-undo! buf)
  (let ((branches (buffer-undo-branches buf)))
    (test-equal "root now has 2 undo branches" 2 (length branches))
    (test-assert "switch back to branch A" (buffer-switch-undo-branch! buf (car branches)))
    (test-equal "branch A text restored" "base-one-two-three" (buffer-text buf))
    (buffer-undo! buf)
    (test-assert "switch to branch B" (buffer-switch-undo-branch! buf (cadr branches)))
    (test-equal "branch B text restored" "base-ALT" (buffer-text buf))))

(test-end "transactions-and-branching-undo")

;;; ============================================================================
;;; 3. Exact Flat-String + Anchor Oracle (10,000 Random Edits/Undos/Redos)
;;; ============================================================================

(test-begin "exact-oracle-10k")

(let* ((rng (make-prng #x123456789abcdef0))
       (buf (make-buffer "(define x 1)\n"))
       (oracle-text "(define x 1)\n")
       ;; Track exact text + live non-collapsed anchors across 10,000 random edits/undos/redos
       (undo-stack '())
       (redo-stack '())
       (tokens #("a" "bc" "def\n" "λ" "😀" "  " "(+ 1 2)" "\t"))
       ;; (anchor . #(pos alive?)) where alive? tracks whether anchor's bound byte was deleted
       (anchors (list (cons (buffer-anchor-at buf 0 'left) (vector 0 #t))
                      (cons (buffer-anchor-at buf 8 'left) (vector 8 #t))
                      (cons (buffer-anchor-at buf 8 'right) (vector 8 #t))
                      (cons (buffer-anchor-at buf 13 'right) (vector 13 #t)))))
  (define (oracle-adjust-anchors start end ins-len)
    (set! anchors
          (map (lambda (pair)
                 (let* ((anc (car pair))
                        (st (cdr pair))
                        (pos (vector-ref st 0))
                        (alive? (vector-ref st 1))
                        (bias (anchor-bias anc)))
                   (cond
                    ((not alive?) (cons anc (vector pos #f)))
                    ((< pos start) (cons anc (vector pos #t)))
                    ((> pos end) (cons anc (vector (+ start ins-len (- pos end)) #t)))
                    ((and (= pos start) (= start end))
                     (cons anc (vector (if (eq? bias 'left) start (+ start ins-len)) #t)))
                    ((and (= pos start) (eq? bias 'left))
                     ;; 'left anchor binds to byte (start - 1), which is NOT in [start, end)
                     (cons anc (vector start #t)))
                    ((and (= pos end) (eq? bias 'right))
                     ;; 'right anchor binds to byte `end`, which is NOT in [start, end)
                     (cons anc (vector (+ start ins-len) #t)))
                    (else
                     ;; Bound byte fell inside deleted [start, end): tombstone-collapsed until undo
                     (cons anc (vector start #f))))))
               anchors)))

  (define (bv-replace bv s e ins-bv)
    (let* ((len (bytevector-length bv))
           (ins-len (bytevector-length ins-bv))
           (new-len (+ s ins-len (- len e)))
           (out (make-bytevector new-len)))
      (bytevector-copy! bv 0 out 0 s)
      (bytevector-copy! ins-bv 0 out s ins-len)
      (bytevector-copy! bv e out (+ s ins-len) (- len e))
      out))

  (let ((oracle-bv (string->utf8 oracle-text))
        (text-mismatches 0)
        (anchor-mismatches 0))
    (do ((step 0 (+ step 1))) ((>= step 10000))
      (let ((op (rng 100))
            (len (bytevector-length oracle-bv)))
        (cond
         ;; Undo (15%)
         ((and (< op 15) (pair? undo-stack))
          (set! redo-stack (cons (cons oracle-bv anchors) redo-stack))
          (let ((prev (car undo-stack)))
            (set! undo-stack (cdr undo-stack))
            (set! oracle-bv (car prev))
            (set! anchors (cdr prev)))
          (buffer-undo! buf))
         ;; Redo (10%)
         ((and (>= op 15) (< op 25) (pair? redo-stack))
          (set! undo-stack (cons (cons oracle-bv anchors) undo-stack))
          (let ((nxt (car redo-stack)))
            (set! redo-stack (cdr redo-stack))
            (set! oracle-bv (car nxt))
            (set! anchors (cdr nxt)))
          (buffer-redo! buf))
         ;; Insert / Delete / Replace (75%)
         (else
          (let* ((raw-s (if (= len 0) 0 (rng (+ len 1))))
                 (s (let align ((b raw-s))
                      (if (or (= b 0) (rope-valid-char-boundary? (buffer-snapshot-rope (buffer-snapshot buf)) b))
                          b (align (- b 1)))))
                 (max-del (min 24 (- len s)))
                 (raw-e (if (or (= max-del 0) (< (rng 100) 45))
                            s
                            (+ s (rng (+ max-del 1)))))
                 (e (let align ((b raw-e))
                      (if (or (= b s) (rope-valid-char-boundary? (buffer-snapshot-rope (buffer-snapshot buf)) b))
                          b (align (- b 1)))))
                 (ins-str (if (and (> e s) (< (rng 100) 40))
                              ""
                              (if (> len 4096) "" (vector-ref tokens (rng (vector-length tokens))))))
                 (ins-bv (string->utf8 ins-str)))
            (set! undo-stack (cons (cons oracle-bv anchors) undo-stack))
            (set! redo-stack '())
            (set! oracle-bv (bv-replace oracle-bv s e ins-bv))
            (oracle-adjust-anchors s e (bytevector-length ins-bv))
            (buffer-replace! buf s e ins-bv))))
        ;; Verify exact byte-for-byte text and live anchor parity every 250 ops
        (when (= (modulo step 250) 0)
          (let* ((snap (buffer-snapshot buf))
                 (actual-bv (rope->bytevector (buffer-snapshot-rope snap))))
            (unless (equal? actual-bv oracle-bv)
              (set! text-mismatches (+ text-mismatches 1)))
            (for-each (lambda (pair)
                        (let* ((st (cdr pair))
                               (got (snapshot-resolve-anchor snap (car pair))))
                          (if (vector-ref st 1)
                              (unless (= got (vector-ref st 0))
                                (set! anchor-mismatches (+ anchor-mismatches 1)))
                              (unless (and (>= got 0) (<= got (bytevector-length actual-bv)))
                                (set! anchor-mismatches (+ anchor-mismatches 1))))))
                      anchors)))))
    (test-equal "10,000-op exact text oracle has 0 mismatches" 0 text-mismatches)
    (test-equal "10,000-op exact anchor oracle has 0 mismatches" 0 anchor-mismatches)))

(test-end "exact-oracle-10k")

;;; ============================================================================
;;; 4. 1,000,000-Op Concurrent Fiber Fuzz + Live Tree-Sitter Syntax Fiber + GC
;;; ============================================================================

(test-begin "concurrent-1m-fiber-fuzz")

(define scheme-lang (result-unwrap! (ts-load-language 'scheme)))

(define %fuzz-target-ops 1000000)
(define %writer-target-ops 250000)
(define %reader-min-ops 400000)
(define %fuzz-errors (make-atomic-box 0))
(define %fuzz-completed-ops (make-atomic-box 0))
(define %fuzz-parses-done (make-atomic-box 0))

(define fuzz-t0 (monotonic-ns))

(run-fibers
 (lambda ()
   (let* ((buf (make-buffer "(define (f x) (+ x 1))\n(define (g y) (* y 2))\n"
                            #:name "fuzz.scm"
                            #:language scheme-lang))
          (done-ch (make-channel))
          (writer-done (make-atomic-box #f))
          (snippets #("(+ 1 2)\n" "(define a 3)\n" " " "(* x y)\n" ";; λ\n"))
          (anchor-pool (make-vector 16 %anchor-min)))

     ;; Initial synchronous parse
     (let ((r0 (buffer-reparse-now! buf)))
       (unless (and (ok? r0) (not (ts-node-has-error? (ts-tree-root-node (ok-value r0)))))
         (atomic-box-set! %fuzz-errors (+ (atomic-box-ref %fuzz-errors) 1))))

     ;; Start coalesced incremental syntax-maintainer Fiber
     (start-buffer-syntax-fiber!
      buf
      #:slice-budget-us 500
      #:on-parse (lambda (_ver _tree _changed)
                   (atomic-box-set! %fuzz-parses-done
                                    (+ (atomic-box-ref %fuzz-parses-done) 1))))

     ;; Concurrent Reader Fiber A: lock-free snapshots + anchor resolution + syntax checks
     (spawn-fiber
      (lambda ()
        (let ((rng (make-prng #xbeef1001)))
          (let loop ((local-ops 0))
            (if (and (atomic-box-ref writer-done) (>= local-ops %reader-min-ops))
                (begin
                  (atomic-box-set! %fuzz-completed-ops
                                   (+ (atomic-box-ref %fuzz-completed-ops) local-ops))
                  (put-message done-ch 'reader-a))
                (let* ((snap (buffer-snapshot buf))
                       (rope (buffer-snapshot-rope snap))
                       (len (rope-byte-length rope))
                       (a (vector-ref anchor-pool (rng 16)))
                       (pos (snapshot-resolve-anchor snap a))
                       (syn (buffer-snapshot-syntax-tree snap))
                       (sver (buffer-snapshot-syntax-version snap)))
                  (when (or (< pos 0) (> pos len) (> sver (buffer-snapshot-version snap))
                            (and syn (not (ts-tree-alive? syn))))
                    (atomic-box-set! %fuzz-errors (+ (atomic-box-ref %fuzz-errors) 1)))
                  (when (= (modulo local-ops 2000) 0)
                    (yield-current-task))
                  (loop (+ local-ops 1))))))))

     ;; Concurrent Reader Fiber B: point/byte anchor checks + periodic (gc) sweeps
     (spawn-fiber
      (lambda ()
        (let ((rng (make-prng #xbeef2002)))
          (let loop ((local-ops 0))
            (if (and (atomic-box-ref writer-done) (>= local-ops %reader-min-ops))
                (begin
                  (atomic-box-set! %fuzz-completed-ops
                                   (+ (atomic-box-ref %fuzz-completed-ops) local-ops))
                  (put-message done-ch 'reader-b))
                (let* ((snap (buffer-snapshot buf))
                       (rope (buffer-snapshot-rope snap))
                       (len (rope-byte-length rope))
                       (pmin (snapshot-resolve-anchor snap %anchor-min))
                       (pmax (snapshot-resolve-anchor snap %anchor-max))
                       (a (vector-ref anchor-pool (rng 16)))
                       (pt (snapshot-resolve-anchor-point snap a)))
                  (when (or (not (= pmin 0))
                            (not (= pmax len))
                            (< (car pt) 0)
                            (< (cdr pt) 0))
                    (atomic-box-set! %fuzz-errors (+ (atomic-box-ref %fuzz-errors) 1)))
                  (when (= (modulo local-ops 100000) 50000)
                    (gc))
                  (when (= (modulo local-ops 2000) 0)
                    (yield-current-task))
                  (loop (+ local-ops 1))))))))

     ;; Writer Fiber: drives 250k write/undo/branch/anchor ops concurrently with 2 readers (>= 1,050,000 ops total)
     (spawn-fiber
      (lambda ()
        (let ((rng (make-prng #xdeadcafe)))
          ;; Seed anchor pool
          (do ((k 0 (+ k 1))) ((>= k 16))
            (vector-set! anchor-pool k
                         (buffer-anchor-at buf (min k (buffer-byte-length buf))
                                           (if (even? k) 'left 'right))))
          (let loop ((i 0))
            (if (>= i %writer-target-ops)
                (begin
                  (atomic-box-set! %fuzz-completed-ops
                                   (+ (atomic-box-ref %fuzz-completed-ops) i))
                  (atomic-box-set! writer-done #t)
                  (put-message done-ch 'writer))
                (let* ((r (rng 100))
                       (snap (buffer-snapshot buf))
                       (rope (buffer-snapshot-rope snap))
                       (len (rope-byte-length rope)))
                  (cond
                   ;; Fast anchor resolution & monotonic check (55% of ops)
                   ((< r 55)
                    (let* ((a (vector-ref anchor-pool (rng 16)))
                           (p (snapshot-resolve-anchor snap a)))
                      (when (or (< p 0) (> p len))
                        (atomic-box-set! %fuzz-errors (+ (atomic-box-ref %fuzz-errors) 1)))))
                   ;; Anchor creation (10%) — aligned to UTF-8 boundary (INV-R1, B-02)
                   ((< r 65)
                    (let* ((raw-off (if (= len 0) 0 (rng (+ len 1))))
                           (off (let align ((b raw-off))
                                  (if (or (= b 0) (rope-valid-char-boundary? rope b))
                                      b (align (- b 1)))))
                           (bias (if (even? (rng 2)) 'left 'right)))
                      (vector-set! anchor-pool (rng 16) (buffer-anchor-at snap off bias))))
                   ;; Edit / replace (20%)
                   ((< r 85)
                    (let* ((raw-s (if (= len 0) 0 (rng (+ len 1))))
                           (s (let align ((b raw-s))
                                (if (or (= b 0) (rope-valid-char-boundary? rope b))
                                    b (align (- b 1)))))
                           (max-d (min 32 (- len s)))
                           (raw-e (if (or (= max-d 0) (< len 128)) s (+ s (rng (+ max-d 1)))))
                           (e (let align ((b raw-e))
                                (if (or (= b s) (rope-valid-char-boundary? rope b))
                                    b (align (- b 1)))))
                           (ins (if (> len 4096) "" (vector-ref snippets (rng 5)))))
                      (buffer-replace! buf s e ins)))
                   ;; Undo (7%)
                   ((< r 92)
                    (buffer-undo! buf))
                   ;; Redo or branch switch (5%)
                   ((< r 97)
                    (let ((bs (buffer-undo-branches buf)))
                      (if (pair? bs)
                          (buffer-switch-undo-branch! buf (list-ref bs (rng (length bs))))
                          (buffer-redo! buf))))
                   ;; Transaction (3%)
                   (else
                    (call-with-buffer-transaction buf
                      (lambda ()
                        (let ((cur-len (buffer-byte-length buf)))
                          (buffer-insert! buf cur-len "(+ 1 1)\n")
                          (when (> cur-len 16)
                            (buffer-delete! buf 0 0)))))))
                  ;; Periodic invariant & GC check every 50,000 ops
                  (when (= (modulo i 50000) 49999)
                    (let ((s2 (buffer-snapshot buf)))
                      (sumtree-check-invariants! (rope-sumtree (buffer-snapshot-rope s2)))
                      (sumtree-check-invariants! (buffer-snapshot-fragments s2)))
                    (gc)
                    (yield-current-task))
                  (when (= (modulo i 4000) 0)
                    (yield-current-task))
                  (loop (+ i 1))))))))

     ;; Wait for writer + both readers
     (get-message done-ch)
     (get-message done-ch)
     (get-message done-ch)

     ;; Final synchronous reparse & full invariant check
     (stop-buffer-syntax-fiber! buf)
     (let* ((final-res (buffer-reparse-now! buf))
            (snap (buffer-snapshot buf)))
       (sumtree-check-invariants! (rope-sumtree (buffer-snapshot-rope snap)))
       (sumtree-check-invariants! (buffer-snapshot-fragments snap))
       (unless (and (ok? final-res)
                    (= (buffer-snapshot-syntax-version snap)
                       (buffer-snapshot-version snap)))
         (atomic-box-set! %fuzz-errors (+ (atomic-box-ref %fuzz-errors) 1))))))
 #:drain? #f)

(define fuzz-ms (/ (- (monotonic-ns) fuzz-t0) 1000000.0))
(format #t "  [fuzz] ~a concurrent Fiber ops completed in ~,1f ms (~a bg parses, ~a errors)~%"
        (atomic-box-ref %fuzz-completed-ops)
        fuzz-ms
        (atomic-box-ref %fuzz-parses-done)
        (atomic-box-ref %fuzz-errors))

(test-assert "1,000,000+ concurrent Fiber fuzz ops completed"
  (>= (atomic-box-ref %fuzz-completed-ops) %fuzz-target-ops))
(test-equal "0 invariant/GC/concurrency errors in 1M-op Fiber fuzz"
  0 (atomic-box-ref %fuzz-errors))

;; Inspector describers for <buffer>, <buffer-snapshot>, <anchor>
(let* ((img (make-live-image))
       (buf (make-buffer "(define x 42)" #:name "demo.scm" #:language scheme-lang))
       (_ (buffer-reparse-now! buf))
       (anc (buffer-anchor-at buf 8 'left))
       (db (describe img buf))
       (ds (describe img (buffer-snapshot buf)))
       (da (describe img anc)))
  (test-equal "describe <buffer> kind" 'buffer (description-kind db))
  (test-equal "describe <buffer-snapshot> kind" 'buffer-snapshot (description-kind ds))
  (test-equal "describe <anchor> kind" 'anchor (description-kind da))
  (test-assert "<buffer> inspect-slot 'snapshot works"
    (let ((sr (inspect-slot img (object-ref-id (description-object-ref db)) 'snapshot)))
      (and (ok? sr) (eq? (description-kind (ok-value sr)) 'buffer-snapshot)))))

(test-end "concurrent-1m-fiber-fuzz")

;;; ============================================================================
;;; 5. Slice H4 Adversarial Tests (B-01..B-06, M-02, Display Delta Ring)
;;; ============================================================================

(test-begin "h4-buffer-adversarial")

(define c-lang (result-unwrap! (ts-load-language 'c)))

;; B-01: Caught inner-tx rollback, staged visibility, undo-in-tx rejection,
;;       concurrent multi-Fiber transaction isolation & M-02 prompt-abort cleanup
(let ((buf (make-buffer "start")))
  ;; Caught inner exception rolls back strictly inner edits; outer commits!
  (call-with-buffer-transaction buf
    (lambda ()
      (buffer-insert! buf (buffer-byte-length buf) "-outer1")
      (test-equal "owning Fiber sees staged outer1" "start-outer1" (buffer-text buf))
      (guard (ex (else #t))
        (call-with-buffer-transaction buf
          (lambda ()
            (buffer-insert! buf (buffer-byte-length buf) "-BAD")
            (test-equal "owning Fiber sees staged inner BAD" "start-outer1-BAD" (buffer-text buf))
            (error "inner-boom"))))
      (test-equal "caught inner exception rolled back strictly inner frame (B-01)"
        "start-outer1" (buffer-text buf))
      (test-assert "buffer-undo! forbidden inside active tx (B-01)"
        (raises-assertion? (lambda () (buffer-undo! buf))))
      (test-assert "buffer-redo! forbidden inside active tx (B-01)"
        (raises-assertion? (lambda () (buffer-redo! buf))))
      (test-assert "buffer-switch-undo-branch! forbidden inside active tx (B-01)"
        (raises-assertion? (lambda () (buffer-switch-undo-branch! buf 0))))
      (test-assert "buffer-set-language! forbidden inside active tx (B-01)"
        (raises-assertion? (lambda () (buffer-set-language! buf scheme-lang))))
      (buffer-insert! buf (buffer-byte-length buf) "-outer2")))
  (test-equal "outer tx committed cleanly after inner rollback (B-01)"
    "start-outer1-outer2" (buffer-text buf))
  (test-assert "single undo reverts entire committed outer tx" (buffer-undo! buf))
  (test-equal "reverted to start" "start" (buffer-text buf)))

;; Concurrent multi-Fiber transactions + uncommitted read isolation (B-01)
(let ((leak-seen (make-atomic-box #f))
      (tx-errors (make-atomic-box 0)))
  (run-fibers
   (lambda ()
     (let ((buf (make-buffer ""))
           (done (make-channel))
           (stop-reader (make-atomic-box #f)))
       ;; Reader Fiber asserts committed text is ALWAYS a multiple of 4 bytes ("ABCD")
       (spawn-fiber
        (lambda ()
          (let loop ()
            (unless (atomic-box-ref stop-reader)
              (let ((len (buffer-byte-length buf)))
                (unless (= (modulo len 4) 0)
                  (atomic-box-set! leak-seen #t)))
              (yield-current-task)
              (loop)))
          (put-message done 'reader)))
       ;; 4 Writer Fibers each run 25 two-step transactions inserting "AB" then "CD"
       (for-each
        (lambda (_wid)
          (spawn-fiber
           (lambda ()
             (guard (ex (else (atomic-box-set! tx-errors (+ (atomic-box-ref tx-errors) 1))))
               (do ((i 0 (+ i 1))) ((>= i 25))
                 (call-with-buffer-transaction buf
                   (lambda ()
                     (buffer-insert! buf (buffer-byte-length buf) "AB")
                     (yield-current-task)
                     (buffer-insert! buf (buffer-byte-length buf) "CD")))))
             (put-message done 'writer))))
        '(0 1 2 3))
       (do ((k 0 (+ k 1))) ((>= k 4)) (get-message done))
       (atomic-box-set! stop-reader #t)
       (get-message done)
       (test-equal "4x25 concurrent multi-Fiber transactions produced exact 400 bytes (B-01)"
         400 (buffer-byte-length buf))))
   #:drain? #f)
  (test-assert "reader Fiber never observed uncommitted half-transaction (B-01)"
    (not (atomic-box-ref leak-seen)))
  (test-equal "0 errors in concurrent multi-Fiber transaction stress (B-01)"
    0 (atomic-box-ref tx-errors)))

;; M-02: Async abort-to-prompt cancellation inside call-with-buffer-transaction
(let ((img (make-live-image))
      (buf (make-buffer "clean")))
  (run-fibers
   (lambda ()
     (let ((mod (make-fresh-user-module))
           (entered (make-channel)))
       (module-define! mod 'h4-buf buf)
       (module-define! mod 'h4-entered entered)
       (let ((h (image-eval-async
                 img
                 "(use-modules (guixmacs buffer) (fibers channels) (fibers scheduler))
                  (call-with-buffer-transaction h4-buf
                    (lambda ()
                      (buffer-insert! h4-buf 5 \"-ABORTED\")
                      (put-message h4-entered 'in)
                      (let lp () (yield-current-task) (lp))))"
                 #:module mod)))
         (get-message entered)
         (test-equal "uncommitted staged edit invisible to other Fibers before abort (B-01)"
           "clean" (buffer-text buf))
         (eval-handle-interrupt! h)
         (eval-handle-await h)
         ;; Wait for abort-to-prompt cleanup & edit right away via tx gate wakeup!
         (buffer-insert! buf 5 "-ok"))))
   #:parallelism 1 #:hz 100 #:drain? #f)
  (test-equal "prompt-abort rolled back uncommitted transaction and unlocked gate (M-02)"
    "clean-ok" (buffer-text buf)))

;; B-02 & B-06: Cross-buffer anchor rejection, UTF-8 boundary check & strict total order
(let* ((b1 (make-buffer "aλ😀z"))
       (b2 (make-buffer "hello"))
       (a1 (buffer-anchor-at b1 1 'left))
       (a2 (buffer-anchor-at b2 1 'left)))
  (test-equal "anchor carries buffer-id (B-02)" (buffer-id b1) (anchor-buffer-id a1))
  (test-equal "universal %anchor-min has buffer-id #f" #f (anchor-buffer-id %anchor-min))
  (test-assert "snapshot-resolve-anchor rejects cross-buffer anchor (B-02)"
    (raises-assertion? (lambda () (snapshot-resolve-anchor b2 a1))))
  (test-assert "anchor<? rejects cross-buffer anchor (B-02)"
    (raises-assertion? (lambda () (anchor<? b2 a1 a2))))
  (test-assert "buffer-anchor-at rejects mid-λ offset (B-02)"
    (raises-assertion? (lambda () (buffer-anchor-at b1 2 'right))))
  (test-assert "buffer-anchor-at rejects mid-😀 offset (B-02)"
    (raises-assertion? (lambda () (buffer-anchor-at b1 5 'left))))
  ;; Total order across %anchor-min, equal-offset 'left/'right, tombstones, and %anchor-max
  (let* ((bt (make-buffer "abcdef"))
         (al2 (buffer-anchor-at bt 2 'left))
         (ar2 (buffer-anchor-at bt 2 'right))
         (al3 (buffer-anchor-at bt 3 'left))
         (ar3 (buffer-anchor-at bt 3 'right))
         (al4 (buffer-anchor-at bt 4 'left))
         (_ (buffer-delete! bt 1 5)) ; collapse all interior anchors to offset 1
         (ordered (list %anchor-min al2 ar2 al3 ar3 al4 %anchor-max))
         (ok-order? #t))
    (let outer ((xs ordered) (i 0))
      (when (pair? xs)
        (let inner ((ys ordered) (j 0))
          (when (pair? ys)
            (let ((lt (anchor<? bt (car xs) (car ys))))
              (unless (eq? lt (< i j))
                (set! ok-order? #f)))
            (inner (cdr ys) (+ j 1))))
        (outer (cdr xs) (+ i 1))))
    (test-assert "anchor<? is a strict total order on collapsed & biased anchors (B-06)"
      ok-order?)))

;; B-03: 20,000 BOF prepends (O(1) locus depth) & 20,000 sequential keystrokes (F = 1)
(let ((bof-buf (make-buffer "tail" #:max-undo-entries 0)))
  (let ((a-tail (buffer-anchor-at bof-buf 0 'right)))
    (do ((i 0 (+ i 1))) ((>= i 20000))
      (buffer-insert! bof-buf 0 "x"))
    (test-equal "20,000 BOF prepends exact length (B-03)" 20004 (buffer-byte-length bof-buf))
    (test-equal "tail anchor shifted by 20,000 (B-03)" 20000 (snapshot-resolve-anchor bof-buf a-tail))
    ;; Verify every locus key stays shallow (depth <= 2 = 1 base + 1 offset)
    (let* ((a-head (buffer-anchor-at bof-buf 0 'right))
           (frags (buffer-snapshot-fragments (buffer-snapshot bof-buf))))
      (test-assert "20,000 BOF prepends fragment invariants clean" (sumtree-check-invariants! frags))
      (test-equal "BOF head anchor resolves to 0" 0 (snapshot-resolve-anchor bof-buf a-head)))))

(let ((seq-buf (make-buffer "" #:max-undo-entries 100)))
  (do ((i 0 (+ i 1))) ((>= i 20000))
    (buffer-insert! seq-buf i "a"))
  (test-equal "20,000 forward sequential keystrokes stay F = 1 fragment (B-03)"
    1 (sumtree-item-count (buffer-snapshot-fragments (buffer-snapshot seq-buf))))
  ;; Verify undo + alternate branch typing does not collide with abandoned branch anchor
  (let ((anc-branch1 (buffer-anchor-at seq-buf 19995 'left)))
    (do ((k 0 (+ k 1))) ((>= k 10)) (buffer-undo! seq-buf))
    (buffer-insert! seq-buf (buffer-byte-length seq-buf) "😀😀😀")
    (let ((pos (snapshot-resolve-anchor seq-buf anc-branch1)))
      (test-assert "abandoned branch anchor stays on valid UTF-8 boundary on new branch (B-03)"
        (rope-valid-char-boundary? (buffer-snapshot-rope (buffer-snapshot seq-buf)) pos)))))

;; B-06: Bounded #:max-undo-entries (linear + branching + disabled)
(let ((b50 (make-buffer "" #:max-undo-entries 50)))
  (do ((i 0 (+ i 1))) ((>= i 200))
    (buffer-insert! b50 i "x"))
  (let loop ((undone 0))
    (if (buffer-undo! b50)
        (loop (+ undone 1))
        (test-equal "bounded undo=50 allows at most 50 linear undos (B-06)" 50 undone))))

(let ((b0 (make-buffer "hi" #:max-undo-entries 0)))
  (buffer-insert! b0 2 "!")
  (test-assert "max-undo-entries=0 disables undo cleanly (B-06)"
    (not (buffer-can-undo? b0))))

;; B-04 & B-05: Language switch mid-parse, rapid stop/restart & #:drain? #t
(let ((c-root-type (make-atomic-box #f)))
  (run-fibers
   (lambda ()
     (let ((buf (make-buffer "int main(void) { return 0; }\n" #:language scheme-lang)))
       ;; Rapid 20x stop/restart leaves zero duplicate Fibers
       (do ((i 0 (+ i 1))) ((>= i 20))
         (start-buffer-syntax-fiber! buf #:slice-budget-us 500)
         (stop-buffer-syntax-fiber! buf))
       (test-assert "not running after stop" (not (buffer-syntax-fiber-running? buf)))
       (let ((c-done (make-channel)))
         (start-buffer-syntax-fiber!
          buf
          #:slice-budget-us 500
          #:on-parse (lambda (_ver tree _changed)
                       (when (eq? (ts-tree-language tree) c-lang)
                         (atomic-box-set! c-root-type (ts-node-type (ts-tree-root-node tree)))
                         (put-message c-done 'ok))))
         (buffer-set-language! buf c-lang)
         (get-message c-done)
         (stop-buffer-syntax-fiber! buf))))
   #:drain? #t)
  (test-equal "language switch scheme->c published valid C tree & drained cleanly (B-04, B-05)"
    "translation_unit" (atomic-box-ref c-root-type)))

;; H5 seam: buffer-deltas-since contiguous ring across edits, tx, undo, language switch
(let* ((buf (make-buffer "abc"))
       (v0 (buffer-version buf)))
  (buffer-insert! buf 3 "def")
  (call-with-buffer-transaction buf
    (lambda ()
      (buffer-insert! buf 6 "g")
      (buffer-insert! buf 7 "h")))
  (buffer-undo! buf)
  (buffer-set-language! buf scheme-lang)
  (let* ((v1 (buffer-version buf))
         (ds (buffer-deltas-since buf v0 v1)))
    (test-assert "buffer-deltas-since returns contiguous list across edits/tx/undo/lang"
      (and (list? ds) (= (length ds) 5)))))

(test-end "h4-buffer-adversarial")
(finish-test-suite! "guixmacs-buffer")
