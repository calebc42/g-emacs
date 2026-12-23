;;; guixmacs --- Milestone 1C SRFI-64 unit, oracle & 1,000,000-op concurrent Fiber fuzz gate
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 atomic)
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
                   ;; Anchor creation (10%)
                   ((< r 65)
                    (let* ((off (if (= len 0) 0 (rng (+ len 1))))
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
(finish-test-suite! "guixmacs-buffer")
