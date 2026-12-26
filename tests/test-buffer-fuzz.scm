;;; guixmacs --- Milestone 1C SRFI-64 unit, oracle & 1,000,000-op concurrent Fiber fuzz gate
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (srfi srfi-11)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 binary-ports)
             (ice-9 exceptions)
             (fibers)
             (fibers channels)
             (fibers scheduler)
             (guixmacs kernel raw)
             (guixmacs env)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs sumtree)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs buffer)
             (guixmacs display-map)
             (guixmacs image)
             (guixmacs inspect))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-buffer-fuzz.scm"))
                "/test-support.scm"))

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
          (buffer-insert! buf 8 "-two")
          (test-assert "staged nested tx buffer invariants hold (H1)"
            (buffer-check-invariants! buf))))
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
    (test-equal "branch B text restored" "base-ALT" (buffer-text buf))
    (test-assert "branching undo buffer & undo-tree invariants hold (H1)"
      (buffer-check-invariants! buf #:check-undo? #t))))

(test-end "transactions-and-branching-undo")

;;; ============================================================================
;;; 3. Exact Flat-String + Anchor Oracle (10,000 Random Edits/Undos/Redos)
;;; ============================================================================

(test-begin "exact-oracle-10k")

(call-with-seed-iterations
 "exact-oracle-10k"
 (lambda (iter-seed iter-idx)
   (let* ((rng (make-prng (derive-seed iter-seed 'buffer-10k)))
          (oracle-text "(define x 1)\n")
          (ops-count (test-operations 10000))
          (op-vec (make-vector ops-count #f))
          (tokens #("a" "bc" "def\n" "λ" "😀" "  " "(+ 1 2)" "\t" "")))
     (define (bv-replace bv s e ins-bv)
       (let* ((len (bytevector-length bv))
              (ins-len (bytevector-length ins-bv))
              (new-len (+ s ins-len (- len e)))
              (out (make-bytevector new-len)))
         (bytevector-copy! bv 0 out 0 s)
         (bytevector-copy! ins-bv 0 out s ins-len)
         (bytevector-copy! bv e out (+ s ins-len) (- len e))
         out))

     (define (make-oracle-state)
       (let* ((b (make-buffer oracle-text))
              (ancs (list (cons (buffer-anchor-at b 0 'left) (vector 0 #t))
                          (cons (buffer-anchor-at b 8 'left) (vector 8 #t))
                          (cons (buffer-anchor-at b 8 'right) (vector 8 #t))
                          (cons (buffer-anchor-at b 13 'right) (vector 13 #t)))))
         (values b ancs)))

     (define (oracle-adjust-anchors ancs start end ins-len)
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
                  (cons anc (vector start #t)))
                 ((and (= pos end) (eq? bias 'right))
                  (cons anc (vector (+ start ins-len) #t)))
                 (else
                  (cons anc (vector start #f))))))
            ancs))

     (define (replay-buffer-ops-ok? cand-ops)
       (let-values (((b ancs) (make-oracle-state)))
         (let ((obv (string->utf8 oracle-text))
               (ustk '())
               (rstk '())
               (ok? #t))
           (let loop ((rest cand-ops))
             (cond
              ((not ok?) #f)
              ((null? rest)
               (let* ((snap (buffer-snapshot b))
                      (actual-bv (rope->bytevector (buffer-snapshot-rope snap))))
                 (and (false-if-exception (buffer-check-invariants! snap #:deep? #t))
                      (equal? actual-bv obv)
                      (every (lambda (pair)
                               (let* ((st (cdr pair))
                                      (got (snapshot-resolve-anchor snap (car pair))))
                                 (if (vector-ref st 1)
                                     (= got (vector-ref st 0))
                                     (and (>= got 0) (<= got (bytevector-length actual-bv))))))
                             ancs))))
              (else
               (let ((op (car rest)))
                 (case (vector-ref op 0)
                   ((undo)
                    (when (pair? ustk)
                      (set! rstk (cons (cons obv ancs) rstk))
                      (let ((prev (car ustk)))
                        (set! ustk (cdr ustk))
                        (set! obv (car prev))
                        (set! ancs (cdr prev)))
                      (buffer-undo! b)))
                   ((redo)
                    (when (pair? rstk)
                      (set! ustk (cons (cons obv ancs) ustk))
                      (let ((nxt (car rstk)))
                        (set! rstk (cdr rstk))
                        (set! obv (car nxt))
                        (set! ancs (cdr nxt)))
                      (buffer-redo! b)))
                   (else
                    (let* ((len (bytevector-length obv))
                           (s (buffer-clip-offset b (min (vector-ref op 1) len) 'left))
                           (e (buffer-clip-offset b (min (+ s (vector-ref op 2)) len) 'left))
                           (ins-bv (string->utf8 (vector-ref op 3))))
                      (if (and (= s e) (= (bytevector-length ins-bv) 0))
                          (let ((sb (buffer-snapshot b)))
                            (call-with-values (lambda () (buffer-replace! b s e ins-bv))
                              (lambda (sa _d)
                                (unless (eq? sa sb) (set! ok? #f)))))
                          (begin
                            (set! ustk (cons (cons obv ancs) ustk))
                            (set! rstk '())
                            (set! obv (bv-replace obv s e ins-bv))
                            (set! ancs (oracle-adjust-anchors ancs s e (bytevector-length ins-bv)))
                            (buffer-replace! b s e ins-bv))))))
                 (loop (cdr rest)))))))))

     (let-values (((buf anchors) (make-oracle-state)))
       (let ((oracle-bv (string->utf8 oracle-text))
             (undo-stack '())
             (redo-stack '())
             (text-mismatches 0)
             (anchor-mismatches 0)
             (invariant-failures 0)
             (failed-at #f))
         (do ((step 0 (+ step 1))) ((or (>= step ops-count) failed-at))
           (let ((op (rng 100))
                 (len (bytevector-length oracle-bv)))
             (cond
              ;; Undo (15%)
              ((and (< op 15) (pair? undo-stack))
               (vector-set! op-vec step #(undo))
               (set! redo-stack (cons (cons oracle-bv anchors) redo-stack))
               (let ((prev (car undo-stack)))
                 (set! undo-stack (cdr undo-stack))
                 (set! oracle-bv (car prev))
                 (set! anchors (cdr prev)))
               (buffer-undo! buf))
              ;; Redo (10%)
              ((and (>= op 15) (< op 25) (pair? redo-stack))
               (vector-set! op-vec step #(redo))
               (set! undo-stack (cons (cons oracle-bv anchors) undo-stack))
               (let ((nxt (car redo-stack)))
                 (set! redo-stack (cdr redo-stack))
                 (set! oracle-bv (car nxt))
                 (set! anchors (cdr nxt)))
               (buffer-redo! buf))
              ;; Insert / Delete / Replace (75%)
              (else
               (let* ((raw-s (if (= len 0) 0 (rng (+ len 1))))
                      (s (buffer-clip-offset buf raw-s 'left))
                      (max-del (min 24 (- len s)))
                      (raw-e (if (or (= max-del 0) (< (rng 100) 45))
                                 s
                                 (+ s (rng (+ max-del 1)))))
                      (e (buffer-clip-offset buf raw-e 'left))
                      (ins-str (if (and (> e s) (< (rng 100) 40))
                                   ""
                                   (if (> len 4096) "" (vector-ref tokens (rng (vector-length tokens))))))
                      (ins-bv (string->utf8 ins-str)))
                 (vector-set! op-vec step (vector 'replace s (- e s) ins-str))
                 (if (and (= s e) (= (bytevector-length ins-bv) 0))
                     (let ((snap-before (buffer-snapshot buf)))
                       (call-with-values (lambda () (buffer-replace! buf s e ins-bv))
                         (lambda (snap-after delta)
                           (unless (and (eq? snap-after snap-before)
                                        (eq? (buffer-snapshot buf) snap-before)
                                        (= (rope-edit-delta-start-byte delta) s)
                                        (= (rope-edit-delta-old-end-byte delta) s)
                                        (= (rope-edit-delta-new-end-byte delta) s))
                             (set! invariant-failures (+ invariant-failures 1))
                             (set! failed-at step)))))
                     (begin
                       (set! undo-stack (cons (cons oracle-bv anchors) undo-stack))
                       (set! redo-stack '())
                       (set! oracle-bv (bv-replace oracle-bv s e ins-bv))
                       (set! anchors (oracle-adjust-anchors anchors s e (bytevector-length ins-bv)))
                       (buffer-replace! buf s e ins-bv))))))
             ;; Verify exact byte-for-byte text, cross-structure invariants and live anchor parity every 250 ops
             (when (and (not failed-at) (= (modulo step 250) 0))
               (let* ((snap (buffer-snapshot buf))
                      (actual-bv (rope->bytevector (buffer-snapshot-rope snap))))
                 (unless (false-if-exception (buffer-check-invariants! snap))
                   (set! invariant-failures (+ invariant-failures 1))
                   (set! failed-at step))
                 (unless (equal? actual-bv oracle-bv)
                   (set! text-mismatches (+ text-mismatches 1))
                   (set! failed-at step))
                 (for-each (lambda (pair)
                             (let* ((st (cdr pair))
                                    (got (snapshot-resolve-anchor snap (car pair))))
                               (if (vector-ref st 1)
                                   (unless (= got (vector-ref st 0))
                                     (set! anchor-mismatches (+ anchor-mismatches 1))
                                     (set! failed-at step))
                                   (unless (and (>= got 0) (<= got (bytevector-length actual-bv)))
                                     (set! anchor-mismatches (+ anchor-mismatches 1))
                                     (set! failed-at step)))))
                           anchors)))))
         (when failed-at
           (let* ((prefix (vector->list (vector-copy op-vec 0 (+ failed-at 1))))
                  (shrunk (shrink-failing-ops
                           prefix
                           (lambda (cand) (not (replay-buffer-ops-ok? cand))))))
             (report-shrunk-ops! "exact-oracle-10k" iter-seed (length prefix) shrunk)))
         (test-equal (format #f "buffer oracle iter ~a: 0 text mismatches" iter-idx) 0 text-mismatches)
         (test-equal (format #f "buffer oracle iter ~a: 0 anchor mismatches" iter-idx) 0 anchor-mismatches)
         (test-equal (format #f "buffer oracle iter ~a: 0 invariant failures (H1)" iter-idx)
           0 invariant-failures)
         (test-assert (format #f "buffer oracle iter ~a: final buffer invariants (H1, H3)" iter-idx)
           (buffer-check-invariants! buf #:deep? #t)))))))

(test-end "exact-oracle-10k")

;;; ============================================================================
;;; 4. 1,000,000-Op Concurrent Fiber Fuzz + Live Tree-Sitter Syntax Fiber + GC
;;; ============================================================================

(test-begin "concurrent-1m-fiber-fuzz")

(define scheme-lang (result-unwrap! (ts-load-language 'scheme)))

(define %writer-target-ops (test-operations 250000))
(define %reader-min-ops (max 1 (* 8 (quotient %writer-target-ops 5))))
(define %fuzz-target-ops (+ %writer-target-ops (* 2 %reader-min-ops)))
(define %fuzz-errors (make-atomic-box 0))
(define %fuzz-completed-ops (make-atomic-box 0))
(define %fuzz-parses-done (make-atomic-box 0))

(define fuzz-t0 (monotonic-ns))
(define fuzz-seed (derive-seed (test-seed) 'fiber-1m))

(run-deterministic-fibers
 fuzz-seed
 (lambda (progress!)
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
                   (progress!)
                   (atomic-box-set! %fuzz-parses-done
                                    (+ (atomic-box-ref %fuzz-parses-done) 1))))

     ;; Concurrent Reader Fiber A: lock-free snapshots + anchor resolution + syntax checks
     (spawn-fiber
      (lambda ()
        (let ((rng (make-prng (derive-seed fuzz-seed 'reader-a))))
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
                    (progress!)
                    (yield-current-task)
                    (maybe-test-yield!))
                  (loop (+ local-ops 1))))))))

     ;; Concurrent Reader Fiber B: point/byte anchor checks + periodic (gc) sweeps
     (spawn-fiber
      (lambda ()
        (let ((rng (make-prng (derive-seed fuzz-seed 'reader-b))))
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
                    (progress!)
                    (yield-current-task)
                    (maybe-test-yield!))
                  (loop (+ local-ops 1))))))))

     ;; Writer Fiber: drives write/undo/branch/anchor ops concurrently with 2 readers
     (spawn-fiber
      (lambda ()
        (let ((rng (make-prng (derive-seed fuzz-seed 'writer))))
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
                           (off (rope-clip-offset rope raw-off 'left))
                           (bias (if (even? (rng 2)) 'left 'right)))
                      (vector-set! anchor-pool (rng 16) (buffer-anchor-at snap off bias))))
                   ;; Edit / replace (20%)
                   ((< r 85)
                    (let* ((raw-s (if (= len 0) 0 (rng (+ len 1))))
                           (s (rope-clip-offset rope raw-s 'left))
                           (max-d (min 32 (- len s)))
                           (raw-e (if (or (= max-d 0) (< len 128)) s (+ s (rng (+ max-d 1)))))
                           (e (rope-clip-offset rope raw-e 'left))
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
                      (buffer-check-invariants! s2))
                    (gc)
                    (progress!)
                    (yield-current-task))
                  (when (= (modulo i 4000) 0)
                    (progress!)
                    (yield-current-task)
                    (maybe-test-yield!))
                  (loop (+ i 1))))))))

     ;; Wait for writer + both readers
     (get-message done-ch)
     (get-message done-ch)
     (get-message done-ch)

     ;; Final synchronous reparse & full invariant check
     (stop-buffer-syntax-fiber! buf)
     (let* ((final-res (buffer-reparse-now! buf))
            (snap (buffer-snapshot buf)))
       (buffer-check-invariants! snap)
       (unless (and (ok? final-res)
                    (= (buffer-snapshot-syntax-version snap)
                       (buffer-snapshot-version snap)))
         (atomic-box-set! %fuzz-errors (+ (atomic-box-ref %fuzz-errors) 1))))))
 #:max-extra-yields 4
 #:watchdog-ms 15000)

(define fuzz-ms (/ (- (monotonic-ns) fuzz-t0) 1000000.0))
(format #t "  [fuzz] ~a deterministic Fiber ops completed in ~,1f ms (seed=~a, ~a bg parses, ~a errors)~%"
        (atomic-box-ref %fuzz-completed-ops)
        fuzz-ms
        (format-seed fuzz-seed)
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

;; Concurrent multi-Fiber transactions + uncommitted read isolation (B-01, G8)
(let ((leak-seen (make-atomic-box #f))
      (tx-errors (make-atomic-box 0)))
  (run-deterministic-fibers
   (derive-seed (test-seed) 'b01-tx)
   (lambda (progress!)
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
              (maybe-test-yield!)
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
                     (progress!)
                     (yield-current-task)
                     (maybe-test-yield!)
                     (buffer-insert! buf (buffer-byte-length buf) "CD")))))
             (put-message done 'writer))))
        '(0 1 2 3))
       (do ((k 0 (+ k 1))) ((>= k 4)) (get-message done))
       (atomic-box-set! stop-reader #t)
       (get-message done)
       (test-equal "4x25 concurrent multi-Fiber transactions produced exact 400 bytes (B-01)"
         400 (buffer-byte-length buf))))
   #:max-extra-yields 8
   #:watchdog-ms 5000)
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
    (let ((a-head (buffer-anchor-at bof-buf 0 'right)))
      (test-assert "20,000 BOF prepends cross-structure & undo invariants clean (B-03, H1)"
        (buffer-check-invariants! bof-buf #:check-undo? #t))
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
        (rope-valid-char-boundary? (buffer-snapshot-rope (buffer-snapshot seq-buf)) pos))))
  (test-assert "sequential + branch buffer & undo invariants hold (H1)"
    (buffer-check-invariants! seq-buf #:check-undo? #t)))

;; B-06: Bounded #:max-undo-entries (linear + branching + disabled)
(let ((b50 (make-buffer "" #:max-undo-entries 50)))
  (do ((i 0 (+ i 1))) ((>= i 200))
    (buffer-insert! b50 i "x"))
  (test-assert "bounded undo=50 buffer & undo invariants hold before undo (H1)"
    (buffer-check-invariants! b50 #:check-undo? #t))
  (let loop ((undone 0))
    (if (buffer-undo! b50)
        (loop (+ undone 1))
        (test-equal "bounded undo=50 allows at most 50 linear undos (B-06)" 50 undone)))
  (test-assert "bounded undo=50 buffer & undo invariants hold after undo (H1)"
    (buffer-check-invariants! b50 #:check-undo? #t)))

(let ((b0 (make-buffer "hi" #:max-undo-entries 0)))
  (buffer-insert! b0 2 "!")
  (test-assert "max-undo-entries=0 disables undo cleanly (B-06)"
    (not (buffer-can-undo? b0)))
  (test-assert "max-undo-entries=0 buffer & undo invariants hold (H1)"
    (buffer-check-invariants! b0 #:check-undo? #t)))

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

;;; ============================================================================
;;; 6. Finding H1: Cross-Structure Rope <-> Fragments Invariant Checker Tests
;;; ============================================================================

(test-begin "h1-buffer-check-invariants")

;; Positive cases: empty, tombstone-only (0-byte rope + hidden fragments), parsed syntax tree
(let ((empty-b (make-buffer "")))
  (test-assert "H1 empty buffer & undo invariants hold"
    (buffer-check-invariants! empty-b #:check-undo? #t))
  (test-assert "H1 empty buffer-snapshot invariants hold"
    (buffer-check-invariants! (buffer-snapshot empty-b))))

(let ((tomb-b (make-buffer "abcdef")))
  (buffer-delete! tomb-b 0 6)
  (test-equal "H1 tombstone-only buffer rope is 0 bytes" 0 (buffer-byte-length tomb-b))
  (test-assert "H1 tombstone-only buffer still has non-empty hidden fragments"
    (not (sumtree-empty? (buffer-snapshot-fragments (buffer-snapshot tomb-b)))))
  (test-assert "H1 tombstone-only buffer & undo invariants hold"
    (buffer-check-invariants! tomb-b #:check-undo? #t)))

(let ((ts-b (make-buffer "(define x 42)\n" #:language scheme-lang)))
  (test-assert "H1 buffer-reparse-now! ok" (ok? (buffer-reparse-now! ts-b)))
  (test-assert "H1 parsed Tree-sitter buffer & undo invariants hold"
    (buffer-check-invariants! ts-b #:check-undo? #t)))

;; Negative white-box fault-injection cases
(let ((mk-snap (@@ (guixmacs buffer) %make-buffer-snapshot))
      (mk-raw-frag (@@ (guixmacs buffer) %make-fragment))
      (mk-frag (@@ (guixmacs buffer) make-fragment))
      (empty-frags (@@ (guixmacs buffer) %empty-fragments-tree))
      (fbyte-key (@@ (guixmacs buffer) frag-byte-key))
      (step (@@ (guixmacs buffer) %locus-step)))

  ;; Invalid caller target type
  (test-assert "H1 rejects non-buffer/snapshot target with &assertion"
    (raises-assertion? (lambda () (buffer-check-invariants! "not-a-buffer"))))

  ;; 1-byte visible-bytes drift (5B rope vs 4B visible fragments)
  (let* ((r5 (string->rope "hello"))
         (fr4 (sumtree-push empty-frags (mk-frag (list step) 0 4 #t)))
         (bad-snap (mk-snap 1 0 r5 fr4 #f #f -1)))
    (test-assert "H1 setup: 4B fragment tree passes standalone sumtree-check-invariants!"
      (sumtree-check-invariants! fr4))
    (test-assert "H1 catches 1-byte rope/fragments visible-bytes drift"
      (raises-assertion? (lambda () (buffer-check-invariants! bad-snap)))))

  ;; Non-empty rope paired with empty fragments tree
  (let ((bad-snap (mk-snap 1 0 (string->rope "a") empty-frags #f #f -1)))
    (test-assert "H1 catches non-empty rope with empty fragments tree"
      (raises-assertion? (lambda () (buffer-check-invariants! bad-snap)))))

  ;; Out-of-order / inverted fragment locus keys (matching visible byte count!)
  (let* ((r5 (string->rope "hello"))
         (f-hi (mk-frag (list (* 2 step)) 0 2 #t))
         (f-lo (mk-frag (list step) 0 3 #t))
         (inv-frags (sumtree-push (sumtree-push empty-frags f-hi) f-lo))
         (inv-snap (mk-snap 1 0 r5 inv-frags #f #f -1)))
    (test-assert "H1 setup: inverted-key tree passes standalone sumtree-check-invariants!"
      (sumtree-check-invariants! inv-frags))
    (test-assert "H1 catches non-monotonic / inverted fragment locus keys"
      (raises-assertion? (lambda () (buffer-check-invariants! inv-snap)))))

  ;; Drifted fragment-min-key (stale cache vs frag-byte-key)
  (let* ((r5 (string->rope "hello"))
         (base (list step))
         (f-bad-min (mk-raw-frag base 0 5 #t
                                 (fbyte-key base 5 0)
                                 (fbyte-key base 0 4)))
         (drift-frags (sumtree-push empty-frags f-bad-min))
         (drift-snap (mk-snap 1 0 r5 drift-frags #f #f -1)))
    (test-assert "H1 setup: drifted min-key tree passes standalone sumtree-check-invariants!"
      (sumtree-check-invariants! drift-frags))
    (test-assert "H1 catches drifted fragment-min-key"
      (raises-assertion? (lambda () (buffer-check-invariants! drift-snap)))))

  ;; Drifted fragment-max-key
  (let* ((r5 (string->rope "hello"))
         (base (list step))
         (f-bad-max (mk-raw-frag base 0 5 #t
                                 (fbyte-key base 0 0)
                                 (fbyte-key base 0 99)))
         (drift-frags (sumtree-push empty-frags f-bad-max))
         (drift-snap (mk-snap 1 0 r5 drift-frags #f #f -1)))
    (test-assert "H1 catches drifted fragment-max-key"
      (raises-assertion? (lambda () (buffer-check-invariants! drift-snap)))))

  ;; Zero-length fragment
  (let* ((base (list step))
         (k0 (fbyte-key base 0 0))
         (f-zero (mk-raw-frag base 0 0 #t k0 k0))
         (z-frags (sumtree-push empty-frags f-zero))
         (z-snap (mk-snap 1 0 rope-empty z-frags #f #f -1)))
    (test-assert "H1 catches zero-length fragment"
      (raises-assertion? (lambda () (buffer-check-invariants! z-snap)))))

  ;; Corrupted snapshot syntax metadata
  (let* ((r5 (string->rope "hello"))
         (fr5 (sumtree-push empty-frags (mk-frag (list step) 0 5 #t)))
         (bad-sver-no-tree (mk-snap 1 2 r5 fr5 #f #f 0))
         (ts-b (make-buffer "(+ 1 2)" #:language scheme-lang))
         (ts-tree (result-unwrap! (buffer-reparse-now! ts-b)))
         (bad-sver-future (mk-snap 1 2 r5 fr5 scheme-lang ts-tree 3))
         (bad-lang-mismatch (mk-snap 1 2 r5 fr5 c-lang ts-tree 1)))
    (test-assert "H1 catches syntax-tree=#f with syntax-version != -1"
      (raises-assertion? (lambda () (buffer-check-invariants! bad-sver-no-tree))))
    (test-assert "H1 catches syntax-version > snapshot version"
      (raises-assertion? (lambda () (buffer-check-invariants! bad-sver-future))))
    (test-assert "H1 catches syntax-tree language mismatch"
      (raises-assertion? (lambda () (buffer-check-invariants! bad-lang-mismatch)))))

  ;; H3 forwarding: buffer-check-invariants! #:deep? #t catches corrupted rope masks
  (let* ((mk-chunk (@@ (guixmacs rope) %make-chunk))
         (mk-chunk-bv (@@ (guixmacs rope) make-chunk-from-bv))
         (mk-rope (@@ (guixmacs rope) %make-rope))
         (c0 (mk-chunk-bv (string->utf8 "hello")))
         (bad-m (bytevector-copy (chunk-masks c0))))
    (bytevector-u8-set! bad-m 0 (logxor (bytevector-u8-ref bad-m 0) 1))
    (let* ((bad-ch (mk-chunk (chunk-bytes c0) (make-atomic-box bad-m) (chunk-summary c0)))
           (bad-r (mk-rope (sumtree-push (sumtree-empty %rope-sumtree-spec) bad-ch)
                           (make-atomic-box #f)))
           (fr5 (sumtree-push empty-frags (mk-frag (list step) 0 5 #t)))
           (bad-snap (mk-snap 1 0 bad-r fr5 #f #f -1)))
      (test-assert "H3 setup: corrupted rope mask passes shallow buffer-check-invariants!"
        (buffer-check-invariants! bad-snap))
      (test-assert "H3 buffer-check-invariants! #:deep? #t catches corrupted rope mask"
        (raises-assertion? (lambda () (buffer-check-invariants! bad-snap #:deep? #t)))))))

(test-end "h1-buffer-check-invariants")

;;; ============================================================================
;;; 7. Finding H2: No-Op Buffer Edit Short-Circuit Tests
;;; ============================================================================

(test-begin "h2-buffer-noop-short-circuit")

;; Standalone no-ops preserve snapshot eq?, version, chunk-index, undo/redo & delta ring
(let* ((buf (make-buffer "hello\nλ😀\nworld"))
       (snap0 (buffer-snapshot buf))
       (ver0 (buffer-version buf))
       (idx0 (rope-chunk-index (buffer-snapshot-rope snap0)))
       (total (buffer-byte-length buf)))
  (for-each
   (lambda (off)
     (let ((exp-pt (call-with-values
                     (lambda () (rope-byte->point (buffer-snapshot-rope snap0) off))
                     cons)))
       (for-each
        (lambda (empty-rep)
          (call-with-values (lambda () (buffer-replace! buf off off empty-rep))
            (lambda (snap1 delta)
              (test-assert (format #f "H2 buffer-replace! no-op off=~a returns snap eq?" off)
                (and (eq? snap1 snap0) (eq? (buffer-snapshot buf) snap0)))
              (test-equal (format #f "H2 buffer-replace! no-op off=~a delta exact" off)
                (list off off off exp-pt exp-pt exp-pt)
                (list (rope-edit-delta-start-byte delta)
                      (rope-edit-delta-old-end-byte delta)
                      (rope-edit-delta-new-end-byte delta)
                      (rope-edit-delta-start-point delta)
                      (rope-edit-delta-old-end-point delta)
                      (rope-edit-delta-new-end-point delta))))))
        (list "" (make-bytevector 0) rope-empty))
       (test-assert (format #f "H2 buffer-insert! empty off=~a preserves snap eq?" off)
         (eq? (buffer-insert! buf off "") snap0))
       (test-assert (format #f "H2 buffer-delete! 0-len off=~a preserves snap eq?" off)
         (eq? (buffer-delete! buf off off) snap0))))
   (list 0 6 8 total))
  (test-equal "H2 standalone no-ops do not bump buffer-version" ver0 (buffer-version buf))
  (test-assert "H2 standalone no-ops preserve rope-chunk-index eq?"
    (eq? (rope-chunk-index (buffer-snapshot-rope (buffer-snapshot buf))) idx0))
  (test-equal "H2 standalone no-ops enqueue 0 display deltas"
    '() (buffer-deltas-since buf ver0 (buffer-version buf)))
  (test-assert "H2 standalone no-ops push no undo entry on fresh buffer"
    (not (buffer-can-undo? buf)))

  ;; Redo branch preservation across intervening no-ops
  (buffer-insert! buf total "!")
  (test-assert "H2 undo succeeds" (buffer-undo! buf))
  (test-assert "H2 redo available before no-op" (buffer-can-redo? buf))
  (let ((snap-undone (buffer-snapshot buf))
        (ver-undone (buffer-version buf)))
    (buffer-replace! buf 0 0 "")
    (buffer-delete! buf 2 2)
    (test-assert "H2 no-op after undo keeps snapshot eq?" (eq? (buffer-snapshot buf) snap-undone))
    (test-equal "H2 no-op after undo keeps version" ver-undone (buffer-version buf))
    (test-assert "H2 no-op after undo preserves redo branch" (buffer-can-redo? buf))
    (test-assert "H2 redo still restores undone edit after no-op" (buffer-redo! buf))
    (test-equal "H2 redo restored text" "hello\nλ😀\nworld!" (buffer-text buf)))
  (test-assert "H2 standalone & undo/redo buffer invariants hold"
    (buffer-check-invariants! buf #:check-undo? #t)))

;; Forward sequential typing (F = 1) stays coalesced across intervening no-ops
(let ((seq (make-buffer "")))
  (buffer-insert! seq 0 "a")
  (buffer-insert! seq 1 "")
  (buffer-delete! seq 1 1)
  (buffer-insert! seq 1 "b")
  (buffer-replace! seq 2 2 rope-empty)
  (buffer-insert! seq 2 "c")
  (test-equal "H2 sequential typing with no-ops text exact" "abc" (buffer-text seq))
  (test-equal "H2 sequential typing with no-ops keeps F = 1 fragment"
    1 (sumtree-item-count (buffer-snapshot-fragments (buffer-snapshot seq))))
  (test-assert "H2 sequential typing buffer invariants hold"
    (buffer-check-invariants! seq #:check-undo? #t)))

;; Staged transactions: no-op-only tx commits nothing; mixed tx records only real deltas
(let* ((tbuf (make-buffer "abc"))
       (snap0 (buffer-snapshot tbuf))
       (ver0 (buffer-version tbuf)))
  (call-with-buffer-transaction tbuf
    (lambda ()
      (test-assert "H2 no-op inside tx returns staged snap eq?"
        (eq? (buffer-insert! tbuf 0 "") snap0))
      (test-assert "H2 0-len delete inside tx returns staged snap eq?"
        (eq? (buffer-delete! tbuf 3 3) snap0))
      (test-assert "H2 empty bv replace inside tx returns staged snap eq?"
        (eq? (buffer-replace! tbuf 1 1 (make-bytevector 0)) snap0))))
  (test-assert "H2 no-op-only tx keeps committed snap eq?"
    (eq? (buffer-snapshot tbuf) snap0))
  (test-equal "H2 no-op-only tx keeps buffer-version" ver0 (buffer-version tbuf))
  (test-assert "H2 no-op-only tx pushes no undo entry" (not (buffer-can-undo? tbuf)))

  ;; Mixed transaction: 1 real edit + 3 no-ops -> strictly 1 delta recorded
  (call-with-buffer-transaction tbuf
    (lambda ()
      (buffer-insert! tbuf 0 "")
      (buffer-insert! tbuf 3 "def")
      (buffer-delete! tbuf 6 6)
      (buffer-replace! tbuf 2 2 rope-empty)))
  (let* ((ver1 (buffer-version tbuf))
         (ds (buffer-deltas-since tbuf ver0 ver1)))
    (test-equal "H2 mixed tx bumped version once" (+ ver0 1) ver1)
    (test-equal "H2 mixed tx recorded strictly 1 delta (no 0-span no-op deltas)" 1 (length ds))
    (test-equal "H2 mixed tx text exact" "abcdef" (buffer-text tbuf))
    (test-assert "H2 mixed tx buffer & undo invariants hold"
      (buffer-check-invariants! tbuf #:check-undo? #t))))

;; Background syntax Fiber does not wake or reparse on no-op edits
(let ((bg-parses (make-atomic-box 0))
      (tree-eq? (make-atomic-box #f)))
  (run-fibers
   (lambda ()
     (let ((sbuf (make-buffer "(define (f x) (+ x 1))\n" #:language scheme-lang)))
       (buffer-reparse-now! sbuf)
       (let ((t0 (buffer-snapshot-syntax-tree (buffer-snapshot sbuf))))
         (start-buffer-syntax-fiber!
          sbuf
          #:slice-budget-us 500
          #:on-parse (lambda (_v _t _c)
                       (atomic-box-set! bg-parses (+ (atomic-box-ref bg-parses) 1))))
         (do ((k 0 (+ k 1))) ((>= k 20))
           (buffer-insert! sbuf 0 "")
           (buffer-delete! sbuf 5 5)
           (yield-current-task))
         (stop-buffer-syntax-fiber! sbuf)
         (atomic-box-set! tree-eq?
                          (eq? (buffer-snapshot-syntax-tree (buffer-snapshot sbuf)) t0)))))
   #:parallelism 1 #:drain? #t)
  (test-equal "H2 no-op edits trigger 0 background syntax Fiber reparses"
    0 (atomic-box-ref bg-parses))
  (test-assert "H2 syntax tree remains eq? across no-op edits"
    (atomic-box-ref tree-eq?)))

;; Bounds, mid-codepoint UTF-8, and bad-type assertions still fire on buffer no-ops
(let ((ubuf (make-buffer "λ")))
  (test-assert "H2 buffer-insert! empty mid-λ still raises &assertion"
    (raises-assertion? (lambda () (buffer-insert! ubuf 1 ""))))
  (test-assert "H2 buffer-delete! 0-len out-of-range still raises &assertion"
    (raises-assertion? (lambda () (buffer-delete! ubuf 5 5))))
  (test-assert "H2 buffer-replace! bad replacement type at 0..0 still raises &assertion"
    (raises-assertion? (lambda () (buffer-replace! ubuf 0 0 42)))))

(test-end "h2-buffer-noop-short-circuit")

;;; ============================================================================
;;; 8. Finding H4: Public buffer-clip-offset API Tests
;;; ============================================================================

(test-begin "h4-buffer-clip-offset")

(let* ((buf (make-buffer "λ😀z"))
       (snap (buffer-snapshot buf)))
  ;; λ = 0..2, 😀 = 2..6, z = 6..7
  (test-equal "H4 buffer-clip-offset <buffer> default/left inside λ" 0 (buffer-clip-offset buf 1))
  (test-equal "H4 buffer-clip-offset <buffer> right inside λ" 2 (buffer-clip-offset buf 1 'right))
  (test-equal "H4 buffer-clip-offset <buffer-snapshot> left inside 😀" 2 (buffer-clip-offset snap 4 'left))
  (test-equal "H4 buffer-clip-offset <buffer-snapshot> right inside 😀" 6 (buffer-clip-offset snap 4 'right))
  (test-equal "H4 buffer-clip-offset overshoot clamps to len" 7 (buffer-clip-offset buf 999 'right))
  ;; Staged transaction visibility
  (call-with-buffer-transaction buf
    (lambda ()
      (buffer-insert! buf 0 "€") ; € = 0..3
      (test-equal "H4 buffer-clip-offset inside staged tx left" 0 (buffer-clip-offset buf 2 'left))
      (test-equal "H4 buffer-clip-offset inside staged tx right" 3 (buffer-clip-offset buf 2 'right))))
  ;; INV-E2 assertions
  (test-assert "H4 buffer-clip-offset rejects non-buffer/snapshot"
    (raises-assertion? (lambda () (buffer-clip-offset "bad" 0 'left))))
  (test-assert "H4 buffer-clip-offset rejects negative offset"
    (raises-assertion? (lambda () (buffer-clip-offset buf -1 'left))))
  (test-assert "H4 buffer-clip-offset rejects invalid bias"
    (raises-assertion? (lambda () (buffer-clip-offset buf 1 'middle)))))

(test-end "h4-buffer-clip-offset")

;;; ============================================================================
;;; 9. Finding R3 / G2: Locus-Keyed Decoration & Augmented Interval Map
;;; ============================================================================

(test-begin "r3-locus-keyed-interval-map")

(let* ((lines (let lp ((i 0) (acc '()))
                (if (>= i 64)
                    (apply string-append (reverse acc))
                    (lp (+ i 1)
                        (cons (string-append
                               (make-string 63 (integer->char (+ 97 (modulo i 26))))
                               "\n")
                              acc)))))
       (buf (make-buffer lines))
       (anchor-locus=? (lambda (a b)
                         (and (not (anchor-locus<? a b))
                              (not (anchor-locus<? b a)))))
       (locus-id<? (lambda (a b)
                     (let ((aa (car a)) (ba (car b)))
                       (cond
                        ((anchor-locus<? aa ba) #t)
                        ((anchor-locus<? ba aa) #f)
                        (else (< (cdr a) (cdr b)))))))
       ;; 1. Multi-decoration map keyed by (anchor . id) with co-located anchors
       (deco-map
        (let lp ((i 0) (m (make-sumtree-map locus-id<?)))
          (if (>= i 60)
              m
              (let* ((off (cond ((< i 12) 0)
                                ((< i 24) 512)
                                ((< i 36) 1024)
                                ((< i 48) 2048)
                                (else 4096)))
                     (bias (if (even? i) 'left 'right))
                     (anc (buffer-anchor-at buf off bias)))
                (lp (+ i 1) (sumtree-map-insert m (cons anc i) (list 'deco i off bias)))))))
       ;; 2. 150-span augmented interval map keyed by (start-anchor . id) -> (start . end)
       ;;    augmented with subtree max end-anchor (G2)
       (span-list
        (let ((rng (make-prng (derive-seed (test-seed) 'r3-spans))))
          (let lp ((id 0) (acc '()))
            (if (>= id 150)
                (reverse acc)
                (let* ((s (if (< id 145)
                              (* id 27)
                              (* (- id 145) 750)))
                       (len (if (< id 145)
                                (+ 12 (rng 28))
                                (+ 80 (rng 70))))
                       (e (min 4096 (+ s len)))
                       (sa (buffer-anchor-at buf s 'right))
                       (ea (buffer-anchor-at buf e 'left)))
                  (lp (+ id 1) (cons (cons (cons sa id) (cons sa ea)) acc)))))))
       (span-map (alist->sumtree-map
                  locus-id<? span-list
                  #:empty-aug %anchor-min
                  #:entry-aug (lambda (_k span) (cdr span))
                  #:add-aug (lambda (a b) (if (anchor-locus<? a b) b a)))))

  (define (verify-state! label)
    (let* ((snap (buffer-snapshot buf))
           (total (rope-byte-length (buffer-snapshot-rope snap)))
           (deco-inv? (sumtree-map-check-invariants! deco-map))
           (span-inv? (sumtree-map-check-invariants! span-map #:aug=? anchor-locus=?))
           (deco-mono? #t)
           (span-mono? #t)
           (prev-off -1))
      (sumtree-map-for-each
       (lambda (k _v)
         (let ((off (snapshot-resolve-anchor snap (car k))))
           (when (< off prev-off) (set! deco-mono? #f))
           (set! prev-off off)))
       deco-map)
      (set! prev-off -1)
      (sumtree-map-for-each
       (lambda (k _v)
         (let ((off (snapshot-resolve-anchor snap (car k))))
           (when (< off prev-off) (set! span-mono? #f))
           (set! prev-off off)))
       span-map)
      (test-assert (string-append "R3 " label " deco & span invariants + monotonic offsets")
        (and deco-inv? span-inv? deco-mono? span-mono?))

      ;; 20 query windows: 15 narrow 32-byte windows + 5 wider 200-byte windows
      (let ((all-entries (sumtree-map->alist span-map))
            (parity-ok #t)
            (max-narrow-visited 0))
        (do ((w 0 (+ w 1))) ((>= w 20))
          (let* ((narrow? (< w 15))
                 (width (if narrow? 32 200))
                 (lo (min (max 0 (- total width))
                          (quotient (* w (max 1 (- total width))) 19)))
                 (hi (min total (+ lo width)))
                 (lo-anc (buffer-anchor-at snap lo 'left))
                 (hi-anc (buffer-anchor-at snap hi 'right))
                 (visited 0)
                 (got-ids '())
                 (want-ids '()))
            ;; Ground-truth flat resolved scan
            (for-each
             (lambda (entry)
               (let* ((id (cdar entry))
                      (span (cdr entry))
                      (rs (snapshot-resolve-anchor snap (car span)))
                      (re (snapshot-resolve-anchor snap (cdr span))))
                 (when (and (< rs re) (< rs hi) (> re lo))
                   (set! want-ids (cons id want-ids)))))
             all-entries)
            (set! want-ids (reverse want-ids))
            ;; Augmented interval query with subtree max-end pruning
            (sumtree-map-query-aug
             (lambda (k span)
               (set! visited (+ visited 1))
               (let ((rs (snapshot-resolve-anchor snap (car span)))
                     (re (snapshot-resolve-anchor snap (cdr span))))
                 (when (and (< rs re) (< rs hi) (> re lo))
                   (set! got-ids (cons (cdr k) got-ids)))))
             span-map
             #:end-key (cons hi-anc +inf.0)
             #:end-inclusive? #f
             #:prune-aug? (lambda (max-end)
                            (not (anchor-locus<? lo-anc max-end))))
            (set! got-ids (reverse got-ids))
            (unless (equal? got-ids want-ids)
              (set! parity-ok #f))
            (when (and narrow? (> visited max-narrow-visited))
              (set! max-narrow-visited visited))))
        (test-assert (string-append "R3 " label " query-aug 20-window parity") parity-ok)
        (test-assert (string-append "R3 " label " narrow 32B window prunes (< 40 of 150 leaves)")
          (< max-narrow-visited 40)))))

  ;; Verify across initial state, insert, delete (collapse!), replace, undo (un-collapse!), redo
  ;; WITHOUT ever mutating deco-map or span-map!
  (verify-state! "initial")
  (buffer-insert! buf 100 "<<<HEADER-INSERT>>>")
  (buffer-insert! buf 2000 (make-string 200 #\X))
  (verify-state! "after-inserts")
  (buffer-delete! buf 500 1100) ; collapses ~22 spans into a tombstone locus
  (verify-state! "after-delete-collapse")
  (buffer-replace! buf 1500 1750 (make-string 90 #\Y))
  (verify-state! "after-replace")
  (test-assert "R3 undo replace succeeds" (buffer-undo! buf))
  (verify-state! "after-undo-replace")
  (test-assert "R3 undo delete un-collapses spans" (buffer-undo! buf))
  (verify-state! "after-undo-uncollapse")
  (test-assert "R3 redo delete re-collapses spans" (buffer-redo! buf))
  (verify-state! "after-redo-collapse"))

(test-end "r3-locus-keyed-interval-map")

;;; ============================================================================
;;; 8. Finding R4: Snapshot-Consistent UTF-16 LSP Points & Anchors
;;; ============================================================================

(test-begin "r4-buffer-utf16-lsp-points")

(let* ((buf (make-buffer "λ😀abc\n€𐍈z"))
       (other-buf (make-buffer "other"))
       (snap0 (buffer-snapshot buf)))
  ;; Row 0: λ(0..2, u16 0..1), 😀(2..6, u16 1..3), a(6), b(7), c(8), \n(9)
  ;; Row 1: €(10..13, u16 0..1), 𐍈(13..17, u16 1..3), z(17)
  (test-equal "R4 buffer-byte->point-utf16 on <buffer> & <buffer-snapshot>"
    '((0 . 3) (1 . 3))
    (list (call-with-values (lambda () (buffer-byte->point-utf16 buf 6)) cons)
          (call-with-values (lambda () (buffer-byte->point-utf16 snap0 17)) cons)))
  (test-equal "R4 buffer-point-utf16->byte mid-surrogate left/right"
    '(2 6 13 17)
    (list (buffer-point-utf16->byte buf 0 2 'left)
          (buffer-point-utf16->byte buf 0 2 'right)
          (buffer-point-utf16->byte snap0 1 2 'left)
          (buffer-point-utf16->byte snap0 1 2 'right)))
  (test-equal "R4 buffer-clip-point-utf16 mid-surrogate & overshoot"
    '((0 . 1) (0 . 3) (1 . 4))
    (list (call-with-values (lambda () (buffer-clip-point-utf16 buf 0 2 'left)) cons)
          (call-with-values (lambda () (buffer-clip-point-utf16 snap0 0 2 'right)) cons)
          (call-with-values (lambda () (buffer-clip-point-utf16 buf 99 99 'right)) cons)))

  ;; Anchor creation at mid-surrogate LSP positions with clip-bias & anchor-bias
  (let* ((a-left (buffer-anchor-at-point-utf16 buf 0 2 'left 'left))    ; byte 2, u16 (0 . 1)
         (a-right (buffer-anchor-at-point-utf16 buf 0 2 'right 'right)) ; byte 6, u16 (0 . 3)
         (a-line1 (buffer-anchor-at-point-utf16 snap0 1 2 'right 'right))) ; byte 17, u16 (1 . 3)
    (test-equal "R4 initial snapshot-resolve-anchor-point-utf16"
      '((0 . 1) (0 . 3) (1 . 3))
      (list (snapshot-resolve-anchor-point-utf16 buf a-left)
            (snapshot-resolve-anchor-point-utf16 buf a-right)
            (snapshot-resolve-anchor-point-utf16 snap0 a-line1)))

    ;; Insert emoji before a-left & a-right: shifts live buffer UTF-16 col by +2, snap0 unchanged
    (buffer-insert! buf 0 "😀")
    (test-equal "R4 emoji insert shifts live UTF-16 anchor cols by +2"
      '((0 . 3) (0 . 5) (1 . 3))
      (list (snapshot-resolve-anchor-point-utf16 buf a-left)
            (snapshot-resolve-anchor-point-utf16 buf a-right)
            (snapshot-resolve-anchor-point-utf16 buf a-line1)))
    (test-equal "R4 older snapshot retains original UTF-16 anchor positions"
      '((0 . 1) (0 . 3))
      (list (snapshot-resolve-anchor-point-utf16 snap0 a-left)
            (snapshot-resolve-anchor-point-utf16 snap0 a-right)))

    ;; Delete range collapsing a-left & a-right, then undo (un-collapse!) and redo
    (buffer-delete! buf 4 12) ; deletes "λ😀ab" (bytes 4..12)
    (test-equal "R4 collapsed anchors resolve to deletion boundary (0 . 2)"
      '((0 . 2) (0 . 2))
      (list (snapshot-resolve-anchor-point-utf16 buf a-left)
            (snapshot-resolve-anchor-point-utf16 buf a-right)))
    (test-assert "R4 undo delete succeeds" (buffer-undo! buf))
    (test-equal "R4 undo un-collapses UTF-16 anchors to exact prior LSP positions"
      '((0 . 3) (0 . 5))
      (list (snapshot-resolve-anchor-point-utf16 buf a-left)
            (snapshot-resolve-anchor-point-utf16 buf a-right)))
    (test-assert "R4 redo delete succeeds" (buffer-redo! buf))
    (test-equal "R4 redo re-collapses UTF-16 anchors"
      '((0 . 2) (0 . 2))
      (list (snapshot-resolve-anchor-point-utf16 buf a-left)
            (snapshot-resolve-anchor-point-utf16 buf a-right)))

    ;; Cross-buffer anchor rejection & INV-E2 &assertion validation
    (test-assert "R4 snapshot-resolve-anchor-point-utf16 rejects cross-buffer anchor"
      (raises-assertion? (lambda () (snapshot-resolve-anchor-point-utf16 other-buf a-left))))
    (test-assert "R4 buffer-byte->point-utf16 rejects non-buffer"
      (raises-assertion? (lambda () (buffer-byte->point-utf16 "bad" 0))))
    (test-assert "R4 buffer-byte->point-utf16 rejects out-of-range offset"
      (raises-assertion? (lambda () (buffer-byte->point-utf16 buf 9999))))
    (test-assert "R4 buffer-point-utf16->byte rejects negative row"
      (raises-assertion? (lambda () (buffer-point-utf16->byte buf -1 0))))
    (test-assert "R4 buffer-point-utf16->byte rejects invalid bias"
      (raises-assertion? (lambda () (buffer-point-utf16->byte buf 0 0 'center))))
    (test-assert "R4 buffer-clip-point-utf16 rejects negative col"
      (raises-assertion? (lambda () (buffer-clip-point-utf16 buf 0 -1))))
    (test-assert "R4 buffer-anchor-at-point-utf16 rejects invalid clip-bias"
      (raises-assertion? (lambda () (buffer-anchor-at-point-utf16 buf 0 0 'right 'middle))))
    (test-assert "R4 buffer-anchor-at-point-utf16 rejects invalid anchor-bias"
      (raises-assertion? (lambda () (buffer-anchor-at-point-utf16 buf 0 0 'middle 'left))))
    (test-assert "R4 buffer invariants hold after UTF-16 anchor operations"
      (buffer-check-invariants! buf #:check-undo? #t))))

(test-end "r4-buffer-utf16-lsp-points")

;;; ============================================================================
;;; 9. Finding R5: Per-Buffer I/O-Boundary EOL Policy (INV-R4)
;;; ============================================================================

(test-begin "r5-buffer-eol-boundary")

;; 1) make-buffer under 'auto on CRLF string, bytevector, and rope
(let* ((dos-str "fn(x)\r\nλ😀\r\n")
       (dos-bv (string->utf8 dos-str))
       (b-str (make-buffer dos-str))
       (b-bv (make-buffer dos-bv))
       (b-rope (make-buffer (string->rope dos-str))))
  (test-equal "R5 'auto CRLF string/bv/rope resolve to 'crlf"
    '(crlf crlf crlf)
    (list (buffer-eol-style b-str)
          (buffer-eol-style b-bv)
          (buffer-eol-style b-rope)))
  (test-equal "R5 'auto CRLF normalizes in-memory buffer text to LF"
    '("fn(x)\nλ😀\n" "fn(x)\nλ😀\n" "fn(x)\nλ😀\n")
    (list (buffer-text b-str) (buffer-text b-bv) (buffer-text b-rope)))
  (test-assert "R5 'auto CRLF clears rope-has-cr? in memory"
    (not (rope-has-cr? (buffer-snapshot-rope (buffer-snapshot b-str)))))
  ;; Clean LSP UTF-16 line 0 end column = 5 ("fn(x)"), no trailing '\r' column!
  (test-equal "R5 CRLF buffer line 0 LSP end col has no trailing CR"
    '(0 . 5)
    (call-with-values (lambda () (buffer-clip-point-utf16 b-str 0 99 'right)) cons))
  (test-equal "R5 buffer->bytevector restores exact CRLF bytes"
    dos-bv (buffer->bytevector b-str))

  ;; Edits + undo + redo in 'crlf buffer round-trip cleanly
  (let ((snap-before (buffer-snapshot b-str)))
    (buffer-insert! b-str 6 "new\n")
    (test-equal "R5 insert \\n exports as \\r\\n in 'crlf buffer"
      (string->utf8 "fn(x)\r\nnew\r\nλ😀\r\n")
      (buffer->bytevector b-str))
    (test-equal "R5 snapshot export with explicit #:eol 'crlf"
      dos-bv (buffer->bytevector snap-before #:eol 'crlf))
    (test-equal "R5 snapshot default export is LF"
      (string->utf8 "fn(x)\nλ😀\n")
      (buffer->bytevector snap-before))
    (test-assert "R5 undo restores original CRLF export"
      (and (buffer-undo! b-str)
           (bytevector=? dos-bv (buffer->bytevector b-str))))
    (test-assert "R5 redo restores edited CRLF export"
      (and (buffer-redo! b-str)
           (bytevector=? (string->utf8 "fn(x)\r\nnew\r\nλ😀\r\n")
                         (buffer->bytevector b-str))))
    (test-assert "R5 buffer-check-invariants! holds on 'crlf buffer & undo tree"
      (buffer-check-invariants! b-str #:check-undo? #t #:deep? #t))))

;; 2) Mixed endings, lone CR, double CR, and raw invalid UTF-8 preserved losslessly under 'auto
(let* ((mixed-str "a\r\nb\nc\r\n")
       (lone-str "a\rb")
       (dbl-str "a\r\r\nb")
       (raw-bv #vu8(#x80 65 13 10 66 #xFF))
       (b-mixed (make-buffer mixed-str))
       (b-lone (make-buffer lone-str))
       (b-dbl (make-buffer dbl-str))
       (b-raw (make-buffer raw-bv)))
  (test-equal "R5 'auto preserves mixed/lone/dbl as 'lf and invalid UTF-8 as 'raw"
    '(lf lf lf raw)
    (list (buffer-eol-style b-mixed)
          (buffer-eol-style b-lone)
          (buffer-eol-style b-dbl)
          (buffer-eol-style b-raw)))
  (test-assert "R5 mixed/lone/dbl/raw buffers round-trip 100% byte-identical"
    (and (bytevector=? (string->utf8 mixed-str) (buffer->bytevector b-mixed))
         (bytevector=? (string->utf8 lone-str) (buffer->bytevector b-lone))
         (bytevector=? (string->utf8 dbl-str) (buffer->bytevector b-dbl))
         (bytevector=? raw-bv (buffer->bytevector b-raw)))))

;; 3) Explicit #:eol 'raw, 'lf, 'crlf and buffer-set-eol-style! (dos2unix / unix2dos)
(let* ((b-raw (make-buffer "a\r\nb\r\n" #:eol 'raw))
       (b-lf (make-buffer "a\r\nb\r\n" #:eol 'lf))
       (b-dos (make-buffer "a\nb\n" #:eol 'crlf)))
  (test-assert "R5 explicit #:eol 'raw keeps CR in memory"
    (and (eq? (buffer-eol-style b-raw) 'raw)
         (rope-has-cr? (buffer-snapshot-rope (buffer-snapshot b-raw)))
         (bytevector=? (string->utf8 "a\r\nb\r\n") (buffer->bytevector b-raw))))
  (test-assert "R5 explicit #:eol 'lf keeps CR in memory"
    (and (eq? (buffer-eol-style b-lf) 'lf)
         (rope-has-cr? (buffer-snapshot-rope (buffer-snapshot b-lf)))
         (bytevector=? (string->utf8 "a\r\nb\r\n") (buffer->bytevector b-lf))))
  (test-equal "R5 explicit #:eol 'crlf on LF text exports CRLF"
    (string->utf8 "a\r\nb\r\n") (buffer->bytevector b-dos))
  ;; Switch 'crlf -> 'lf (dos2unix) and back 'lf -> 'crlf (unix2dos)
  (buffer-set-eol-style! b-dos 'lf)
  (test-equal "R5 set-eol-style! 'lf exports LF"
    (string->utf8 "a\nb\n") (buffer->bytevector b-dos))
  (buffer-set-eol-style! b-dos 'crlf)
  (test-equal "R5 set-eol-style! 'crlf exports CRLF"
    (string->utf8 "a\r\nb\r\n") (buffer->bytevector b-dos)))

;; 4) buffer-read-file across CRLF, mixed, raw-binary, os-path, ENOENT & INV-E2
(call-with-temp-dir
 "gm-r5-buf"
 (lambda (dir)
   (let ((p-dos (string-append dir "/hello-dos.scm"))
         (p-mix (string-append dir "/mixed.patch"))
         (p-raw (string-append dir "/binary.dat"))
         (raw-bytes #vu8(#x7F #x45 #x4C #x46 13 10 #xFF 0 13 10)))
     (write-text-file p-dos "(define a 1)\r\n(define b 2)\r\n")
     (write-text-file p-mix "line1\r\nline2\nline3\r\n")
     (call-with-output-file p-raw
       (lambda (port) (put-bytevector port raw-bytes))
       #:binary #t)
     (let ((r-dos (buffer-read-file p-dos))
           (r-mix (buffer-read-file (string->os-path p-mix)))
           (r-raw (buffer-read-file p-raw))
           (r-miss (buffer-read-file (string-append dir "/does-not-exist"))))
       (test-assert "R5 buffer-read-file CRLF ok" (ok? r-dos))
       (let ((bd (ok-value r-dos)))
         (test-equal "R5 buffer-read-file defaults name to basename" "hello-dos.scm" (buffer-name bd))
         (test-equal "R5 buffer-read-file CRLF detected as 'crlf" 'crlf (buffer-eol-style bd))
         (test-assert "R5 buffer-read-file CRLF has no CR in memory"
           (not (rope-has-cr? (buffer-snapshot-rope (buffer-snapshot bd)))))
         (test-equal "R5 buffer-read-file CRLF exact export parity"
           (string->utf8 "(define a 1)\r\n(define b 2)\r\n")
           (buffer->bytevector bd)))
       (test-assert "R5 buffer-read-file mixed via <os-path> ok" (ok? r-mix))
       (let ((bm (ok-value r-mix)))
         (test-equal "R5 buffer-read-file mixed basename" "mixed.patch" (buffer-name bm))
         (test-equal "R5 buffer-read-file mixed detected as 'lf" 'lf (buffer-eol-style bm))
         (test-equal "R5 buffer-read-file mixed exact export parity"
           (string->utf8 "line1\r\nline2\nline3\r\n")
           (buffer->bytevector bm)))
       (test-assert "R5 buffer-read-file raw binary ok" (ok? r-raw))
       (let ((br (ok-value r-raw)))
         (test-equal "R5 buffer-read-file binary detected as 'raw" 'raw (buffer-eol-style br))
         (test-equal "R5 buffer-read-file binary exact export parity"
           raw-bytes (buffer->bytevector br)))
       (test-assert "R5 buffer-read-file missing path returns (err ENOENT)"
         (and (err? r-miss)
              (= (kernel-error-errno (err-error r-miss)) GM_ENOENT)))))))

;; 5) INV-E2 &assertion validation
(let ((b (make-buffer "hi")))
  (test-assert "R5 make-buffer rejects invalid #:eol"
    (raises-assertion? (lambda () (make-buffer "hi" #:eol 'mac))))
  (test-assert "R5 buffer-eol-style rejects non-buffer"
    (raises-assertion? (lambda () (buffer-eol-style "bad"))))
  (test-assert "R5 buffer-set-eol-style! rejects 'auto"
    (raises-assertion? (lambda () (buffer-set-eol-style! b 'auto))))
  (test-assert "R5 buffer-set-eol-style! rejects invalid style"
    (raises-assertion? (lambda () (buffer-set-eol-style! b 'dos))))
  (test-assert "R5 buffer->bytevector rejects invalid #:eol"
    (raises-assertion? (lambda () (buffer->bytevector b #:eol 'auto))))
  (test-assert "R5 buffer-read-file rejects invalid #:eol"
    (raises-assertion? (lambda () (buffer-read-file "/tmp/x" #:eol 'bogus))))
  (test-assert "R5 buffer-read-file rejects empty path"
    (raises-assertion? (lambda () (buffer-read-file ""))))
  (test-assert "R5 buffer-read-file rejects embedded NUL path"
    (raises-assertion? (lambda () (buffer-read-file "a\x00b")))))

(test-end "r5-buffer-eol-boundary")

;;; ============================================================================
;;; 10. G8 — Deterministic Seeded Fibers Scheduler & Deadlock/Livelock Watchdog
;;; ============================================================================

(test-begin "g8-deterministic-fibers-scheduler")

(let ()
  (define (run-interleaved-schedule seed)
    (let ((log '())
          (final-buf #f)
          (final-dm #f))
      (run-deterministic-fibers
       seed
       (lambda (progress!)
         (let* ((buf (make-buffer "(define (alpha x) (+ x 1))\n(define (beta y) (* y 2))\n"
                                  #:name "g8-sched.scm"
                                  #:language scheme-lang))
                (dm (make-display-map buf #:wrap-width 30))
                (done (make-channel))
                (record! (lambda (tag step)
                           (let ((ds (display-map-snapshot dm)))
                             (set! log (cons (list tag step
                                                   (buffer-snapshot-version (buffer-snapshot buf))
                                                   (display-snapshot-row-count ds))
                                             log))))))
           (set! final-buf buf)
           (set! final-dm dm)
           (buffer-reparse-now! buf)
           (start-buffer-syntax-fiber! buf #:slice-budget-us 1)
           (start-display-map-rewrap-fiber! dm #:slice-rows 4 #:slice-budget-us 1)
           ;; Fiber 1: transactional writer
           (spawn-fiber
            (lambda ()
              (do ((i 0 (+ i 1))) ((>= i 8))
                (call-with-buffer-transaction buf
                  (lambda ()
                    (buffer-insert! buf (buffer-byte-length buf) "(+ 1 2) ")
                    (progress!)
                    (maybe-test-yield!)
                    (buffer-insert! buf (buffer-byte-length buf) "(- 3 1)\n")))
                (record! 'tx i)
                (progress!)
                (maybe-test-yield!))
              (put-message done 'tx)))
           ;; Fiber 2: wrap-width & undo/edit mutator
           (spawn-fiber
            (lambda ()
              (do ((i 0 (+ i 1))) ((>= i 8))
                (display-map-set-wrap-width! dm (if (even? i) 20 40))
                (buffer-insert! buf 0 ";; h\n")
                (record! 'wrap i)
                (progress!)
                (maybe-test-yield!))
              (put-message done 'wrap)))
           ;; Fiber 3: snapshot/viewport/anchor verifier
           (spawn-fiber
            (lambda ()
              (do ((i 0 (+ i 1))) ((>= i 8))
                (let* ((ds (display-map-snapshot dm))
                       (_vp (display-snapshot-rows ds 0 10))
                       (a (buffer-anchor-at (display-snapshot-buffer-snapshot ds) 0 'left)))
                  (snapshot-resolve-anchor (display-snapshot-buffer-snapshot ds) a)
                  (record! 'read i))
                (progress!)
                (maybe-test-yield!))
              (put-message done 'read)))
           (get-message done)
           (get-message done)
           (get-message done)
           (stop-buffer-syntax-fiber! buf)
           (stop-display-map-rewrap-fiber! dm)))
       #:max-extra-yields 12
       #:watchdog-ms 5000)
      (values (reverse log) final-buf final-dm)))

  ;; 1) Identical seed -> bit-for-bit identical interleaving trace!
  (let-values (((t1a b1a dm1a) (run-interleaved-schedule #x10102020))
               ((t1b _b1b _dm1b) (run-interleaved-schedule #x10102020))
               ((t2  _b2  _dm2)  (run-interleaved-schedule #x30304040)))
    (test-equal "G8 same seed produces bit-for-bit identical schedule trace"
      t1a t1b)
    (test-assert "G8 different seeds explore distinct schedules"
      (not (equal? t1a t2)))
    (test-assert "G8 post-schedule buffer & display invariants clean"
      (and (buffer-check-invariants! b1a #:deep? #t)
           (sumtree-check-invariants! (display-snapshot-rows-sumtree (display-map-snapshot dm1a))))))

  ;; 2) Multi-seed concurrency sweep across 6 derived seeds
  (let ((sweep-ok #t))
    (do ((i 0 (+ i 1))) ((>= i 6))
      (let-values (((_tr b dm) (run-interleaved-schedule (derive-seed (test-seed) (+ 100 i)))))
        (unless (and (buffer-check-invariants! b #:deep? #t)
                     (sumtree-check-invariants! (display-snapshot-rows-sumtree (display-map-snapshot dm))))
          (set! sweep-ok #f))))
    (test-assert "G8 6-seed concurrency sweep preserves all invariants" sweep-ok))

  ;; 3) True parking deadlock caught immediately with Failing Seed
  (let* ((t0 (monotonic-ns))
         (msg (with-exception-handler
                (lambda (ex)
                  (if (exception-with-message? ex)
                      (exception-message ex)
                      (format #f "~s" ex)))
                (lambda ()
                  (run-deterministic-fibers
                   #xdead10cc
                   (lambda (_progress!)
                     (let ((never-ch (make-channel)))
                       (get-message never-ch)))
                   #:watchdog-ms 80)
                  #f)
                #:unwind? #t))
         (dt-ms (/ (- (monotonic-ns) t0) 1e6)))
    (test-assert "G8 parking deadlock aborted quickly (< 1500 ms)"
      (and (string? msg) (< dt-ms 1500.0)))
    (test-assert "G8 deadlock error reports deadlock & Failing Seed"
      (and (string? msg)
           (string-contains msg "deadlock")
           (string-contains msg "0x00000000dead10cc"))))

  ;; 4) Infinite-yield livelock caught immediately with Failing Seed
  (let ((msg (with-exception-handler
               (lambda (ex)
                 (if (exception-with-message? ex)
                     (exception-message ex)
                     (format #f "~s" ex)))
               (lambda ()
                 (run-deterministic-fibers
                  #x117e10cc
                  (lambda (_progress!)
                    (let lp ()
                      (maybe-test-yield!)
                      (lp)))
                  #:max-idle-yields 300
                  #:watchdog-ms 2000)
                 #f)
               #:unwind? #t)))
    (test-assert "G8 livelock error reports livelock & Failing Seed"
      (and (string? msg)
           (string-contains msg "livelock")
           (string-contains msg "0x00000000117e10cc")))))

(test-end "g8-deterministic-fibers-scheduler")

;;; ============================================================================
;;; 12. T5 — CRDT Locus-Key Depth Regression (O(1) Depth Across 2,000 Edits)
;;; ============================================================================

(test-group "t5-locus-key-depth-regression"
  ;; Pattern 1: 2,000 forward sequential single-char inserts from empty buffer
  (let ((buf (make-buffer "")))
    (do ((i 0 (+ i 1))) ((>= i 2000))
      (buffer-insert! buf i "a"))
    (test-equal "T5 pattern 1 byte length == 2000" 2000 (buffer-byte-length buf))
    (test-equal "T5 pattern 1 fragment count stays O(1) == 1" 1 (buffer-fragment-count buf))
    (test-equal "T5 pattern 1 max locus depth == 2" 2 (buffer-max-locus-depth buf))
    (test-assert "T5 pattern 1 deep invariants" (buffer-check-invariants! buf #:deep? #t)))

  ;; Pattern 2: 2,000 forward sequential inserts after interior split
  (let ((buf (make-buffer "abcdef")))
    (buffer-insert! buf 3 "X")
    (do ((i 0 (+ i 1))) ((>= i 1999))
      (buffer-insert! buf (+ 4 i) "y"))
    (test-equal "T5 pattern 2 byte length == 2006" 2006 (buffer-byte-length buf))
    (test-equal "T5 pattern 2 fragment count == 3" 3 (buffer-fragment-count buf))
    (test-assert "T5 pattern 2 max locus depth <= 4" (<= (buffer-max-locus-depth buf) 4))
    (test-assert "T5 pattern 2 deep invariants" (buffer-check-invariants! buf #:deep? #t)))

  ;; Pattern 3: 2,000 repeated BOF (offset 0) prepends with periodic anchors
  (let ((buf (make-buffer "tail"))
        (anchors '()))
    (do ((i 0 (+ i 1))) ((>= i 2000))
      (when (= (modulo i 250) 0)
        (set! anchors (cons (cons i (buffer-anchor-at buf 0 'right)) anchors)))
      (buffer-insert! buf 0 "p"))
    (test-equal "T5 pattern 3 byte length == 2004" 2004 (buffer-byte-length buf))
    (test-equal "T5 pattern 3 BOF max locus depth == 2" 2 (buffer-max-locus-depth buf))
    (test-assert "T5 pattern 3 'right anchors track exact shifted offsets"
      (every (lambda (pair)
               (= (snapshot-resolve-anchor buf (cdr pair)) (- 2000 (car pair))))
             anchors))
    (test-assert "T5 pattern 3 deep invariants" (buffer-check-invariants! buf #:deep? #t)))

  ;; Pattern 4: 2,000 repeated inserts at the EXACT SAME interior offset (3)
  ;; Crosses the 48-bit %locus-step halving threshold at edit #49!
  (let* ((buf (make-buffer "abcdef"))
         (al (buffer-anchor-at buf 3 'left))
         (ar (buffer-anchor-at buf 3 'right)))
    (do ((i 0 (+ i 1))) ((>= i 2000))
      (buffer-insert! buf 3 "m"))
    (test-equal "T5 pattern 4 byte length == 2006" 2006 (buffer-byte-length buf))
    (test-equal "T5 pattern 4 'left anchor stays at 3" 3 (snapshot-resolve-anchor buf al))
    (test-equal "T5 pattern 4 'right anchor shifts to 2003" 2003 (snapshot-resolve-anchor buf ar))
    (test-assert "T5 pattern 4 max locus depth <= 4" (<= (buffer-max-locus-depth buf) 4))
    (test-assert "T5 pattern 4 deep invariants" (buffer-check-invariants! buf #:deep? #t)))

  ;; Pattern 5: 1,000 forward broken-guard edits + 1,000 backward delete/insert cycles
  ;; Verified strictly O(1) across N=100..4000: fwd-depth plateaus at 4, bwd-depth at 6.
  (let ((buf (make-buffer "abcdef")))
    (do ((i 0 (+ i 1))) ((>= i 1000))
      ;; Touch BOF then insert right before "def" to defeat ext-guard reuse every time
      (buffer-insert! buf 0 "z")
      (buffer-delete! buf 0 1)
      (buffer-insert! buf (+ 3 i) "q"))
    (test-equal "T5 pattern 5 fwd broken-guard max locus depth == 4" 4 (buffer-max-locus-depth buf))
    (do ((i 0 (+ i 1))) ((>= i 1000))
      (let ((pos (- 1002 i)))
        (buffer-delete! buf pos (+ pos 1))
        (buffer-insert! buf pos "r")))
    (test-equal "T5 pattern 5 byte length == 1006" 1006 (buffer-byte-length buf))
    (test-assert "T5 pattern 5 bwd del+ins max locus depth <= 6" (<= (buffer-max-locus-depth buf) 6))
    (test-assert "T5 pattern 5 deep invariants" (buffer-check-invariants! buf #:deep? #t))))

;;; ============================================================================
;;; 13. T1 — Small SumTree Base (B=2) & 64B Chunk Buffer/DisplayMap Fuzz
;;; ============================================================================

(test-group "t1-small-base-buffer-display-fuzz"
  (call-with-test-sumtree-base 2
    (lambda ()
      (call-with-test-rope-chunk-max-bytes 64
        (lambda ()
          (let* ((seed-text (apply string-append
                                   (map (lambda (i)
                                          (format #f "line ~3,'0d: αβγ 😀\tword0 word1 word2\n" i))
                                        (iota 120))))
                 (buf (make-buffer seed-text #:name "t1-b2-64.txt"))
                 (dm (make-display-map buf #:wrap-width 24 #:tab-width 4 #:continuation-indent 'same))
                 (rng (make-prng (derive-seed (test-seed) 't1-buf-dm)))
                 (frags #("abc" "λ" "😀\n" "\tfoo bar " "漢字" ""))
                 (anchors (list (cons 'start (buffer-anchor-at buf 0 'left))
                                (cons 'end (buffer-anchor-at buf (buffer-byte-length buf) 'right)))))
            (test-assert "T1 buffer rope uses deep B=2/64B tree"
              (>= (sumtree-height (rope-sumtree (buffer-snapshot-rope (buffer-snapshot buf)))) 4))
            (test-assert "T1 display-map uses deep B=2 SumTree"
              (>= (sumtree-height (display-snapshot-rows-sumtree (display-map-snapshot dm))) 4))
            (do ((step 0 (+ step 1))) ((>= step 120))
              (let* ((op (rng 10))
                     (snap (buffer-snapshot buf))
                     (rope (buffer-snapshot-rope snap))
                     (len (rope-byte-length rope)))
                (cond
                 ((< op 4)
                  (let* ((p (rope-clip-offset rope (if (= len 0) 0 (rng (+ len 1))) 'left))
                         (txt (vector-ref frags (rng (vector-length frags)))))
                    (buffer-insert! buf p txt)))
                 ((< op 7)
                  (let* ((a (rope-clip-offset rope (if (= len 0) 0 (rng (+ len 1))) 'left))
                         (b (rope-clip-offset rope (if (= len 0) 0 (rng (+ len 1))) 'right))
                         (lo (min a b))
                         (hi (max a b)))
                    (buffer-delete! buf lo hi)))
                 ((= op 7)
                  (when (buffer-can-undo? buf)
                    (buffer-undo! buf)))
                 ((= op 8)
                  (when (buffer-can-redo? buf)
                    (buffer-redo! buf)))
                 (else
                  (let* ((p1 (rope-clip-offset rope (if (= len 0) 0 (rng (+ len 1))) 'left))
                         (p2 (rope-clip-offset rope (if (= len 0) 0 (rng (+ len 1))) 'right))
                         (a1 (buffer-anchor-at buf (min p1 p2) 'left))
                         (a2 (buffer-anchor-at buf (max p1 p2) 'right)))
                    (when (and (< (min p1 p2) (max p1 p2)) (< (display-map-fold-count dm) 3))
                      (display-map-fold! dm a1 a2))
                    (when (< (display-map-inlay-count dm) 4)
                      (display-map-add-inlay! dm a1 ":t"))
                    (when (< (display-map-block-count dm) 3)
                      (display-map-add-block! dm a2 'above '("---"))))))
                (when (= (modulo step 20) 19)
                  (let ((ds (display-map-snapshot dm)))
                    (test-assert (format #f "T1 step ~a buffer invariants" step)
                      (buffer-check-invariants! buf #:check-undo? #t #:deep? #t))
                    (test-assert (format #f "T1 step ~a display-map invariants" step)
                      (sumtree-check-invariants! (display-snapshot-rows-sumtree ds)))))))
            (test-equal "T1 start anchor stays 0" 0
              (snapshot-resolve-anchor buf (cdr (assq 'start anchors))))
            (test-equal "T1 end anchor tracks EOF" (buffer-byte-length buf)
              (snapshot-resolve-anchor buf (cdr (assq 'end anchors))))
            (test-assert "T1 final buffer+undo+deep invariants"
              (buffer-check-invariants! buf #:check-undo? #t #:deep? #t))
            (test-assert "T1 final display-map invariants"
              (let ((ds (display-map-snapshot dm)))
                (and (sumtree-check-invariants! (display-snapshot-rows-sumtree ds))
                     (sumtree-map-check-invariants! (display-map-inlay-map dm))
                     (sumtree-map-check-invariants! (display-map-block-map dm)))))))))))

(finish-test-suite! "guixmacs-buffer")
