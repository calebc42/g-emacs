;;; guixmacs --- Milestone 1B SRFI-64 tests & performance gates for Tree-sitter engine
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-4)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 exceptions)
             (ice-9 threads)
             (oop goops)
             (fibers)
             (fibers channels)
             (fibers scheduler)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs env)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs image)
             (guixmacs inspect))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-treesitter.scm"))
                "/test-support.scm"))

(define (median-ns samples)
  (let* ((sorted (sort samples <))
         (n (length sorted)))
    (list-ref sorted (quotient n 2))))

(test-begin "guixmacs-treesitter")

;;; ============================================================================
;;; 1. Grammar Loading & Pinned Identity (INV-TS1)
;;; ============================================================================

(test-begin "grammar-loading")

(define scheme-lang-res (ts-load-language 'scheme))
(test-assert "ts-load-language scheme succeeds" (ok? scheme-lang-res))
(define scheme-lang (result-unwrap! scheme-lang-res))

(define c-lang-res (ts-load-language 'c))
(test-assert "ts-load-language c succeeds" (ok? c-lang-res))
(define c-lang (result-unwrap! c-lang-res))

(test-equal "pinned grammar idempotent reload returns same ID (INV-TS1)"
  (ts-language-id scheme-lang)
  (ts-language-id (result-unwrap! (ts-load-language 'scheme))))

(test-assert "scheme ABI version is valid (>= 13)"
  (>= (ts-language-abi-version scheme-lang) 13))

(test-assert "missing grammar returns (err <kernel-error>)"
  (let ((r (ts-load-language 'nonexistent-language-xyz)))
    (and (err? r)
         (= (kernel-error-errno (err-error r)) GM_ENOENT))))

(test-end "grammar-loading")

;;; ============================================================================
;;; 2. Full Parse, Node Navigation & UTF-8 Fidelity
;;; ============================================================================

(test-begin "parse-and-nodes")

(let* ((src ";; λ comment\n(define (add-one x)\n  (+ x 1))\n(let ((λ 42)) (add-one λ))\n")
       (rope (string->rope src))
       (parser (make-ts-parser scheme-lang))
       (tree (result-unwrap! (ts-parse-rope parser rope)))
       (root (ts-tree-root-node tree)))
  (test-equal "scheme root type is program" "program" (ts-node-type root))
  (test-assert "scheme root is named" (ts-node-named? root))
  (test-assert "scheme root has no syntax errors" (not (ts-node-has-error? root)))
  (test-equal "root spans entire rope bytes" (rope-byte-length rope) (ts-node-end-byte root))
  (test-assert "root has >= 3 named children" (>= (ts-node-named-child-count root) 3))
  (let ((first-def (ts-node-named-child root 1)))
    (test-equal "second named child is list" "list" (ts-node-type first-def))
    (test-equal "node text matches slice"
      "(define (add-one x)\n  (+ x 1))"
      (ts-node-text first-def rope))
    (test-equal "parent of child is root" "program" (ts-node-type (ts-node-parent first-def)))
    (test-assert "next-named-sibling exists" (ts-node? (ts-node-next-named-sibling first-def)))
    (let* ((x-byte (rope-point->byte rope 1 17))
           (desc (ts-node-named-descendant-for-byte-range root x-byte (+ x-byte 1))))
      (test-equal "descendant at 'x' is symbol" "symbol" (ts-node-type desc))
      (test-equal "descendant text is x" "x" (ts-node-text desc rope))))
  (ts-tree-free! tree)
  (test-assert "freed tree reports alive? #f" (not (ts-tree-alive? tree)))
  (ts-parser-free! parser)
  (test-assert "freed parser reports alive? #f" (not (ts-parser-alive? parser))))

(let* ((c-src "/* C11 */\nint add_one(int x) {\n  return x + 1;\n}\n")
       (rope (string->rope c-src))
       (parser (make-ts-parser c-lang))
       (tree (result-unwrap! (ts-parse-rope parser rope)))
       (root (ts-tree-root-node tree))
       (fn-def (ts-node-named-child root 1)))
  (test-equal "C root type is translation_unit" "translation_unit" (ts-node-type root))
  (test-assert "C root has no errors" (not (ts-node-has-error? root)))
  (test-equal "C child is function_definition" "function_definition" (ts-node-type fn-def))
  (test-assert "C field lookup 'declarator' works"
    (let ((decl (ts-node-child-by-field-name fn-def 'declarator)))
      (and (ts-node? decl) (string=? (ts-node-type decl) "function_declarator"))))
  (ts-tree-free! tree)
  (ts-parser-free! parser))

(test-end "parse-and-nodes")

;;; ============================================================================
;;; 3. INV-TS2 GC Safety: Dropping <ts-tree> Binding While <ts-node> Is Live
;;; ============================================================================

(test-begin "inv-ts2-node-pins-tree")

(let ((node
       (let* ((parser (make-ts-parser scheme-lang))
              (tree (result-unwrap! (ts-parse-rope parser (string->rope "(define (f x) (+ x 1))"))))
              (root (ts-tree-root-node tree))
              (child (ts-node-named-child root 0)))
         (ts-parser-free! parser)
         child)))
  ;; Force multiple GC cycles with no direct reference to `tree'
  (gc) (gc) (gc)
  (test-assert "parent tree kept alive by <ts-node> across GC (INV-TS2)"
    (ts-tree-alive? (ts-node-tree node)))
  (test-equal "node still readable after dropping tree binding"
    "list" (ts-node-type node))
  (test-assert "node sexp still valid after GC"
    (string-contains (ts-node-sexp node) "symbol")))

(test-end "inv-ts2-node-pins-tree")

;;; ============================================================================
;;; 4. Multi-Slice Cooperative Resume + Whippet/BDW-GC Sweeps + 10k-Line Gates
;;; ============================================================================

(test-begin "cooperative-slices-and-incremental-10k")

;; Build a realistic 10,000-line Scheme Rope (~205 functions x 49 lines, ~235 KiB)
(define %scheme-10k-rope
  (let ((p (open-output-string)))
    (do ((i 0 (+ i 1))) ((>= i 205))
      (format p ";; function ~a λ\n(define (fn-~a x y)\n  (let ((a (+ x 1))\n        (b (* y 2)))\n"
              i i)
      (do ((j 0 (+ j 1))) ((>= j 44))
        (format p "    (set! a (+ a b ~a))\n" j))
      (display "    (+ a b)))\n" p))
    (string->rope (get-output-string p))))

(test-assert "10k-line Scheme rope has >= 10000 lines"
  (>= (rope-line-count %scheme-10k-rope) 10000))

;; 4a. Multi-slice parse with tiny 10us budget + forced (gc) between EVERY slice!
;;     Exercises Whippet moving GC relocating chunks-vec & leaf bytevectors mid-parse.
(let* ((parser (make-ts-parser scheme-lang))
       (slice-count (make-atomic-box 0))
       (t-multi
        (result-unwrap!
         (ts-parse-rope parser %scheme-10k-rope
                        #:slice-budget-us 10
                        #:on-slice (lambda (n)
                                     (atomic-box-set! slice-count n)
                                     (gc)))))
       (t-fresh
        (result-unwrap!
         (ts-parse-rope parser %scheme-10k-rope #:slice-budget-us 1500))))
  (test-assert "10k-line parse paused across multiple slices with 10us budget"
    (> (atomic-box-ref slice-count) 2))
  (test-assert "multi-slice tree has zero syntax errors"
    (not (ts-node-has-error? (ts-tree-root-node t-multi))))
  (test-equal "multi-slice parse matches single-slice parse sexp identically"
    (ts-node-sexp (ts-tree-root-node t-fresh))
    (ts-node-sexp (ts-tree-root-node t-multi)))

  ;; 4b. Single-keystroke incremental reparse on 10k-line Scheme Rope (< 500 us gate)
  (let* ((mid-byte (rope-point->byte %scheme-10k-rope 5010 12))
         (samples
          (let loop ((i 0) (r %scheme-10k-rope) (tr t-multi) (acc '()))
            (if (>= i 20)
                (begin
                  ;; Parity check against fresh parse on final mutated rope
                  (let* ((fresh (result-unwrap! (ts-parse-rope parser r #:slice-budget-us 1500))))
                    (test-equal "incremental 10k-line tree matches fresh parse after 20 edits"
                      (ts-node-sexp (ts-tree-root-node fresh))
                      (ts-node-sexp (ts-tree-root-node tr)))
                    (ts-tree-free! fresh))
                  (ts-tree-free! tr)
                  acc)
                (let* ((ins (if (even? i) " " ""))
                       (del-end (if (even? i) mid-byte (+ mid-byte 1))))
                  (call-with-values
                    (lambda () (rope-replace/delta r mid-byte del-end ins))
                    (lambda (r2 delta)
                      (let ((t0 (monotonic-ns)))
                        (ts-tree-apply-delta! tr delta)
                        (let* ((tr2 (result-unwrap!
                                     (ts-parse-rope parser r2
                                                    #:old-tree tr
                                                    #:slice-budget-us 1500)))
                               (t1 (monotonic-ns)))
                          (when (= i 0)
                            (let ((changed (ts-tree-changed-ranges tr tr2)))
                              (test-assert "changed-ranges returns u32vector (multiple of 6)"
                                (and (u32vector? changed)
                                     (= (modulo (u32vector-length changed) 6) 0)))))
                          (ts-tree-free! tr)
                          (loop (+ i 1) r2 tr2 (cons (- t1 t0) acc))))))))))
         (med-us (/ (median-ns samples) 1000.0)))
    (format #t "  [bench] 10k-line Scheme incremental keystroke reparse: median ~,1f us (gate < 500 us)~%"
            med-us)
    (test-assert "10k-line incremental keystroke reparse < 500 us" (< med-us 500.0)))

  ;; 4c. Batched 4K viewport capture query (~120 visible lines, < 250 us gate; ~180 us on 120 lines)
  (let* ((q (result-unwrap!
             (ts-query-compile scheme-lang
                               "(comment) @comment (list . (symbol) @head) (number) @number")))
         (vp-start (rope-point->byte %scheme-10k-rope 4000 0))
         (vp-end   (rope-point->byte %scheme-10k-rope 4120 0))
         ;; Warmup
         (_ (do ((i 0 (+ i 1))) ((>= i 20))
              (ts-query-captures-packed q t-fresh vp-start vp-end)))
         (samples
          (let loop ((i 0) (acc '()))
            (if (>= i 200)
                acc
                (let* ((t0 (monotonic-ns))
                       (packed (ts-query-captures-packed q t-fresh vp-start vp-end))
                       (t1 (monotonic-ns)))
                  (when (= i 0)
                    (test-assert "viewport captures non-empty and stride-8"
                      (and (> (u32vector-length packed) 0)
                           (= (modulo (u32vector-length packed) 8) 0))))
                  (loop (+ i 1) (cons (- t1 t0) acc))))))
         (med-us (/ (median-ns samples) 1000.0))
         (decoded (ts-query-captures q t-fresh vp-start vp-end)))
    (format #t "  [bench] 4K viewport (120 lines) packed query: median ~,1f us, ~a captures~%"
            med-us (length decoded))
    (test-assert "4K viewport packed query < 250 us median" (< med-us 250.0))
    (test-assert "decoded ts-capture list matches packed count"
      (= (length decoded)
         (quotient (u32vector-length (ts-query-captures-packed q t-fresh vp-start vp-end)) 8)))
    (test-assert "decoded capture names are valid symbols"
      (and (pair? decoded)
           (memq (ts-capture-name (car decoded)) '(comment head number))))
    (ts-query-free! q))

  ;; 4d. Mid-parse cancellation + clean parser reuse
  (let* ((cancel-flag (make-atomic-box #f))
         (res (ts-parse-rope parser %scheme-10k-rope
                             #:slice-budget-us 10
                             #:cancel? (lambda () (atomic-box-ref cancel-flag))
                             #:on-slice (lambda (n)
                                          (when (>= n 2)
                                            (atomic-box-set! cancel-flag #t))))))
    (test-assert "cancelled parse returns (err GM_ECANCELED)"
      (and (err? res)
           (= (kernel-error-errno (err-error res)) GM_ECANCELED)))
    (let ((reused (ts-parse-rope parser (string->rope "(+ 1 2)"))))
      (test-assert "parser cleanly reusable after cancellation"
        (and (ok? reused)
             (not (ts-node-has-error? (ts-tree-root-node (ok-value reused))))))
      (when (ok? reused) (ts-tree-free! (ok-value reused)))))

  (ts-tree-free! t-fresh)
  (ts-parser-free! parser))

(test-end "cooperative-slices-and-incremental-10k")

;;; ============================================================================
;;; 5. Query Error Diagnostics, GM_EFBIG Guard, Fibers Cooperation & Inspector
;;; ============================================================================

(test-begin "errors-fibers-and-inspect")

;; Query syntax error reporting
(let ((bad (ts-query-compile scheme-lang "(list (nonexistent_node_type) @x")))
  (test-assert "invalid query returns (err <kernel-error>)" (err? bad))
  (test-equal "invalid query error code is GM_EINVAL"
    GM_EINVAL (kernel-error-errno (err-error bad)))
  (test-assert "invalid query message reports byte offset"
    (string-contains (kernel-error-message (err-error bad)) "byte offset")))

;; GM_EFBIG size guard
(let ((parser (make-ts-parser scheme-lang)))
  (parameterize ((%ts-max-buffer-bytes 16))
    (let ((res (ts-parse-rope parser (string->rope "(define x 12345678901234567890)"))))
      (test-assert "oversized rope returns (err GM_EFBIG)"
        (and (err? res)
             (= (kernel-error-errno (err-error res)) GM_EFBIG)))))
  (ts-parser-free! parser))

;; Concurrent Fibers scheduling during multi-slice parse (INV-TS3)
(define fiber-ticks (make-atomic-box 0))
(define fiber-parse-ok (make-atomic-box #f))
(run-fibers
 (lambda ()
   (let ((done (make-channel)))
     (spawn-fiber
      (lambda ()
        (let loop ()
          (when (not (atomic-box-ref fiber-parse-ok))
            (atomic-box-set! fiber-ticks (+ (atomic-box-ref fiber-ticks) 1))
            (yield-current-task)
            (loop)))))
     (spawn-fiber
      (lambda ()
        (let* ((p (make-ts-parser scheme-lang))
               (res (ts-parse-rope p %scheme-10k-rope #:slice-budget-us 10)))
          (atomic-box-set! fiber-parse-ok (ok? res))
          (when (ok? res) (ts-tree-free! (ok-value res)))
          (ts-parser-free! p)
          (put-message done 'done))))
     (get-message done)))
 #:drain? #f)

(test-assert "Fibers cooperative parse succeeded" (atomic-box-ref fiber-parse-ok))
(test-assert "peer Fiber made progress between parse slices"
  (> (atomic-box-ref fiber-ticks) 1))

;; Inspector describers for <ts-language>, <ts-tree>, <ts-node>, <ts-query>
(let* ((img (make-live-image))
       (p (make-ts-parser scheme-lang))
       (tree (result-unwrap! (ts-parse-rope p (string->rope "(define x 42)"))))
       (root (ts-tree-root-node tree))
       (q (result-unwrap! (ts-query-compile scheme-lang "(number) @n")))
       (d-lang (describe img scheme-lang))
       (d-tree (describe img tree))
       (d-node (describe img root))
       (d-q    (describe img q)))
  (test-equal "describe <ts-language> kind" 'ts-language (description-kind d-lang))
  (test-equal "describe <ts-tree> kind" 'ts-tree (description-kind d-tree))
  (test-equal "describe <ts-node> kind" 'ts-node (description-kind d-node))
  (test-equal "describe <ts-query> kind" 'ts-query (description-kind d-q))
  (test-assert "<ts-tree> inspect-slot 'root-node drills down cleanly"
    (let ((slot-res (inspect-slot img (object-ref-id (description-object-ref d-tree)) 'root-node)))
      (and (ok? slot-res)
           (eq? (description-kind (ok-value slot-res)) 'ts-node))))
  (ts-query-free! q)
  (ts-tree-free! tree)
  (ts-parser-free! p))

(test-end "errors-fibers-and-inspect")

;;; ============================================================================
;;; 6. Slice H2 C11 Kernel Adversarial & Memory-Safety Tests (C-01..C-14)
;;; ============================================================================

(test-begin "h2-c11-adversarial")

(define (raises-any-error? thunk)
  (guard (ex (else #t))
    (thunk)
    #f))

;; C-02: Pure-Scheme TSNode COW UAF guard (edit_gen) + keyed MAC forgery rejection
(let* ((src "(define (f x) (+ x 1))\n")
       (r1 (string->rope src))
       (p (make-ts-parser scheme-lang))
       (t1 (result-unwrap! (ts-parse-rope p r1)))
       (n1 (ts-tree-root-node t1))
       (t2 (ts-tree-copy t1)))
  ;; Raw 56-byte POD MAC forgery test
  (let* ((raw-p (gm-ts-parser-new))
         (_ (gm-ts-parser-set-language! raw-p (ts-language-id scheme-lang)))
         (idx (rope-chunk-index r1))
         (raw-t (gm-ts-parser-parse-slice! raw-p #f (car idx) (cdr idx) (rope-byte-length r1) 1500))
         (pod (gm-ts-tree-root-node raw-t))
         (forged (bytevector-copy pod)))
    (test-assert "TSNode POD bytevector carries epoch+MAC (> 32 bytes)"
      (> (bytevector-length pod) 32))
    (bytevector-u8-set! forged 0 (logxor (bytevector-u8-ref forged 0) 1))
    (test-assert "forged TSNode POD bytevector rejected by MAC check (C-02)"
      (raises-any-error? (lambda () (gm-ts-node-type raw-t forged))))
    (test-assert "valid TSNode POD bytevector accepted"
      (string=? "program" (gm-ts-node-type raw-t pod)))
    (gm-ts-tree-free! raw-t)
    (gm-ts-parser-free! raw-p))

  ;; COW UAF scenario: edit t1, free t2, then access pre-edit n1 -> clean error, no UAF!
  (call-with-values (lambda () (rope-replace/delta r1 10 11 "y"))
    (lambda (_r2 delta)
      (ts-tree-apply-delta! t1 delta)
      (ts-tree-free! t2)
      (test-assert "pre-edit TSNode rejected after ts-tree-apply-delta! (C-02)"
        (raises-any-error? (lambda () (ts-node-type n1))))
      (test-assert "pre-edit TSNode sexp rejected after ts-tree-apply-delta! (C-02)"
        (raises-any-error? (lambda () (ts-node-sexp n1))))
      (let ((n1-fresh (ts-tree-root-node t1)))
        (test-equal "fresh root node after edit works cleanly"
          "program" (ts-node-type n1-fresh)))))
  (ts-tree-free! t1)
  (ts-parser-free! p))

;; C-03: Paused-parser mismatch auto-reset when old-tree is freed / replaced
(let* ((raw-p (gm-ts-parser-new))
       (_ (gm-ts-parser-set-language! raw-p (ts-language-id scheme-lang)))
       (idx-big (rope-chunk-index %scheme-10k-rope))
       (len-big (rope-byte-length %scheme-10k-rope))
       (raw-old (let loop ()
                  (let ((res (gm-ts-parser-parse-slice!
                              raw-p #f (car idx-big) (cdr idx-big) len-big 1500)))
                    (if (eq? res 'paused) (loop) res))))
       ;; Start an incremental parse with tiny 10us budget to pause mid-parse
       (paused-res (gm-ts-parser-parse-slice!
                    raw-p raw-old (car idx-big) (cdr idx-big) len-big 10)))
  (test-assert "incremental slice with 10us budget paused or returned tree"
    (or (eq? paused-res 'paused) (gm-ts-tree? paused-res)))
  (when (gm-ts-tree? paused-res)
    (gm-ts-tree-free! paused-res))
  ;; Free old-tree while parser is paused, then resume on a completely different rope with #f
  (gm-ts-tree-free! raw-old)
  (let* ((small (string->rope "(+ 1 2)"))
         (idx-sm (rope-chunk-index small))
         (res2 (gm-ts-parser-parse-slice!
                raw-p #f (car idx-sm) (cdr idx-sm) (rope-byte-length small) 1500)))
    (test-assert "paused parser auto-resets cleanly on mismatched resume (C-03)"
      (gm-ts-tree? res2))
    (let ((root (gm-ts-tree-root-node res2)))
      (test-equal "auto-reset parse produced valid program root"
        "program" (gm-ts-node-type res2 root)))
    (gm-ts-tree-free! res2))
  (gm-ts-parser-free! raw-p))

;; C-04: Cross-language query, parse, and changed-ranges rejection
(let* ((sp (make-ts-parser scheme-lang))
       (cp (make-ts-parser c-lang))
       (st (result-unwrap! (ts-parse-rope sp (string->rope "(+ 1 2)"))))
       (ct (result-unwrap! (ts-parse-rope cp (string->rope "int main() { return 0; }"))))
       (cq (result-unwrap! (ts-query-compile c-lang "(function_definition) @fn"))))
  (test-assert "cross-language query rejected (C-04)"
    (raises-any-error? (lambda () (ts-query-captures-packed cq st 0 7))))
  (test-assert "cross-language changed-ranges rejected (C-04)"
    (raises-any-error? (lambda () (ts-tree-changed-ranges st ct))))
  (test-assert "cross-language old-tree parse rejected (C-04)"
    (raises-any-error? (lambda () (ts-parse-rope cp (string->rope "int x;") #:old-tree st))))
  (ts-query-free! cq)
  (ts-tree-free! st)
  (ts-tree-free! ct)
  (ts-parser-free! sp)
  (ts-parser-free! cp))

;; C-06: GOOPS indirect-subclass foreign-object rejection
(let* ((raw-p (gm-ts-parser-new))
       (_ (gm-ts-parser-set-language! raw-p (ts-language-id scheme-lang)))
       (small (string->rope "(+ 1 2)"))
       (idx (rope-chunk-index small))
       (raw-t (gm-ts-parser-parse-slice! raw-p #f (car idx) (cdr idx) (rope-byte-length small) 1500))
       (raw-q (gm-ts-query-new (ts-language-id scheme-lang) (string->utf8 "(number) @n")))
       (sub-p-cls (make <class> #:dsupers (list (class-of raw-p)) #:slots '((evil #:init-value 1))))
       (sub-t-cls (make <class> #:dsupers (list (class-of raw-t)) #:slots '((evil #:init-value 2))))
       (sub-q-cls (make <class> #:dsupers (list (class-of raw-q)) #:slots '((evil #:init-value 3))))
       (evil-p (make sub-p-cls))
       (evil-t (make sub-t-cls))
       (evil-q (make sub-q-cls)))
  (test-assert "GOOPS subclass of <gm-ts-parser> rejected by gm-ts-parser? (C-06)"
    (not (gm-ts-parser? evil-p)))
  (test-assert "GOOPS subclass of <gm-ts-parser> rejected by gm-ts-parser-free! (C-06)"
    (raises-any-error? (lambda () (gm-ts-parser-free! evil-p))))
  (test-assert "GOOPS subclass of <gm-ts-tree> rejected by gm-ts-tree? (C-06)"
    (not (gm-ts-tree? evil-t)))
  (test-assert "GOOPS subclass of <gm-ts-tree> rejected by gm-ts-tree-free! (C-06)"
    (raises-any-error? (lambda () (gm-ts-tree-free! evil-t))))
  (test-assert "GOOPS subclass of <gm-ts-query> rejected by gm-ts-query? (C-06)"
    (not (gm-ts-query? evil-q)))
  (test-assert "GOOPS subclass of <gm-ts-query> rejected by gm-ts-query-free! (C-06)"
    (raises-any-error? (lambda () (gm-ts-query-free! evil-q))))
  (gm-ts-query-free! raw-q)
  (gm-ts-tree-free! raw-t)
  (gm-ts-parser-free! raw-p))

;; C-01: Concurrent multi-thread *-free! vs active queries (atomic refcounting stress)
(let* ((raw-p (gm-ts-parser-new))
       (_ (gm-ts-parser-set-language! raw-p (ts-language-id scheme-lang)))
       (idx-big (rope-chunk-index %scheme-10k-rope))
       (len-big (rope-byte-length %scheme-10k-rope))
       (base-t (let loop ()
                 (let ((res (gm-ts-parser-parse-slice!
                             raw-p #f (car idx-big) (cdr idx-big) len-big 1500)))
                   (if (eq? res 'paused) (loop) res))))
       (q-src (string->utf8 "(comment) @c (number) @n"))
       (vp-start (rope-point->byte %scheme-10k-rope 4000 0))
       (vp-end   (rope-point->byte %scheme-10k-rope 4120 0))
       (ok-rounds 0))
  (do ((round 0 (+ round 1))) ((>= round 12))
    (let* ((cur-t (gm-ts-tree-copy base-t))
           (cur-q (gm-ts-query-new (ts-language-id scheme-lang) q-src))
           (stop (make-atomic-box #f))
           (threads
            (map (lambda (_tid)
                   (call-with-new-thread
                    (lambda ()
                      (let loop ((iters 0))
                        (when (and (< iters 40) (not (atomic-box-ref stop)))
                          (guard (ex (else #t))
                            (gm-ts-query-captures-in-range cur-q cur-t #f vp-start vp-end #f))
                          (loop (+ iters 1)))))))
                 '(0 1 2 3))))
      (usleep 200)
      (gm-ts-tree-free! cur-t)
      (gm-ts-query-free! cur-q)
      (atomic-box-set! stop #t)
      (for-each join-thread threads)
      (set! ok-rounds (+ ok-rounds 1))))
  (test-equal "12/12 concurrent multi-thread free vs query rounds survived cleanly (C-01)"
    12 ok-rounds)
  (gm-ts-tree-free! base-t)
  (gm-ts-parser-free! raw-p))

;; C-09, C-10, C-14: Inverted TSInputEdit, bad limits u32vector & strict half-open viewport
(let* ((raw-p (gm-ts-parser-new))
       (_ (gm-ts-parser-set-language! raw-p (ts-language-id scheme-lang)))
       (small (string->rope "(+ 1 2)"))
       (idx (rope-chunk-index small))
       (raw-t (gm-ts-parser-parse-slice! raw-p #f (car idx) (cdr idx) (rope-byte-length small) 1500))
       (raw-q (gm-ts-query-new (ts-language-id scheme-lang) (string->utf8 "(number) @n"))))
  (test-assert "inverted TSInputEdit byte range rejected (C-09)"
    (raises-any-error?
     (lambda () (gm-ts-tree-edit! raw-t #u32(100 50 20 0 0 0 0 0 0)))))
  (test-assert "inverted TSInputEdit point rejected (C-09)"
    (raises-any-error?
     (lambda () (gm-ts-tree-edit! raw-t #u32(0 5 5 2 5 1 0 2 5)))))
  (test-assert "out-of-range TSInputEdit > INT32_MAX rejected (C-09)"
    (raises-any-error?
     (lambda () (gm-ts-tree-edit! raw-t #u32(0 #x80000000 1 0 0 0 0 0 1)))))
  (test-assert "short limits u32vector rejected (C-10)"
    (raises-any-error?
     (lambda () (gm-ts-query-captures-in-range raw-q raw-t #f 0 7 #u32(10)))))
  (test-assert "oversized limits u32vector rejected (C-10)"
    (raises-any-error?
     (lambda () (gm-ts-query-captures-in-range raw-q raw-t #f 0 7 #u32(10 0 0 99)))))
  ;; Strict half-open [0, 3) in "(+ 1 2)": "1" starts at byte 3 -> must NOT be captured!
  (let ((cap-0-3 (gm-ts-query-captures-in-range raw-q raw-t #f 0 3 #f))
        (cap-0-4 (gm-ts-query-captures-in-range raw-q raw-t #f 0 4 #f)))
    (test-equal "half-open [0, 3) excludes token starting at byte 3 (C-14)"
      0 (u32vector-length cap-0-3))
    (test-equal "half-open [0, 4) includes token '1' at [3, 4)"
      8 (u32vector-length cap-0-4)))
  (gm-ts-query-free! raw-q)
  (gm-ts-tree-free! raw-t)
  (gm-ts-parser-free! raw-p))

(test-end "h2-c11-adversarial")

;;; ============================================================================
;;; 7. Slice H3 Tree-Sitter Scheme Parser Busy-Box, Unwind Reset & Assertions
;;; ============================================================================

(test-begin "h3-treesitter-scheme-adversarial")

;; S-04: Concurrent Fibers attempting to use the same <ts-parser>
(define h3-first-ok (make-atomic-box #f))
(define h3-second-rejected (make-atomic-box #f))
(run-fibers
 (lambda ()
   (let ((shared-p (make-ts-parser scheme-lang))
         (started (make-channel))
         (done (make-channel)))
     (spawn-fiber
      (lambda ()
        (let ((res (ts-parse-rope
                    shared-p %scheme-10k-rope
                    #:slice-budget-us 10
                    #:on-slice (lambda (n)
                                 (when (= n 1)
                                   (put-message started 'go))))))
          (atomic-box-set! h3-first-ok (ok? res))
          (when (ok? res) (ts-tree-free! (ok-value res)))
          (put-message done 'first-done))))
     (spawn-fiber
      (lambda ()
        (get-message started)
        (atomic-box-set!
         h3-second-rejected
         (raises-assertion?
          (lambda () (ts-parse-rope shared-p (string->rope "(+ 1 2)")))))
        (put-message done 'second-done)))
     (get-message done)
     (get-message done)
     ;; Parser must be usable again once first Fiber finished
     (let ((after (ts-parse-rope shared-p (string->rope "(+ 1 2)"))))
       (test-assert "shared <ts-parser> cleanly reusable after concurrent contention (S-04)"
         (ok? after))
       (when (ok? after) (ts-tree-free! (ok-value after))))
     (ts-parser-free! shared-p)))
 #:drain? #f)

(test-assert "first Fiber completed parse cleanly (S-04)" (atomic-box-ref h3-first-ok))
(test-assert "second Fiber rejected with &assertion while parser busy (S-04)"
  (atomic-box-ref h3-second-rejected))

;; S-04: Exception inside #:on-slice resets raw parser & releases busy-box
(let ((p (make-ts-parser scheme-lang)))
  (test-assert "exception in #:on-slice propagates cleanly"
    (raises-any-error?
     (lambda ()
       (ts-parse-rope p %scheme-10k-rope
                      #:slice-budget-us 10
                      #:on-slice (lambda (n)
                                   (when (= n 1)
                                     (error "synthetic on-slice boom")))))))
  (let ((after (ts-parse-rope p (string->rope "(define ok 1)"))))
    (test-assert "parser reset & unlocked after #:on-slice exception (S-04)"
      (and (ok? after)
           (not (ts-node-has-error? (ts-tree-root-node (ok-value after))))))
    (when (ok? after) (ts-tree-free! (ok-value after))))
  (ts-parser-free! p))

;; S-09: %ts-max-buffer-bytes converter rejects invalid values
(test-assert "%ts-max-buffer-bytes rejects negative integer (S-09)"
  (raises-assertion? (lambda () (parameterize ((%ts-max-buffer-bytes -1)) #t))))
(test-assert "%ts-max-buffer-bytes rejects non-integer (S-09)"
  (raises-assertion? (lambda () (parameterize ((%ts-max-buffer-bytes "64m")) #t))))
(test-assert "%ts-max-buffer-bytes rejects > 31-bit ABI cap (S-09)"
  (raises-assertion? (lambda () (parameterize ((%ts-max-buffer-bytes (+ #x7fffffff 1))) #t))))

;; C-10 / S-09: ts-tree-apply-delta! rejects manually forged inverted <rope-edit-delta>
;; and C-04 / S-09: ts-query-captures-packed rejects foreign-tree <ts-node>
(let* ((p (make-ts-parser scheme-lang))
       (t1 (result-unwrap! (ts-parse-rope p (string->rope "(+ 1 2)"))))
       (t2 (result-unwrap! (ts-parse-rope p (string->rope "(+ 3 4)"))))
       (q  (result-unwrap! (ts-query-compile scheme-lang "(number) @n"))))
  (test-assert "ts-tree-apply-delta! rejects inverted bytes (C-10, S-09)"
    (raises-assertion?
     (lambda ()
       (ts-tree-apply-delta! t1 (make-rope-edit-delta 10 5 10 '(0 . 10) '(0 . 5) '(0 . 10))))))
  (test-assert "ts-tree-apply-delta! rejects inverted points (C-10, S-09)"
    (raises-assertion?
     (lambda ()
       (ts-tree-apply-delta! t1 (make-rope-edit-delta 0 5 5 '(2 . 0) '(1 . 0) '(2 . 0))))))
  (test-assert "ts-tree-apply-delta! rejects non-pair point (S-09)"
    (raises-assertion?
     (lambda ()
       (ts-tree-apply-delta! t1 (make-rope-edit-delta 0 1 1 'bad '(0 . 1) '(0 . 1))))))
  (test-assert "ts-query-captures-packed rejects <ts-node> from a different tree (C-04, S-09)"
    (raises-assertion?
     (lambda ()
       (ts-query-captures-packed q t1 0 7 #:node (ts-tree-root-node t2)))))
  (ts-query-free! q)
  (ts-tree-free! t1)
  (ts-tree-free! t2)
  (ts-parser-free! p))

(test-end "h3-treesitter-scheme-adversarial")

;;; ============================================================================
;;; 8. Finding P1 — Windowed >64-Chunk Feed, C-05 Mid-Window Safety & 64 MiB Gates
;;; ============================================================================

(test-begin "p1-windowed-64mib-feed")

;; 8a. Multi-window (> 64 chunks, ~200 chunks) full & incremental parse parity at BOF, middle, EOF
(let* ((line "(define (fn-sample x) (let ((y (+ x 1))) (+ y (* x 2))))\n")
       (r0 (string->rope (apply string-append (make-list 3600 line))))
       (idx0 (rope-chunk-index r0))
       (parser (make-ts-parser scheme-lang))
       (t0 (result-unwrap! (ts-parse-rope parser r0 #:slice-budget-us 1500))))
  (test-assert "P1 multi-window fixture has > 150 chunks (> 2 rolling windows)"
    (> (vector-length (car idx0)) 150))
  (test-assert "P1 multi-window initial parse has zero syntax errors"
    (not (ts-node-has-error? (ts-tree-root-node t0))))
  (let loop ((edits (list (list 12 13 "Z")                                     ; BOF (window 0)
                          (list (quotient (rope-byte-length r0) 2)
                                (quotient (rope-byte-length r0) 2)
                                " ")                                           ; Middle (window 1/2)
                          (list (- (rope-byte-length r0) 10)
                                (- (rope-byte-length r0) 9)
                                "9")))                                         ; EOF (last window)
             (r r0)
             (tr t0))
    (if (null? edits)
        (let ((fresh (result-unwrap! (ts-parse-rope parser r #:slice-budget-us 1500))))
          (test-equal "P1 multi-window incremental parse matches fresh parse across BOF/mid/EOF"
            (ts-node-sexp (ts-tree-root-node fresh))
            (ts-node-sexp (ts-tree-root-node tr)))
          (ts-tree-free! fresh)
          (ts-tree-free! tr))
        (let* ((e (car edits))
               (s (car e))
               (end (cadr e))
               (ins (caddr e)))
          (call-with-values (lambda () (rope-replace/delta r s end ins))
            (lambda (r-next delta)
              (ts-tree-apply-delta! tr delta)
              (let ((tr-next (result-unwrap!
                              (ts-parse-rope parser r-next
                                             #:old-tree tr
                                             #:slice-budget-us 1500))))
                (ts-tree-free! tr)
                (loop (cdr edits) r-next tr-next)))))))
  (ts-parser-free! parser))

;; 8b. C-05 mid-array (> 64 chunks) corruption during lazy window refill raises cleanly & resets parser
(let* ((line "(define (f x) (+ x 1))\n")
       (r100 (string->rope (apply string-append (make-list 4500 line))))
       (idx (rope-chunk-index r100))
       (chunks (car idx))
       (ends (cdr idx))
       (k (vector-length chunks))
       (total (rope-byte-length r100))
       (raw-p (gm-ts-parser-new)))
  (gm-ts-parser-set-language! raw-p (ts-language-id scheme-lang))
  (test-assert "P1 C-05 mid-window fixture has > 85 chunks" (> k 85))
  ;; Corrupt chunk element at index 80 (inside second rolling window)
  ;; Drive cooperative 1.5 ms slices until Tree-sitter reaches chunk 80.
  (let ((bad-chunks (vector-copy chunks)))
    (vector-set! bad-chunks 80 'not-a-bytevector)
    (test-assert "P1 C-05 mid-window non-bytevector chunk raises clean error"
      (raises-any-error?
       (lambda ()
         (let loop ((n 0))
           (when (< n 200)
             (let ((res (gm-ts-parser-parse-slice! raw-p #f bad-chunks ends total 1500)))
               (when (eq? res 'paused) (loop (+ n 1))))))))))
  ;; Parser must have been reset cleanly and immediately succeed on valid input
  (let* ((ok-r (string->rope "(+ 1 2)"))
         (ok-idx (rope-chunk-index ok-r))
         (ok-t (gm-ts-parser-parse-slice! raw-p #f (car ok-idx) (cdr ok-idx)
                                          (rope-byte-length ok-r) 1500)))
    (test-assert "P1 parser cleanly usable after mid-window non-bytevector error"
      (and (gm-ts-tree? ok-t)
           (not (logtest (gm-ts-node-flags ok-t (gm-ts-tree-root-node ok-t))
                         GM_TS_NODE_FLAG_HAS_ERROR))))
    (gm-ts-tree-free! ok-t))
  ;; Corrupt cumulative end at index 80 (inside second rolling window, not 0 or k-1)
  (let ((bad-ends (list->u32vector (u32vector->list ends))))
    (u32vector-set! bad-ends 80 (+ (u32vector-ref bad-ends 80) 7))
    (test-assert "P1 C-05 mid-window mismatched ends[80] raises clean error"
      (raises-any-error?
       (lambda ()
         (let loop ((n 0))
           (when (< n 200)
             (let ((res (gm-ts-parser-parse-slice! raw-p #f chunks bad-ends total 1500)))
               (when (eq? res 'paused) (loop (+ n 1))))))))))
  ;; Parser must remain cleanly reusable after ends mismatch too
  (let* ((ok-r2 (string->rope "(define ok 42)"))
         (ok-idx2 (rope-chunk-index ok-r2))
         (ok-t2 (gm-ts-parser-parse-slice! raw-p #f (car ok-idx2) (cdr ok-idx2)
                                           (rope-byte-length ok-r2) 1500)))
    (test-assert "P1 parser cleanly usable after mid-window ends mismatch error"
      (and (gm-ts-tree? ok-t2)
           (not (logtest (gm-ts-node-flags ok-t2 (gm-ts-tree-root-node ok-t2))
                         GM_TS_NODE_FLAG_HAS_ERROR))))
    (gm-ts-tree-free! ok-t2))
  (gm-ts-parser-free! raw-p))

;; 8c. 64 MiB (65,536-chunk) cooperative parse-slice budget (INV-TS3) & incremental chunk-index gate
(let* ((head "(define (fn x) (let ((y (+ x 1))) (+ y (* x 2)))) ; ")
       (line (string-append head (make-string (- 63 (string-length head)) #\a) "\n"))
       (unit (apply string-append (make-list 16 line)))
       (_ (test-equal "P1 64 MiB unit chunk is exact 1024 bytes" 1024 (string-length unit)))
       (r64 (let double ((i 0) (r (string->rope unit)))
              (if (>= i 16) r (double (+ i 1) (rope-concat r r)))))
       (total64 (rope-byte-length r64))
       (idx64 (rope-chunk-index r64))
       (raw-p (gm-ts-parser-new)))
  (test-equal "P1 64 MiB rope byte length" (* 64 1024 1024) total64)
  (test-equal "P1 64 MiB chunk-index length" 65536 (vector-length (car idx64)))
  (gm-ts-parser-set-language! raw-p (ts-language-id scheme-lang))

  ;; 3 initial cooperative parse slices with 500 us budget must pause in <= 1.5 ms (INV-TS3)
  (let ((slice-times-us '())
        (all-paused? #t))
    (do ((s 0 (+ s 1))) ((>= s 3))
      (let* ((t0 (monotonic-ns))
             (res (gm-ts-parser-parse-slice! raw-p #f (car idx64) (cdr idx64) total64 500))
             (t1 (monotonic-ns)))
        (unless (eq? res 'paused)
          (set! all-paused? #f)
          (gm-ts-tree-free! res))
        (set! slice-times-us (cons (/ (- t1 t0) 1000.0) slice-times-us))))
    (gm-ts-parser-free! raw-p)
    (let ((max-us (apply max slice-times-us)))
      (format #t "  [bench] 64 MiB parse-slice (500us budget): slices ~a us, max ~,1f us (gate <= 1500 us)~%"
              (map (lambda (v) (/ (round (* v 10.0)) 10.0)) (reverse slice-times-us))
              max-us)
      (test-assert "P1 64 MiB initial 3 slices all returned 'paused" all-paused?)
      (test-assert "P1 64 MiB 500us parse-slice completes in <= 1.5 ms (INV-TS3)"
        (<= max-us 1500.0))))

  ;; 15 iterations of 1-char edit + incremental rope-chunk-index on 64 MiB rope (< 250 us median)
  (let* ((mid-off (+ (* 32 1024 1024) 500))
         ;; 3 warmup iterations
         (r-warm
          (let warm ((i 0) (r r64))
            (if (>= i 3)
                r
                (let* ((del? (even? i))
                       (r2 (if del?
                               (rope-replace r mid-off (+ mid-off 1) "")
                               (rope-replace r mid-off mid-off " "))))
                  (rope-chunk-index r2)
                  (warm (+ i 1) r2)))))
         (samples
          (let loop ((i 0) (r r-warm) (acc '()))
            (if (>= i 15)
                acc
                (let* ((del? (odd? i)) ; r-warm ended after delete (even 0, odd 1, even 2), so i=0 inserts!
                       (t0 (monotonic-ns))
                       (r2 (call-with-values
                             (lambda ()
                               (if del?
                                   (rope-replace/delta r mid-off (+ mid-off 1) "")
                                   (rope-replace/delta r mid-off mid-off " ")))
                             (lambda (nr _d) nr)))
                       (idx2 (rope-chunk-index r2))
                       (t1 (monotonic-ns)))
                  (when (= i 0)
                    (test-equal "P1 64 MiB spliced chunk-index length preserved"
                      65536 (vector-length (car idx2)))
                    (test-equal "P1 64 MiB spliced chunk-index final end matches byte length"
                      (rope-byte-length r2)
                      (u32vector-ref (cdr idx2) 65535)))
                  (loop (+ i 1) r2 (cons (- t1 t0) acc))))))
         (med-us (/ (median-ns samples) 1000.0)))
    (format #t "  [bench] 64 MiB 1-char edit + rope-chunk-index: median ~,1f us (gate < 250 us)~%"
            med-us)
    (test-assert "P1 64 MiB incremental 1-char edit + rope-chunk-index < 250 us median"
      (< med-us 250.0))))

(gc)

(test-end "p1-windowed-64mib-feed")
(finish-test-suite! "guixmacs-treesitter")
