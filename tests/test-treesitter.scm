;;; guixmacs --- Milestone 1B SRFI-64 tests & performance gates for Tree-sitter engine
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-4)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 atomic)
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
(finish-test-suite! "guixmacs-treesitter")
