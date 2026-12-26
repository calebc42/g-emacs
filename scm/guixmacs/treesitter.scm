;;; guixmacs --- Cooperative incremental Tree-sitter engine over immutable Ropes
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Milestone 1B over c/kernel/treesitter.c and (guixmacs rope):
;;;   - INV-B5 : Zero eager (fibers ...) imports (lazy #:autoload only)
;;;   - INV-TS1: Process-lifetime pinned grammar DSOs (never dlclose'd)
;;;   - INV-TS2: Every <ts-node> strongly retains its parent <ts-tree>
;;;   - INV-TS3: Cooperative <= 1.5 ms CLOCK_MONOTONIC parse slices with Fibers yield

(define-module (guixmacs treesitter)
  #:use-module (srfi srfi-1)
  #:use-module (srfi srfi-4)
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs rope)
  ;; INV-B5: strictly lazy Fibers autoload
  #:autoload (fibers scheduler) (current-scheduler yield-current-task)
  #:export (;; Parameters & constants
            %ts-max-buffer-bytes
            %ts-default-slice-budget-us
            %ts-capture-stride
            ;; Languages
            <ts-language>
            ts-language?
            ts-language-name
            ts-language-soname
            ts-language-symbol
            ts-language-id
            ts-language-abi-version
            ts-load-language
            ;; Parsers
            <ts-parser>
            ts-parser?
            ts-parser-language
            ts-parser-alive?
            make-ts-parser
            ts-parser-set-language!
            ts-parser-reset!
            ts-parser-set-included-ranges!
            ts-parser-free!
            ts-parse-rope
            ;; Trees & incremental deltas
            <ts-tree>
            ts-tree?
            ts-tree-language
            ts-tree-alive?
            ts-tree-copy
            ts-tree-free!
            ts-tree-apply-delta!
            ts-tree-changed-ranges
            ts-tree-root-node
            ;; Nodes (INV-TS2)
            <ts-node>
            ts-node?
            ts-node-tree
            ts-node-type
            ts-node-symbol
            ts-node-named?
            ts-node-has-error?
            ts-node-missing?
            ts-node-extra?
            ts-node-error?
            ts-node-range
            ts-node-start-byte
            ts-node-end-byte
            ts-node-start-point
            ts-node-end-point
            ts-node-child-count
            ts-node-named-child-count
            ts-node-child
            ts-node-named-child
            ts-node-children
            ts-node-named-children
            ts-node-child-by-field-name
            ts-node-parent
            ts-node-next-named-sibling
            ts-node-prev-named-sibling
            ts-node-descendant-for-byte-range
            ts-node-named-descendant-for-byte-range
            ts-node-sexp
            ts-node-text
            ;; Queries & batched viewport captures
            <ts-query>
            ts-query?
            ts-query-language
            ts-query-alive?
            ts-query-capture-names
            ts-query-pattern-count
            ts-query-compile
            ts-query-free!
            ts-query-captures-packed
            <ts-capture>
            ts-capture?
            ts-capture-pattern-index
            ts-capture-index
            ts-capture-name
            ts-capture-start-byte
            ts-capture-end-byte
            ts-capture-start-point
            ts-capture-end-point
            ts-query-captures))

;;; ============================================================================
;;; Parameters & Constants
;;; ============================================================================

(define %ts-hard-max-bytes #x7fffffff)
(define %ts-u32-max #xffffffff)
(define-once %ts-max-buffer-bytes
  (make-parameter
   (* 64 1024 1024)
   (lambda (v)
     (assert-exact-int-range '%ts-max-buffer-bytes "max-buffer-bytes"
                             v 0 %ts-hard-max-bytes)
     v)))
(define %ts-default-slice-budget-us 500)
(define %ts-capture-stride 8)

;;; ============================================================================
;;; Records & Guardian Pumps
;;; ============================================================================

(define-hot-record-type <ts-language>
  (%make-ts-language name soname symbol id abi-version)
  ts-language?
  (name        ts-language-name)
  (soname      ts-language-soname)
  (symbol      ts-language-symbol)
  (id          ts-language-id)
  (abi-version ts-language-abi-version))

(define-hot-record-type <ts-parser>
  (%make-ts-parser raw-box lang-box busy-box)
  ts-parser?
  (raw-box  ts-parser-raw-box)
  (lang-box ts-parser-lang-box)
  (busy-box ts-parser-busy-box))

(define-hot-record-type <ts-tree>
  (%make-ts-tree raw-box language)
  ts-tree?
  (raw-box  ts-tree-raw-box)
  (language ts-tree-language))

;; INV-TS2: <ts-node> retains a strong reference to its owning <ts-tree>.
(define-hot-record-type <ts-node>
  (%make-ts-node tree pod)
  ts-node?
  (tree ts-node-tree)
  (pod  ts-node-pod))

(define-hot-record-type <ts-query>
  (%make-ts-query raw-box language capture-names pattern-count)
  ts-query?
  (raw-box       ts-query-raw-box)
  (language      ts-query-language)
  (capture-names ts-query-capture-names)
  (pattern-count ts-query-pattern-count))

(define-hot-record-type <ts-capture>
  (%make-ts-capture pattern-index index name start-byte end-byte start-point end-point)
  ts-capture?
  (pattern-index ts-capture-pattern-index)
  (index         ts-capture-index)
  (name          ts-capture-name)
  (start-byte    ts-capture-start-byte)
  (end-byte      ts-capture-end-byte)
  (start-point   ts-capture-start-point)
  (end-point     ts-capture-end-point))

(define-once %ts-parser-guardian (make-guardian))
(define-once %ts-tree-guardian   (make-guardian))
(define-once %ts-query-guardian  (make-guardian))

(define (free-raw-box! box freer!)
  (let ((raw (atomic-box-swap! box #f)))
    (when raw
      (false-if-exception (freer! raw)))
    #t))

(define-once %ts-gc-hooks-registered
  (begin
    (register-after-gc-callback!
     (make-guardian-pump
      %ts-parser-guardian
      (lambda (p) (free-raw-box! (ts-parser-raw-box p) gm-ts-parser-free!))))
    (register-after-gc-callback!
     (make-guardian-pump
      %ts-tree-guardian
      (lambda (t) (free-raw-box! (ts-tree-raw-box t) gm-ts-tree-free!))))
    (register-after-gc-callback!
     (make-guardian-pump
      %ts-query-guardian
      (lambda (q) (free-raw-box! (ts-query-raw-box q) gm-ts-query-free!))))
    #t))

;;; ============================================================================
;;; Assertions & Internal Helpers
;;; ============================================================================

(define (assert-ts-language who obj)
  (unless (ts-language? obj)
    (raise-assertion-error who (format #f "expected <ts-language>, got ~s" obj))))

(define (assert-ts-parser who obj)
  (unless (ts-parser? obj)
    (raise-assertion-error who (format #f "expected <ts-parser>, got ~s" obj)))
  (let ((raw (atomic-box-ref (ts-parser-raw-box obj))))
    (unless raw
      (raise-assertion-error who "Tree-sitter parser has been freed"))
    raw))

(define (assert-ts-tree who obj)
  (unless (ts-tree? obj)
    (raise-assertion-error who (format #f "expected <ts-tree>, got ~s" obj)))
  (let ((raw (atomic-box-ref (ts-tree-raw-box obj))))
    (unless raw
      (raise-assertion-error who "Tree-sitter tree has been freed"))
    raw))

(define (assert-ts-node who obj)
  (unless (ts-node? obj)
    (raise-assertion-error who (format #f "expected <ts-node>, got ~s" obj)))
  (let ((raw-tree (assert-ts-tree who (ts-node-tree obj))))
    (values raw-tree (ts-node-pod obj))))

(define (assert-ts-query who obj)
  (unless (ts-query? obj)
    (raise-assertion-error who (format #f "expected <ts-query>, got ~s" obj)))
  (let ((raw (atomic-box-ref (ts-query-raw-box obj))))
    (unless raw
      (raise-assertion-error who "Tree-sitter query has been freed"))
    raw))

(define (call-with-parser-busy who parser thunk)
  (let ((box (ts-parser-busy-box parser)))
    (unless (eq? (atomic-box-compare-and-swap! box #f #t) #f)
      (raise-assertion-error who "Tree-sitter parser is already in use by another Fiber"))
    (let ((cleanup (lambda () (atomic-box-set! box #f))))
      (call-with-eval-cleanup
       cleanup
       (lambda ()
         (with-exception-handler
           (lambda (ex)
             (cleanup)
             (raise-exception ex))
           (lambda ()
             (call-with-values thunk
               (lambda vals
                 (cleanup)
                 (apply values vals))))
           #:unwind? #t))))))

(define (assert-ts-point who label pt)
  (unless (and (pair? pt)
               (exact-nonneg-int? (car pt))
               (<= (car pt) %ts-u32-max)
               (exact-nonneg-int? (cdr pt))
               (<= (cdr pt) %ts-u32-max))
    (raise-assertion-error
     who
     (format #f "~a must be a (row . col) pair of u32 integers, got ~s" label pt))))

(define (ts-point<=? a b)
  (or (< (car a) (car b))
      (and (= (car a) (car b)) (<= (cdr a) (cdr b)))))

(define (wrap-ts-tree raw lang)
  (let ((t (%make-ts-tree (make-atomic-box raw) lang)))
    (%ts-tree-guardian t)
    t))

(define (default-grammar-symbol name-str)
  (string-append
   "tree_sitter_"
   (string-map (lambda (ch) (if (char=? ch #\-) #\_ ch)) name-str)))

(define (ts-query-error-label code)
  (case code
    ((1) "syntax")
    ((2) "node-type")
    ((3) "field")
    ((4) "capture")
    ((5) "structure")
    ((6) "language")
    (else "unknown")))

;;; ============================================================================
;;; Languages (INV-TS1)
;;; ============================================================================

(define* (ts-load-language name #:key (soname #f) (symbol #f))
  "Load and permanently pin (INV-TS1) the Tree-sitter grammar DSO for NAME
(symbol or string). Returns `(ok <ts-language>)' or `(err <kernel-error>)'."
  (let* ((name-str (cond
                    ((symbol? name) (symbol->string name))
                    ((string? name) name)
                    (else
                     (raise-assertion-error
                      'ts-load-language
                      (format #f "name must be a symbol or string, got ~s" name)))))
         (so (or soname (string-append "libtree-sitter-" name-str ".so")))
         (sym (or symbol (default-grammar-symbol name-str))))
    (assert-nul-free-string 'ts-load-language "soname" so)
    (assert-nul-free-string 'ts-load-language "symbol" sym)
    (let ((res (gm-ts-load-language so sym)))
      (if (pair? res)
          (err (make-kernel-error 'ts-load-language (car res) (cdr res)))
          (let ((abi (gm-ts-language-abi-version res)))
            (ok (%make-ts-language (string->symbol name-str) so sym res abi)))))))

;;; ============================================================================
;;; Parsers & Cooperative Slicing (INV-R2, INV-TS3)
;;; ============================================================================

(define (ts-parser-language parser)
  (unless (ts-parser? parser)
    (raise-assertion-error 'ts-parser-language
                           (format #f "expected <ts-parser>, got ~s" parser)))
  (atomic-box-ref (ts-parser-lang-box parser)))

(define (ts-parser-alive? parser)
  (and (ts-parser? parser)
       (and (atomic-box-ref (ts-parser-raw-box parser)) #t)))

(define* (make-ts-parser #:optional (lang #f))
  "Create a new `<ts-parser>', optionally configuring it with LANG."
  (when lang
    (assert-ts-language 'make-ts-parser lang))
  (let* ((raw (gm-ts-parser-new))
         (p (%make-ts-parser (make-atomic-box raw) (make-atomic-box #f) (make-atomic-box #f))))
    (%ts-parser-guardian p)
    (when lang
      (unless (gm-ts-parser-set-language! raw (ts-language-id lang))
        (ts-parser-free! p)
        (raise-assertion-error
         'make-ts-parser
         (format #f "failed to set language ~a on parser" (ts-language-name lang))))
      (atomic-box-set! (ts-parser-lang-box p) lang))
    p))

(define (ts-parser-set-language! parser lang)
  (assert-ts-parser 'ts-parser-set-language! parser)
  (assert-ts-language 'ts-parser-set-language! lang)
  (call-with-parser-busy
   'ts-parser-set-language!
   parser
   (lambda ()
     (let ((raw (assert-ts-parser 'ts-parser-set-language! parser)))
       (if (gm-ts-parser-set-language! raw (ts-language-id lang))
           (begin
             (atomic-box-set! (ts-parser-lang-box parser) lang)
             (ok #t))
           (err (make-kernel-error
                 'ts-parser-set-language!
                 GM_EINVAL
                 (format #f "incompatible language ABI for ~a" (ts-language-name lang)))))))))

(define (ts-parser-reset! parser)
  (assert-ts-parser 'ts-parser-reset! parser)
  (call-with-parser-busy
   'ts-parser-reset!
   parser
   (lambda ()
     (let ((raw (assert-ts-parser 'ts-parser-reset! parser)))
       (gm-ts-parser-reset! raw)
       #t))))

(define (ts-parser-set-included-ranges! parser ranges)
  "Configure parser included ranges. RANGES is `#f' (reset to full buffer) or a
u32vector of `6 * N' elements: `[start-byte end-byte start-row start-col end-row end-col ...]'."
  (assert-ts-parser 'ts-parser-set-included-ranges! parser)
  (unless (or (not ranges) (u32vector? ranges))
    (raise-assertion-error
     'ts-parser-set-included-ranges!
     (format #f "ranges must be #f or u32vector, got ~s" ranges)))
  (call-with-parser-busy
   'ts-parser-set-included-ranges!
   parser
   (lambda ()
     (let ((raw (assert-ts-parser 'ts-parser-set-included-ranges! parser)))
       (if (gm-ts-parser-set-included-ranges! raw ranges)
           (ok #t)
           (err (make-kernel-error 'ts-parser-set-included-ranges!
                                   GM_EINVAL
                                   "included ranges must be non-overlapping and sorted")))))))

(define (ts-parser-free! parser)
  (unless (ts-parser? parser)
    (raise-assertion-error 'ts-parser-free!
                           (format #f "expected <ts-parser>, got ~s" parser)))
  (free-raw-box! (ts-parser-raw-box parser) gm-ts-parser-free!))

(define* (ts-parse-rope parser rope
                        #:key
                        (old-tree #f)
                        (slice-budget-us %ts-default-slice-budget-us)
                        (cancel? #f)
                        (on-slice #f))
  "Cooperatively parse ROPE using PARSER in bounded `<= 1.5 ms' C slices (INV-TS3).
Between paused slices, yields the current Fiber (when inside a Fibers scheduler)
so Whippet moving GC and peer Fibers run without stalling. Returns `(ok <ts-tree>)'
or `(err <kernel-error>)' (e.g. `GM_EFBIG', `GM_ECANCELED', `GM_EINVAL')."
  (assert-ts-parser 'ts-parse-rope parser)
  (unless (rope? rope)
    (raise-assertion-error 'ts-parse-rope
                           (format #f "expected <rope>, got ~s" rope)))
  (unless (exact-pos-int? slice-budget-us)
    (raise-assertion-error 'ts-parse-rope
                           (format #f "slice-budget-us must be positive exact integer, got ~s"
                                   slice-budget-us)))
  (when (and cancel? (not (procedure? cancel?)))
    (raise-assertion-error 'ts-parse-rope "cancel? must be #f or a thunk"))
  (when (and on-slice (not (procedure? on-slice)))
    (raise-assertion-error 'ts-parse-rope "on-slice must be #f or a 1-arg procedure"))
  (call-with-parser-busy
   'ts-parse-rope
   parser
   (lambda ()
     (let* ((raw-parser (assert-ts-parser 'ts-parse-rope parser))
            (lang (atomic-box-ref (ts-parser-lang-box parser)))
            (raw-old (and old-tree (assert-ts-tree 'ts-parse-rope old-tree)))
            (total-bytes (rope-byte-length rope))
            (max-bytes (min (%ts-max-buffer-bytes) %ts-hard-max-bytes)))
       (cond
        ((not lang)
         (err (make-kernel-error 'ts-parse-rope GM_EINVAL "parser has no language set")))
        ((and old-tree
              (not (= (ts-language-id (ts-tree-language old-tree))
                      (ts-language-id lang))))
         (raise-assertion-error 'ts-parse-rope
                                "old-tree language does not match parser language"))
        ((> total-bytes max-bytes)
         (err (make-kernel-error
               'ts-parse-rope
               GM_EFBIG
               (format #f "buffer size ~a exceeds Tree-sitter limit ~a bytes"
                       total-bytes max-bytes))))
        (else
         (let* ((idx (rope-chunk-index rope))
                (chunks-vec (car idx))
                (ends-u32 (cdr idx))
                (finished? #f)
                (reset-on-abort!
                 (lambda ()
                   (unless finished?
                     (let ((rp (atomic-box-ref (ts-parser-raw-box parser))))
                       (when rp
                         (false-if-exception (gm-ts-parser-reset! rp))))))))
           (call-with-eval-cleanup
            reset-on-abort!
            (lambda ()
              (with-exception-handler
                (lambda (ex)
                  (reset-on-abort!)
                  (raise-exception ex))
                (lambda ()
                  (gm-ts-parser-reset! raw-parser)
                  (let loop ((slices 0))
                    (let ((cur-raw (assert-ts-parser 'ts-parse-rope parser)))
                      (if (and cancel? (cancel?))
                          (begin
                            (gm-ts-parser-reset! cur-raw)
                            (set! finished? #t)
                            (err (make-kernel-error 'ts-parse-rope GM_ECANCELED "parse cancelled")))
                          (let ((res (gm-ts-parser-parse-slice!
                                      cur-raw raw-old chunks-vec ends-u32
                                      total-bytes slice-budget-us)))
                            (cond
                             ((eq? res 'paused)
                              (let ((next-slices (+ slices 1)))
                                (when on-slice
                                  (on-slice next-slices))
                                (when (current-scheduler)
                                  (yield-current-task)
                                  (maybe-test-yield!))
                                (loop next-slices)))
                             ((gm-ts-tree? res)
                              (set! finished? #t)
                              (ok (wrap-ts-tree res lang)))
                             (else
                              (set! finished? #t)
                              (err (make-kernel-error 'ts-parse-rope
                                                      GM_EINVAL
                                                      "tree-sitter parse failed")))))))))
                #:unwind? #t))))))))))

;;; ============================================================================
;;; Trees & Zero-Scan Delta Application
;;; ============================================================================

(define (ts-tree-alive? tree)
  (and (ts-tree? tree)
       (and (atomic-box-ref (ts-tree-raw-box tree)) #t)))

(define (ts-tree-copy tree)
  (let ((raw (assert-ts-tree 'ts-tree-copy tree)))
    (wrap-ts-tree (gm-ts-tree-copy raw) (ts-tree-language tree))))

(define (ts-tree-free! tree)
  (unless (ts-tree? tree)
    (raise-assertion-error 'ts-tree-free!
                           (format #f "expected <ts-tree>, got ~s" tree)))
  (free-raw-box! (ts-tree-raw-box tree) gm-ts-tree-free!))

(define (ts-tree-apply-delta! tree delta)
  "Apply zero-scan `<rope-edit-delta>' DELTA directly to TREE via `ts_tree_edit'."
  (let ((raw (assert-ts-tree 'ts-tree-apply-delta! tree)))
    (unless (rope-edit-delta? delta)
      (raise-assertion-error 'ts-tree-apply-delta!
                             (format #f "expected <rope-edit-delta>, got ~s" delta)))
    (let ((sb (rope-edit-delta-start-byte delta))
          (oeb (rope-edit-delta-old-end-byte delta))
          (neb (rope-edit-delta-new-end-byte delta))
          (sp (rope-edit-delta-start-point delta))
          (oep (rope-edit-delta-old-end-point delta))
          (nep (rope-edit-delta-new-end-point delta)))
      (assert-exact-int-range 'ts-tree-apply-delta! "start-byte" sb 0 %ts-hard-max-bytes)
      (assert-exact-int-range 'ts-tree-apply-delta! "old-end-byte" oeb sb %ts-hard-max-bytes)
      (assert-exact-int-range 'ts-tree-apply-delta! "new-end-byte" neb sb %ts-hard-max-bytes)
      (assert-ts-point 'ts-tree-apply-delta! "start-point" sp)
      (assert-ts-point 'ts-tree-apply-delta! "old-end-point" oep)
      (assert-ts-point 'ts-tree-apply-delta! "new-end-point" nep)
      (unless (ts-point<=? sp oep)
        (raise-assertion-error 'ts-tree-apply-delta!
                               "old-end-point precedes start-point"))
      (unless (ts-point<=? sp nep)
        (raise-assertion-error 'ts-tree-apply-delta!
                               "new-end-point precedes start-point"))
      (let ((vec (u32vector sb oeb neb
                            (car sp) (cdr sp)
                            (car oep) (cdr oep)
                            (car nep) (cdr nep))))
        (gm-ts-tree-edit! raw vec)
        tree))))

(define (ts-tree-changed-ranges old-tree new-tree)
  "Return a packed `u32vector' of `6 * N' changed range fields
`[start-byte end-byte start-row start-col end-row end-col ...]'."
  (let ((raw-old (assert-ts-tree 'ts-tree-changed-ranges old-tree))
        (raw-new (assert-ts-tree 'ts-tree-changed-ranges new-tree)))
    (unless (= (ts-language-id (ts-tree-language old-tree))
               (ts-language-id (ts-tree-language new-tree)))
      (raise-assertion-error 'ts-tree-changed-ranges
                             "trees have different languages"))
    (gm-ts-tree-changed-ranges raw-old raw-new)))

(define (ts-tree-root-node tree)
  (let* ((raw (assert-ts-tree 'ts-tree-root-node tree))
         (pod (gm-ts-tree-root-node raw)))
    (and pod (%make-ts-node tree pod))))

;;; ============================================================================
;;; Nodes (INV-TS2: every <ts-node> pins its parent <ts-tree>)
;;; ============================================================================

(define (wrap-child-node tree pod)
  (and pod (%make-ts-node tree pod)))

(define (ts-node-type node)
  (call-with-values (lambda () (assert-ts-node 'ts-node-type node))
    gm-ts-node-type))

(define (ts-node-symbol node)
  (call-with-values (lambda () (assert-ts-node 'ts-node-symbol node))
    gm-ts-node-symbol))

(define (ts-node-flag? who node bit)
  (call-with-values (lambda () (assert-ts-node who node))
    (lambda (raw-tree pod)
      (not (zero? (logand (gm-ts-node-flags raw-tree pod) bit))))))

(define (ts-node-named? node)     (ts-node-flag? 'ts-node-named? node GM_TS_NODE_FLAG_NAMED))
(define (ts-node-has-error? node) (ts-node-flag? 'ts-node-has-error? node GM_TS_NODE_FLAG_HAS_ERROR))
(define (ts-node-missing? node)   (ts-node-flag? 'ts-node-missing? node GM_TS_NODE_FLAG_MISSING))
(define (ts-node-extra? node)     (ts-node-flag? 'ts-node-extra? node GM_TS_NODE_FLAG_EXTRA))
(define (ts-node-error? node)     (ts-node-flag? 'ts-node-error? node GM_TS_NODE_FLAG_ERROR))

(define (ts-node-range node)
  "Return `#u32(start-byte end-byte start-row start-col end-row end-col)'."
  (call-with-values (lambda () (assert-ts-node 'ts-node-range node))
    gm-ts-node-range))

(define (ts-node-start-byte node) (u32vector-ref (ts-node-range node) 0))
(define (ts-node-end-byte node)   (u32vector-ref (ts-node-range node) 1))
(define (ts-node-start-point node)
  (let ((r (ts-node-range node)))
    (cons (u32vector-ref r 2) (u32vector-ref r 3))))
(define (ts-node-end-point node)
  (let ((r (ts-node-range node)))
    (cons (u32vector-ref r 4) (u32vector-ref r 5))))

(define (ts-node-child-count node)
  (call-with-values (lambda () (assert-ts-node 'ts-node-child-count node))
    (lambda (raw-tree pod) (car (gm-ts-node-child-counts raw-tree pod)))))

(define (ts-node-named-child-count node)
  (call-with-values (lambda () (assert-ts-node 'ts-node-named-child-count node))
    (lambda (raw-tree pod) (cdr (gm-ts-node-child-counts raw-tree pod)))))

(define (ts-node-child node idx)
  (unless (exact-nonneg-int? idx)
    (raise-assertion-error 'ts-node-child
                           (format #f "index must be non-negative integer, got ~s" idx)))
  (call-with-values (lambda () (assert-ts-node 'ts-node-child node))
    (lambda (raw-tree pod)
      (wrap-child-node (ts-node-tree node)
                       (gm-ts-node-child raw-tree pod idx)))))

(define (ts-node-named-child node idx)
  (unless (exact-nonneg-int? idx)
    (raise-assertion-error 'ts-node-named-child
                           (format #f "index must be non-negative integer, got ~s" idx)))
  (call-with-values (lambda () (assert-ts-node 'ts-node-named-child node))
    (lambda (raw-tree pod)
      (wrap-child-node (ts-node-tree node)
                       (gm-ts-node-named-child raw-tree pod idx)))))

(define (ts-node-children node)
  (let ((n (ts-node-child-count node)))
    (let loop ((i 0) (acc '()))
      (if (>= i n)
          (reverse acc)
          (loop (+ i 1) (cons (ts-node-child node i) acc))))))

(define (ts-node-named-children node)
  (let ((n (ts-node-named-child-count node)))
    (let loop ((i 0) (acc '()))
      (if (>= i n)
          (reverse acc)
          (loop (+ i 1) (cons (ts-node-named-child node i) acc))))))

(define (ts-node-child-by-field-name node field-name)
  (let ((name-str (cond
                   ((string? field-name) field-name)
                   ((symbol? field-name) (symbol->string field-name))
                   (else
                    (raise-assertion-error
                     'ts-node-child-by-field-name
                     (format #f "field-name must be string or symbol, got ~s" field-name))))))
    (call-with-values (lambda () (assert-ts-node 'ts-node-child-by-field-name node))
      (lambda (raw-tree pod)
        (wrap-child-node (ts-node-tree node)
                         (gm-ts-node-child-by-field-name raw-tree pod (string->utf8 name-str)))))))

(define (ts-node-parent node)
  (call-with-values (lambda () (assert-ts-node 'ts-node-parent node))
    (lambda (raw-tree pod)
      (wrap-child-node (ts-node-tree node) (gm-ts-node-parent raw-tree pod)))))

(define (ts-node-next-named-sibling node)
  (call-with-values (lambda () (assert-ts-node 'ts-node-next-named-sibling node))
    (lambda (raw-tree pod)
      (wrap-child-node (ts-node-tree node) (gm-ts-node-next-named-sibling raw-tree pod)))))

(define (ts-node-prev-named-sibling node)
  (call-with-values (lambda () (assert-ts-node 'ts-node-prev-named-sibling node))
    (lambda (raw-tree pod)
      (wrap-child-node (ts-node-tree node) (gm-ts-node-prev-named-sibling raw-tree pod)))))

(define (ts-node-descendant-for-byte-range node start-byte end-byte)
  (assert-exact-int-range 'ts-node-descendant-for-byte-range "start-byte"
                          start-byte 0 %ts-hard-max-bytes)
  (assert-exact-int-range 'ts-node-descendant-for-byte-range "end-byte"
                          end-byte start-byte %ts-hard-max-bytes)
  (call-with-values (lambda () (assert-ts-node 'ts-node-descendant-for-byte-range node))
    (lambda (raw-tree pod)
      (wrap-child-node (ts-node-tree node)
                       (gm-ts-node-descendant-for-byte-range raw-tree pod start-byte end-byte)))))

(define (ts-node-named-descendant-for-byte-range node start-byte end-byte)
  (assert-exact-int-range 'ts-node-named-descendant-for-byte-range "start-byte"
                          start-byte 0 %ts-hard-max-bytes)
  (assert-exact-int-range 'ts-node-named-descendant-for-byte-range "end-byte"
                          end-byte start-byte %ts-hard-max-bytes)
  (call-with-values (lambda () (assert-ts-node 'ts-node-named-descendant-for-byte-range node))
    (lambda (raw-tree pod)
      (wrap-child-node (ts-node-tree node)
                       (gm-ts-node-named-descendant-for-byte-range
                        raw-tree pod start-byte end-byte)))))

(define (ts-node-sexp node)
  (call-with-values (lambda () (assert-ts-node 'ts-node-sexp node))
    gm-ts-node-sexp))

(define (ts-node-text node rope)
  (unless (rope? rope)
    (raise-assertion-error 'ts-node-text (format #f "expected <rope>, got ~s" rope)))
  (let* ((r (ts-node-range node))
         (sb (u32vector-ref r 0))
         (eb (min (u32vector-ref r 1) (rope-byte-length rope))))
    (if (<= eb sb)
        ""
        (rope-slice->string rope sb eb #:lossy? #t))))

;;; ============================================================================
;;; Queries & Batched Packed Viewport Captures
;;; ============================================================================

(define (ts-query-alive? q)
  (and (ts-query? q)
       (and (atomic-box-ref (ts-query-raw-box q)) #t)))

(define (ts-query-compile lang source)
  "Compile Tree-sitter S-expression query SOURCE (string or bytevector) for LANG.
Returns `(ok <ts-query>)' or `(err <kernel-error>)' with exact error type and byte offset."
  (assert-ts-language 'ts-query-compile lang)
  (let ((bv (cond
             ((string? source) (string->utf8 source))
             ((bytevector? source) source)
             (else
              (raise-assertion-error
               'ts-query-compile
               (format #f "source must be string or bytevector, got ~s" source))))))
    (let ((res (gm-ts-query-new (ts-language-id lang) bv)))
      (if (vector? res)
          (let ((err-type (vector-ref res 0))
                (err-off  (vector-ref res 1)))
            (err (make-kernel-error
                  'ts-query-compile
                  GM_EINVAL
                  (format #f "Tree-sitter query ~a error at byte offset ~a"
                          (ts-query-error-label err-type) err-off))))
          (let* ((names (gm-ts-query-capture-names res))
                 (pats  (gm-ts-query-pattern-count res))
                 (q (%make-ts-query (make-atomic-box res) lang names pats)))
            (%ts-query-guardian q)
            (ok q))))))

(define (ts-query-free! q)
  (unless (ts-query? q)
    (raise-assertion-error 'ts-query-free!
                           (format #f "expected <ts-query>, got ~s" q)))
  (free-raw-box! (ts-query-raw-box q) gm-ts-query-free!))

(define* (ts-query-captures-packed query tree start-byte end-byte
                                   #:key
                                   (node #f)
                                   (max-captures 65536)
                                   (match-limit 0)
                                   (max-start-depth 0))
  "Execute QUERY over TREE in byte range `[START-BYTE, END-BYTE)' entirely in C11.
Returns a single packed `u32vector' with 8 `uint32' words per capture:
`[pattern-idx capture-idx start-byte end-byte start-row start-col end-row end-col]'."
  (let ((raw-q (assert-ts-query 'ts-query-captures-packed query))
        (raw-t (assert-ts-tree 'ts-query-captures-packed tree)))
    (unless (= (ts-language-id (ts-query-language query))
               (ts-language-id (ts-tree-language tree)))
      (raise-assertion-error 'ts-query-captures-packed
                             "query language does not match tree language"))
    (assert-exact-int-range 'ts-query-captures-packed "start-byte"
                            start-byte 0 %ts-hard-max-bytes)
    (assert-exact-int-range 'ts-query-captures-packed "end-byte"
                            end-byte 0 %ts-hard-max-bytes)
    (assert-exact-int-range 'ts-query-captures-packed "max-captures"
                            max-captures 1 #x1000000)
    (assert-exact-int-range 'ts-query-captures-packed "match-limit"
                            match-limit 0 #x1000000)
    (assert-exact-int-range 'ts-query-captures-packed "max-start-depth"
                            max-start-depth 0 #x100000)
    (let ((node-pod (if node
                        (begin
                          (unless (ts-node? node)
                            (raise-assertion-error
                             'ts-query-captures-packed
                             (format #f "expected <ts-node>, got ~s" node)))
                          (unless (eq? (ts-node-tree node) tree)
                            (raise-assertion-error
                             'ts-query-captures-packed
                             "node does not belong to supplied tree"))
                          (ts-node-pod node))
                        #f))
          (limits (u32vector max-captures match-limit max-start-depth)))
      (gm-ts-query-captures-in-range raw-q raw-t node-pod start-byte end-byte limits))))

(define* (ts-query-captures query tree start-byte end-byte
                            #:key
                            (node #f)
                            (max-captures 65536)
                            (match-limit 0)
                            (max-start-depth 0))
  "Convenience wrapper decoding `ts-query-captures-packed' into a list of `<ts-capture>'."
  (let* ((packed (ts-query-captures-packed query tree start-byte end-byte
                                           #:node node
                                           #:max-captures max-captures
                                           #:match-limit match-limit
                                           #:max-start-depth max-start-depth))
         (names (ts-query-capture-names query))
         (len (u32vector-length packed)))
    (let loop ((i 0) (acc '()))
      (if (>= i len)
          (reverse acc)
          (let ((pat (u32vector-ref packed i))
                (cid (u32vector-ref packed (+ i 1)))
                (sb  (u32vector-ref packed (+ i 2)))
                (eb  (u32vector-ref packed (+ i 3)))
                (sr  (u32vector-ref packed (+ i 4)))
                (sc  (u32vector-ref packed (+ i 5)))
                (er  (u32vector-ref packed (+ i 6)))
                (ec  (u32vector-ref packed (+ i 7))))
            (loop (+ i %ts-capture-stride)
                  (cons (%make-ts-capture pat cid (vector-ref names cid)
                                          sb eb (cons sr sc) (cons er ec))
                        acc)))))))
