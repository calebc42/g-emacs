;;; guixmacs --- Generic persistent Copy-on-Write B+ SumTree (TREE_BASE = 6)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs sumtree)
  #:use-module (srfi srfi-9)
  #:use-module (srfi srfi-9 gnu)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:export (%sumtree-base
            %sumtree-max-children
            <sumtree-spec>
            make-sumtree-spec
            sumtree-spec?
            sumtree-spec-empty-summary
            sumtree-spec-add-summary
            sumtree-spec-item-summary
            sumtree-spec-coalesce-items
            <sumtree>
            sumtree?
            sumtree-empty
            sumtree-empty?
            sumtree-spec
            sumtree-summary
            sumtree-height
            sumtree-item-count
            sumtree-first-item
            sumtree-last-item
            sumtree-from-list
            sumtree-from-vector
            sumtree-push
            sumtree-push-front
            sumtree-concat
            sumtree-seek
            sumtree-split-at
            sumtree-for-each
            sumtree-fold
            sumtree-for-each-range
            sumtree->list
            sumtree->vector
            sumtree-check-invariants!
            ;; Low-level read-only B+ node accessors for zero-alloc specialized descents
            %sumtree-root
            %make-sumtree
            node-height
            node-children
            node-child-summaries
            node-summary
            node-count
            make-leaf-node/summaries
            make-internal-node))

(define %sumtree-base 6)
(define %sumtree-max-children (* 2 %sumtree-base)) ; 12
(define %sumtree-bulk-fanout 8)

;;; --- <sumtree-spec> ---

(define-hot-record-type <sumtree-spec>
  (%make-sumtree-spec empty-summary add-summary item-summary coalesce-items)
  sumtree-spec?
  (empty-summary sumtree-spec-empty-summary)
  (add-summary sumtree-spec-add-summary)
  (item-summary sumtree-spec-item-summary)
  (coalesce-items sumtree-spec-coalesce-items))

(define* (make-sumtree-spec #:key empty-summary add-summary item-summary
                            (coalesce-items #f))
  (unless (procedure? add-summary)
    (raise-assertion-error 'make-sumtree-spec
                           (format #f "add-summary must be a procedure, got ~s"
                                   add-summary)))
  (unless (procedure? item-summary)
    (raise-assertion-error 'make-sumtree-spec
                           (format #f "item-summary must be a procedure, got ~s"
                                   item-summary)))
  (when (and coalesce-items (not (procedure? coalesce-items)))
    (raise-assertion-error 'make-sumtree-spec
                           (format #f "coalesce-items must be #f or a procedure, got ~s"
                                   coalesce-items)))
  (%make-sumtree-spec empty-summary add-summary item-summary coalesce-items))

;;; --- Internal B+ node records ---

;; height = 1 for leaf (children = vector of items), height >= 2 for internal (children = vector of nodes).
(define-hot-record-type <sumtree-node>
  (%make-node height children child-summaries summary count)
  sumtree-node?
  (height node-height)
  (children node-children)
  (child-summaries node-child-summaries)
  (summary node-summary)
  (count node-count))

(set-record-type-printer!
 <sumtree-node>
 (lambda (n port)
   (format port "#<sumtree-node h=~a n=~a items=~a>"
           (node-height n)
           (vector-length (node-children n))
           (node-count n))))

(define-hot-record-type <sumtree>
  (%make-sumtree spec root)
  sumtree?
  (spec sumtree-spec)
  (root %sumtree-root))

(set-record-type-printer!
 <sumtree>
 (lambda (t port)
   (format port "#<sumtree h=~a items=~a>"
           (sumtree-height t)
           (sumtree-item-count t))))

(define (assert-sumtree who t)
  (unless (sumtree? t)
    (raise-assertion-error who (format #f "expected sumtree, got ~s" t))))

(define (assert-same-spec who t1 t2)
  (unless (eq? (sumtree-spec t1) (sumtree-spec t2))
    (raise-assertion-error who "cannot combine sumtrees with different specs")))

;;; --- Node construction helpers ---

(define (vec-slice vec start end)
  (let* ((len (- end start))
         (out (make-vector len)))
    (do ((i 0 (+ i 1)))
        ((>= i len) out)
      (vector-set! out i (vector-ref vec (+ start i))))))

(define (vec-append-2 v1 v2)
  (let* ((n1 (vector-length v1))
         (n2 (vector-length v2))
         (out (make-vector (+ n1 n2))))
    (do ((i 0 (+ i 1))) ((>= i n1))
      (vector-set! out i (vector-ref v1 i)))
    (do ((i 0 (+ i 1))) ((>= i n2) out)
      (vector-set! out (+ n1 i) (vector-ref v2 i)))))

(define (vec-replace-last vec c1 c2)
  ;; Replace last element of VEC with C1 (and C2 if non-#f).
  (let* ((n (vector-length vec))
         (extra (if c2 1 0))
         (out (make-vector (+ n extra))))
    (do ((i 0 (+ i 1))) ((>= i (- n 1)))
      (vector-set! out i (vector-ref vec i)))
    (vector-set! out (- n 1) c1)
    (when c2
      (vector-set! out n c2))
    out))

(define (vec-replace-first vec c1 c2)
  ;; Replace first element of VEC with C1 (and C2 if non-#f).
  (let* ((n (vector-length vec))
         (extra (if c2 1 0))
         (out (make-vector (+ n extra))))
    (vector-set! out 0 c1)
    (if c2
        (begin
          (vector-set! out 1 c2)
          (do ((i 1 (+ i 1))) ((>= i n) out)
            (vector-set! out (+ i 1) (vector-ref vec i))))
        (do ((i 1 (+ i 1))) ((>= i n) out)
          (vector-set! out i (vector-ref vec i))))))

(define (fold-summaries spec sums)
  (let ((n (vector-length sums))
        (add (sumtree-spec-add-summary spec)))
    (if (= n 0)
        (sumtree-spec-empty-summary spec)
        (let loop ((i 1) (acc (vector-ref sums 0)))
          (if (>= i n)
              acc
              (loop (+ i 1) (add acc (vector-ref sums i))))))))

(define (make-leaf-node spec items)
  (let* ((n (vector-length items))
         (item-sum (sumtree-spec-item-summary spec))
         (sums (make-vector n)))
    (do ((i 0 (+ i 1))) ((>= i n))
      (vector-set! sums i (item-sum (vector-ref items i))))
    (%make-node 1 items sums (fold-summaries spec sums) n)))

(define (make-leaf-node/summaries spec items sums)
  (%make-node 1 items sums (fold-summaries spec sums) (vector-length items)))

(define (make-internal-node spec height children)
  (let* ((n (vector-length children))
         (sums (make-vector n)))
    (let loop ((i 0) (cnt 0))
      (if (>= i n)
          (%make-node height children sums (fold-summaries spec sums) cnt)
          (let ((ch (vector-ref children i)))
            (vector-set! sums i (node-summary ch))
            (loop (+ i 1) (+ cnt (node-count ch))))))))

;;; --- Basic accessors ---

(define (sumtree-empty spec)
  (unless (sumtree-spec? spec)
    (raise-assertion-error 'sumtree-empty
                           (format #f "expected sumtree-spec, got ~s" spec)))
  (%make-sumtree spec #f))

(define (sumtree-empty? tree)
  (assert-sumtree 'sumtree-empty? tree)
  (not (%sumtree-root tree)))

(define (sumtree-summary tree)
  (assert-sumtree 'sumtree-summary tree)
  (let ((r (%sumtree-root tree)))
    (if r (node-summary r) (sumtree-spec-empty-summary (sumtree-spec tree)))))

(define (sumtree-height tree)
  (assert-sumtree 'sumtree-height tree)
  (let ((r (%sumtree-root tree)))
    (if r (node-height r) 0)))

(define (sumtree-item-count tree)
  (assert-sumtree 'sumtree-item-count tree)
  (let ((r (%sumtree-root tree)))
    (if r (node-count r) 0)))

(define (node-first-item node)
  (if (= (node-height node) 1)
      (vector-ref (node-children node) 0)
      (node-first-item (vector-ref (node-children node) 0))))

(define (node-last-item node)
  (let ((ch (node-children node)))
    (if (= (node-height node) 1)
        (vector-ref ch (- (vector-length ch) 1))
        (node-last-item (vector-ref ch (- (vector-length ch) 1))))))

(define (sumtree-first-item tree)
  (assert-sumtree 'sumtree-first-item tree)
  (let ((r (%sumtree-root tree)))
    (and r (node-first-item r))))

(define (sumtree-last-item tree)
  (assert-sumtree 'sumtree-last-item tree)
  (let ((r (%sumtree-root tree)))
    (and r (node-last-item r))))

;;; --- Height-balanced B+ tree join (zero underflow possible) ---

(define (split-or-make-leaf spec items sums)
  (let ((n (vector-length items)))
    (if (<= n %sumtree-max-children)
        (values (make-leaf-node/summaries spec items sums) #f)
        (let ((mid (quotient n 2)))
          (values (make-leaf-node/summaries spec
                                            (vec-slice items 0 mid)
                                            (vec-slice sums 0 mid))
                  (make-leaf-node/summaries spec
                                            (vec-slice items mid n)
                                            (vec-slice sums mid n)))))))

(define (split-or-make-internal spec height children)
  (let ((n (vector-length children)))
    (if (<= n %sumtree-max-children)
        (values (make-internal-node spec height children) #f)
        (let ((mid (quotient n 2)))
          (values (make-internal-node spec height (vec-slice children 0 mid))
                  (make-internal-node spec height (vec-slice children mid n)))))))

(define (merge-same-height-nodes spec left right)
  ;; Returns (values n1 n2-or-#f) of same height as LEFT/RIGHT.
  (let ((h (node-height left)))
    (if (= h 1)
        (split-or-make-leaf spec
                            (vec-append-2 (node-children left) (node-children right))
                            (vec-append-2 (node-child-summaries left)
                                          (node-child-summaries right)))
        (split-or-make-internal spec h
                                (vec-append-2 (node-children left)
                                              (node-children right))))))

(define (graft-right spec left right)
  ;; Precondition: (node-height left) > (node-height right).
  ;; Returns (values n1 n2-or-#f) at (node-height left).
  (let* ((hl (node-height left))
         (hr (node-height right))
         (lch (node-children left))
         (last (vector-ref lch (- (vector-length lch) 1))))
    (call-with-values
      (lambda ()
        (if (= hl (+ hr 1))
            (merge-same-height-nodes spec last right)
            (graft-right spec last right)))
      (lambda (c1 c2)
        (split-or-make-internal spec hl (vec-replace-last lch c1 c2))))))

(define (graft-left spec left right)
  ;; Precondition: (node-height left) < (node-height right).
  ;; Returns (values n1 n2-or-#f) at (node-height right).
  (let* ((hl (node-height left))
         (hr (node-height right))
         (rch (node-children right))
         (first (vector-ref rch 0)))
    (call-with-values
      (lambda ()
        (if (= hr (+ hl 1))
            (merge-same-height-nodes spec left first)
            (graft-left spec left first)))
      (lambda (c1 c2)
        (split-or-make-internal spec hr (vec-replace-first rch c1 c2))))))

(define (join-nodes-raw spec left right)
  (cond
   ((not left) right)
   ((not right) left)
   (else
    (let ((hl (node-height left))
          (hr (node-height right)))
      (call-with-values
        (lambda ()
          (cond
           ((= hl hr) (merge-same-height-nodes spec left right))
           ((> hl hr) (graft-right spec left right))
           (else (graft-left spec left right))))
        (lambda (n1 n2)
          (if n2
              (make-internal-node spec (+ (node-height n1) 1) (vector n1 n2))
              n1)))))))

(define (node-drop-last-item spec node)
  ;; Split NODE into prefix without its last item (returns node-or-#f).
  (let* ((h (node-height node))
         (ch (node-children node))
         (n (vector-length ch)))
    (if (= h 1)
        (if (<= n 1)
            #f
            (make-leaf-node/summaries spec
                                      (vec-slice ch 0 (- n 1))
                                      (vec-slice (node-child-summaries node) 0 (- n 1))))
        (let ((sub (node-drop-last-item spec (vector-ref ch (- n 1)))))
          (let loop ((i 0) (acc #f))
            (if (>= i (- n 1))
                (join-nodes-raw spec acc sub)
                (loop (+ i 1) (join-nodes-raw spec acc (vector-ref ch i)))))))))

(define (node-drop-first-item spec node)
  ;; Split NODE into suffix without its first item (returns node-or-#f).
  (let* ((h (node-height node))
         (ch (node-children node))
         (n (vector-length ch)))
    (if (= h 1)
        (if (<= n 1)
            #f
            (make-leaf-node/summaries spec
                                      (vec-slice ch 1 n)
                                      (vec-slice (node-child-summaries node) 1 n)))
        (let ((sub (node-drop-first-item spec (vector-ref ch 0))))
          (let loop ((i 1) (acc sub))
            (if (>= i n)
                acc
                (loop (+ i 1) (join-nodes-raw spec acc (vector-ref ch i)))))))))

(define (join-nodes spec left right)
  (cond
   ((not left) right)
   ((not right) left)
   (else
    (let ((coalesce (sumtree-spec-coalesce-items spec)))
      (if (not coalesce)
          (join-nodes-raw spec left right)
          (let* ((last-l (node-last-item left))
                 (first-r (node-first-item right))
                 (merged (coalesce last-l first-r)))
            (cond
             ((not merged)
              (join-nodes-raw spec left right))
             ((not (list? merged))
              (raise-assertion-error
               'sumtree-coalesce
               (format #f "coalesce-items must return #f or a list, got ~s" merged)))
             ((null? merged)
              ;; 0 items: seam items annihilated; cascade l-rest with r-rest.
              (join-nodes spec
                          (node-drop-last-item spec left)
                          (node-drop-first-item spec right)))
             (else
              ;; General k >= 1 items: cascade leftward with l-rest, across
              ;; emitted items, and rightward with r-rest.
              (let* ((l-rest (node-drop-last-item spec left))
                     (r-rest (node-drop-first-item spec right))
                     (with-merged
                      (let loop ((ms merged) (acc l-rest))
                        (if (null? ms)
                            acc
                            (loop (cdr ms)
                                  (join-nodes spec acc
                                              (make-leaf-node spec (vector (car ms)))))))))
                (join-nodes spec with-merged r-rest))))))))))

;;; --- Bulk construction (O(K) bottom-up) ---

(define (coalesce-items-vector spec vec)
  (let ((coalesce (sumtree-spec-coalesce-items spec))
        (n (vector-length vec)))
    (if (or (not coalesce) (<= n 1))
        vec
        (let loop ((i 0) (pending '()) (left-rev '()))
          (cond
           ((pair? pending)
            (let ((cur (car pending))
                  (rest-pending (cdr pending)))
              (if (null? left-rev)
                  (loop i rest-pending (list cur))
                  (let ((m (coalesce (car left-rev) cur)))
                    (cond
                     ((not m)
                      (loop i rest-pending (cons cur left-rev)))
                     ((not (list? m))
                      (raise-assertion-error
                       'sumtree-coalesce
                       (format #f "coalesce-items must return #f or a list, got ~s" m)))
                     (else
                      (loop i (append m rest-pending) (cdr left-rev))))))))
           ((< i n)
            (let ((cur (vector-ref vec i)))
              (if (null? left-rev)
                  (loop (+ i 1) '() (list cur))
                  (let ((m (coalesce (car left-rev) cur)))
                    (cond
                     ((not m)
                      (loop (+ i 1) '() (cons cur left-rev)))
                     ((not (list? m))
                      (raise-assertion-error
                       'sumtree-coalesce
                       (format #f "coalesce-items must return #f or a list, got ~s" m)))
                     (else
                      (loop (+ i 1) m (cdr left-rev))))))))
           (else
            (list->vector (reverse left-rev))))))))

(define (group-sizes n)
  ;; Partition N items into groups of sizes in [6, 12] (or 1 group if N <= 12).
  (cond
   ((<= n %sumtree-max-children) (list n))
   (else
    (let loop ((rem n) (acc '()))
      (cond
       ((<= rem %sumtree-max-children)
        (reverse (cons rem acc)))
       ((<= rem (+ %sumtree-max-children %sumtree-base))
        ;; rem in [13, 18]: split evenly into two groups in [6, 9].
        (let ((a (quotient rem 2)))
          (reverse (cons (- rem a) (cons a acc)))))
       (else
        (loop (- rem %sumtree-bulk-fanout)
              (cons %sumtree-bulk-fanout acc))))))))

(define (build-level-from-nodes spec height nodes-vec)
  (let ((n (vector-length nodes-vec)))
    (if (= n 1)
        (vector-ref nodes-vec 0)
        (let* ((sizes (group-sizes n))
               (num-parents (length sizes))
               (parents (make-vector num-parents)))
          (let loop ((ss sizes) (idx 0) (off 0))
            (if (null? ss)
                (build-level-from-nodes spec (+ height 1) parents)
                (let* ((sz (car ss))
                       (slice (vec-slice nodes-vec off (+ off sz))))
                  (vector-set! parents idx (make-internal-node spec height slice))
                  (loop (cdr ss) (+ idx 1) (+ off sz)))))))))

(define (sumtree-from-vector spec items-vec)
  (unless (sumtree-spec? spec)
    (raise-assertion-error 'sumtree-from-vector
                           (format #f "expected sumtree-spec, got ~s" spec)))
  (unless (vector? items-vec)
    (raise-assertion-error 'sumtree-from-vector
                           (format #f "expected vector, got ~s" items-vec)))
  (let* ((vec (coalesce-items-vector spec items-vec))
         (n (vector-length vec)))
    (if (= n 0)
        (%make-sumtree spec #f)
        (let* ((sizes (group-sizes n))
               (num-leaves (length sizes))
               (leaves (make-vector num-leaves)))
          (let loop ((ss sizes) (idx 0) (off 0))
            (if (null? ss)
                (%make-sumtree spec (build-level-from-nodes spec 2 leaves))
                (let* ((sz (car ss))
                       (slice (vec-slice vec off (+ off sz))))
                  (vector-set! leaves idx (make-leaf-node spec slice))
                  (loop (cdr ss) (+ idx 1) (+ off sz)))))))))

(define (sumtree-from-list spec items-list)
  (unless (sumtree-spec? spec)
    (raise-assertion-error 'sumtree-from-list
                           (format #f "expected sumtree-spec, got ~s" spec)))
  (unless (list? items-list)
    (raise-assertion-error 'sumtree-from-list
                           (format #f "expected list, got ~s" items-list)))
  (sumtree-from-vector spec (list->vector items-list)))

;;; --- Push & Concat ---

(define (sumtree-push tree item)
  (assert-sumtree 'sumtree-push tree)
  (let* ((spec (sumtree-spec tree))
         (leaf (make-leaf-node spec (vector item))))
    (%make-sumtree spec (join-nodes spec (%sumtree-root tree) leaf))))

(define (sumtree-push-front tree item)
  (assert-sumtree 'sumtree-push-front tree)
  (let* ((spec (sumtree-spec tree))
         (leaf (make-leaf-node spec (vector item))))
    (%make-sumtree spec (join-nodes spec leaf (%sumtree-root tree)))))

(define (sumtree-concat left right)
  (assert-sumtree 'sumtree-concat left)
  (assert-sumtree 'sumtree-concat right)
  (assert-same-spec 'sumtree-concat left right)
  (%make-sumtree (sumtree-spec left)
                 (join-nodes (sumtree-spec left)
                             (%sumtree-root left)
                             (%sumtree-root right))))

;;; --- Seek & Split ---

(define (sumtree-seek tree pred)
  "Descend TREE in O(log K) to the first leaf item where `(pred acc-after-item)'
returns `#t'. Returns `(values item-or-#f item-index prefix-summary)'."
  (assert-sumtree 'sumtree-seek tree)
  (unless (procedure? pred)
    (raise-assertion-error 'sumtree-seek
                           (format #f "expected predicate procedure, got ~s" pred)))
  (let* ((spec (sumtree-spec tree))
         (add (sumtree-spec-add-summary spec))
         (empty-s (sumtree-spec-empty-summary spec))
         (root (%sumtree-root tree)))
    (if (not root)
        (values #f 0 empty-s)
        (let descend ((node root) (prefix empty-s) (idx-base 0))
          (let* ((h (node-height node))
                 (ch (node-children node))
                 (sums (node-child-summaries node))
                 (n (vector-length ch)))
            (let loop ((i 0) (acc prefix) (ib idx-base))
              (if (>= i n)
                  (values #f ib acc)
                  (let* ((cs (vector-ref sums i))
                         (next-acc (add acc cs)))
                    (if (pred next-acc)
                        (if (= h 1)
                            (values (vector-ref ch i) ib acc)
                            (descend (vector-ref ch i) acc ib))
                        (loop (+ i 1)
                              next-acc
                              (+ ib (if (= h 1)
                                        1
                                        (node-count (vector-ref ch i))))))))))))))

(define* (sumtree-split-at tree pred #:optional (split-item-fn #f))
  "Split TREE in O(log K) at the first item where `(pred acc-after-item)' holds.
When SPLIT-ITEM-FN is provided, it is called as `(split-item-fn item prefix-summary)'
and must return `(values left-item-or-#f right-item-or-#f)'.
Returns `(values left-tree right-tree)'."
  (assert-sumtree 'sumtree-split-at tree)
  (unless (procedure? pred)
    (raise-assertion-error 'sumtree-split-at
                           (format #f "expected predicate procedure, got ~s" pred)))
  (when (and split-item-fn (not (procedure? split-item-fn)))
    (raise-assertion-error 'sumtree-split-at
                           (format #f "expected #f or procedure, got ~s" split-item-fn)))
  (let* ((spec (sumtree-spec tree))
         (add (sumtree-spec-add-summary spec))
         (empty-s (sumtree-spec-empty-summary spec))
         (root (%sumtree-root tree)))
    (if (not root)
        (values tree tree)
        (let descend ((node root) (prefix empty-s))
          (let* ((h (node-height node))
                 (ch (node-children node))
                 (sums (node-child-summaries node))
                 (n (vector-length ch)))
            (let loop ((i 0) (acc prefix))
              (cond
               ((>= i n)
                ;; Predicate never matched: everything goes left.
                (values (%make-sumtree spec node) (%make-sumtree spec #f)))
               ((pred (add acc (vector-ref sums i)))
                (if (= h 1)
                    ;; Split leaf at index i.
                    (let ((left-pre (if (> i 0)
                                        (make-leaf-node/summaries
                                         spec
                                         (vec-slice ch 0 i)
                                         (vec-slice sums 0 i))
                                        #f))
                          (right-post (if (< (+ i 1) n)
                                          (make-leaf-node/summaries
                                           spec
                                           (vec-slice ch (+ i 1) n)
                                           (vec-slice sums (+ i 1) n))
                                          #f))
                          (item (vector-ref ch i)))
                      (if (not split-item-fn)
                          (let ((right-all
                                 (make-leaf-node/summaries
                                  spec
                                  (vec-slice ch i n)
                                  (vec-slice sums i n))))
                            (values (%make-sumtree spec left-pre)
                                    (%make-sumtree spec right-all)))
                          (call-with-values (lambda () (split-item-fn item acc))
                            (lambda (li ri)
                              (let ((l-root (if li
                                                (join-nodes spec left-pre
                                                            (make-leaf-node spec (vector li)))
                                                left-pre))
                                    (r-root (if ri
                                                (join-nodes spec
                                                            (make-leaf-node spec (vector ri))
                                                            right-post)
                                                right-post)))
                                (values (%make-sumtree spec l-root)
                                        (%make-sumtree spec r-root)))))))
                    ;; Internal node: recurse into child i, join left/right sibling subtrees.
                    (call-with-values (lambda () (descend (vector-ref ch i) acc))
                      (lambda (sub-l sub-r)
                        (let* ((left-sibs
                                (cond
                                 ((= i 0) #f)
                                 ((= i 1) (vector-ref ch 0))
                                 ((>= i %sumtree-base)
                                  (make-internal-node spec h (vec-slice ch 0 i)))
                                 (else
                                  (let ljoin ((k 1) (acc-n (vector-ref ch 0)))
                                    (if (>= k i)
                                        acc-n
                                        (ljoin (+ k 1)
                                               (join-nodes-raw spec acc-n (vector-ref ch k))))))))
                               (l-root (join-nodes spec left-sibs (%sumtree-root sub-l)))
                               (rcnt (- n (+ i 1)))
                               (right-sibs
                                (cond
                                 ((<= rcnt 0) #f)
                                 ((= rcnt 1) (vector-ref ch (+ i 1)))
                                 ((>= rcnt %sumtree-base)
                                  (make-internal-node spec h (vec-slice ch (+ i 1) n)))
                                 (else
                                  (let rjoin ((k (+ i 2)) (acc-n (vector-ref ch (+ i 1))))
                                    (if (>= k n)
                                        acc-n
                                        (rjoin (+ k 1)
                                               (join-nodes-raw spec acc-n (vector-ref ch k))))))))
                               (r-root (join-nodes spec (%sumtree-root sub-r) right-sibs)))
                          (values (%make-sumtree spec l-root)
                                  (%make-sumtree spec r-root)))))))
               (else
                (loop (+ i 1) (add acc (vector-ref sums i)))))))))))

;;; --- Traversal & Folding ---

(define (sumtree-for-each proc tree)
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-for-each
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree 'sumtree-for-each tree)
  (let ((r (%sumtree-root tree)))
    (when r
      (let walk ((node r))
        (let ((ch (node-children node))
              (n (vector-length (node-children node))))
          (if (= (node-height node) 1)
              (do ((i 0 (+ i 1))) ((>= i n))
                (proc (vector-ref ch i)))
              (do ((i 0 (+ i 1))) ((>= i n))
                (walk (vector-ref ch i)))))))))

(define (sumtree-fold proc init tree)
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-fold
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree 'sumtree-fold tree)
  (let ((r (%sumtree-root tree)))
    (if (not r)
        init
        (let walk ((node r) (acc init))
          (let* ((ch (node-children node))
                 (n (vector-length ch)))
            (if (= (node-height node) 1)
                (let loop ((i 0) (a acc))
                  (if (>= i n)
                      a
                      (loop (+ i 1) (proc (vector-ref ch i) a))))
                (let loop ((i 0) (a acc))
                  (if (>= i n)
                      a
                      (loop (+ i 1) (walk (vector-ref ch i) a))))))))))

(define (sumtree-for-each-range proc tree start-pred end-pred)
  "Visit every leaf item overlapping the range where `(start-pred acc-after)` is `#t`
and `(end-pred acc-before)` is `#f`, passing `(proc item prefix-summary)`."
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-for-each-range
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree 'sumtree-for-each-range tree)
  (unless (procedure? start-pred)
    (raise-assertion-error 'sumtree-for-each-range
                           (format #f "expected start-pred procedure, got ~s" start-pred)))
  (unless (procedure? end-pred)
    (raise-assertion-error 'sumtree-for-each-range
                           (format #f "expected end-pred procedure, got ~s" end-pred)))
  (let* ((spec (sumtree-spec tree))
         (add (sumtree-spec-add-summary spec))
         (empty-s (sumtree-spec-empty-summary spec))
         (r (%sumtree-root tree)))
    (when r
      (let walk ((node r) (prefix empty-s))
        (let* ((h (node-height node))
               (ch (node-children node))
               (sums (node-child-summaries node))
               (n (vector-length ch)))
          (let loop ((i 0) (acc prefix))
            (when (< i n)
              (unless (end-pred acc)
                (let ((next-acc (add acc (vector-ref sums i))))
                  (when (start-pred next-acc)
                    (if (= h 1)
                        (proc (vector-ref ch i) acc)
                        (walk (vector-ref ch i) acc)))
                  (loop (+ i 1) next-acc))))))))))

(define (sumtree->list tree)
  (assert-sumtree 'sumtree->list tree)
  (reverse (sumtree-fold cons '() tree)))

(define (sumtree->vector tree)
  (assert-sumtree 'sumtree->vector tree)
  (let* ((n (sumtree-item-count tree))
         (out (make-vector n))
         (idx 0))
    (sumtree-for-each (lambda (item)
                        (vector-set! out idx item)
                        (set! idx (+ idx 1)))
                      tree)
    out))

;;; --- Structural invariant checker (for tests & fuzzing) ---

(define* (sumtree-check-invariants! tree #:key (summary=? equal?))
  (assert-sumtree 'sumtree-check-invariants! tree)
  (let* ((spec (sumtree-spec tree))
         (add (sumtree-spec-add-summary spec))
         (item-sum (sumtree-spec-item-summary spec))
         (coalesce (sumtree-spec-coalesce-items spec))
         (root (%sumtree-root tree)))
    (when root
      (let check ((node root) (is-root? #t))
        (let* ((h (node-height node))
               (ch (node-children node))
               (sums (node-child-summaries node))
               (n (vector-length ch)))
          (unless (= n (vector-length sums))
            (error "sumtree invariant: children/summaries length mismatch" n))
          (if is-root?
              (if (= h 1)
                  (unless (and (>= n 1) (<= n %sumtree-max-children))
                    (error "sumtree invariant: root leaf out of bounds" n))
                  (unless (and (>= n 2) (<= n %sumtree-max-children))
                    (error "sumtree invariant: root internal out of bounds" n)))
              (unless (and (>= n %sumtree-base) (<= n %sumtree-max-children))
                (error "sumtree invariant: non-root node out of [6, 12]" h n)))
          (let loop ((i 0) (acc (sumtree-spec-empty-summary spec)) (cnt 0))
            (if (>= i n)
                (begin
                  (unless (summary=? acc (node-summary node))
                    (error "sumtree invariant: node summary mismatch" acc (node-summary node)))
                  (unless (= cnt (node-count node))
                    (error "sumtree invariant: node count mismatch" cnt (node-count node))))
                (let ((el (vector-ref ch i))
                      (cs (vector-ref sums i)))
                  (if (= h 1)
                      (let ((es (item-sum el)))
                        (unless (summary=? es cs)
                          (error "sumtree invariant: leaf item summary mismatch" es cs))
                        (loop (+ i 1) (add acc cs) (+ cnt 1)))
                      (begin
                        (unless (= (node-height el) (- h 1))
                          (error "sumtree invariant: child height mismatch"
                                 (node-height el) (- h 1)))
                        (check el #f)
                        (unless (summary=? (node-summary el) cs)
                          (error "sumtree invariant: child summary mismatch"))
                        (loop (+ i 1) (add acc cs) (+ cnt (node-count el))))))))))
      (when coalesce
        (let ((prev #f))
          (sumtree-for-each
           (lambda (item)
             (when (and prev (coalesce prev item))
               (error "sumtree invariant: adjacent items should have coalesced" prev item))
             (set! prev item))
           tree))))
    #t))
