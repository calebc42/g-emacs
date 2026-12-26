;;; guixmacs --- Generic persistent Copy-on-Write B+ SumTree (TREE_BASE = 6)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs sumtree)
  #:use-module (srfi srfi-9)
  #:use-module (srfi srfi-9 gnu)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:export (%sumtree-base
            %sumtree-max-children
            %test-sumtree-base
            call-with-test-sumtree-base
            <sumtree-spec>
            make-sumtree-spec
            sumtree-spec?
            sumtree-spec-empty-summary
            sumtree-spec-add-summary
            sumtree-spec-item-summary
            sumtree-spec-coalesce-items
            sumtree-spec-base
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
            ;; Hygienic zero-allocation descent, range-walk & point-edit macros (R1)
            sumtree-descend
            define-sumtree-descender
            sumtree-walk-range
            sumtree-replace-at
            ;; Stateful cursor & subtree-reusing slice/suffix (R2)
            <sumtree-cursor>
            make-sumtree-cursor
            sumtree-cursor?
            sumtree-cursor-tree
            sumtree-cursor-copy
            sumtree-cursor-valid?
            sumtree-cursor-at-end?
            sumtree-cursor-before-start?
            sumtree-cursor-index
            sumtree-cursor-item
            sumtree-cursor-item-summary
            sumtree-cursor-prefix
            sumtree-cursor-end-summary
            sumtree-cursor-reset!
            sumtree-cursor-next!
            sumtree-cursor-prev!
            sumtree-cursor-seek!
            sumtree-cursor-seek-forward!
            sumtree-cursor-slice!
            sumtree-cursor-suffix
            ;; Ordered persistent map & interval-augmented map (R3, G1, G2)
            <sumtree-map>
            make-sumtree-map
            sumtree-map?
            sumtree-map-empty?
            sumtree-map-size
            sumtree-map-key<?
            sumtree-map-tree
            sumtree-map-augmented?
            sumtree-map-aug-summary
            sumtree-map-clear
            alist->sumtree-map
            sumtree-map-from-sorted-vector
            sumtree-map->alist
            sumtree-map->vector
            sumtree-map-keys
            sumtree-map-values
            sumtree-map-ref
            sumtree-map-entry
            sumtree-map-contains?
            sumtree-map-min-entry
            sumtree-map-max-entry
            sumtree-map-lower-bound
            sumtree-map-upper-bound
            sumtree-map-floor-entry
            sumtree-map-prev-entry
            sumtree-map-insert
            sumtree-map-update
            sumtree-map-delete
            sumtree-map-delete-range
            sumtree-map-filter
            sumtree-map-map
            sumtree-map-merge
            sumtree-map-cursor
            sumtree-map-for-each
            sumtree-map-fold
            sumtree-map-for-each-range
            sumtree-map-range->alist
            sumtree-map-query-aug
            sumtree-map-check-invariants!
            ;; Ordered persistent set (R3)
            <sumtree-set>
            make-sumtree-set
            sumtree-set?
            sumtree-set-empty?
            sumtree-set-size
            sumtree-set-key<?
            sumtree-set-tree
            sumtree-set-clear
            list->sumtree-set
            sumtree-set->list
            sumtree-set->vector
            sumtree-set-contains?
            sumtree-set-min
            sumtree-set-max
            sumtree-set-lower-bound
            sumtree-set-upper-bound
            sumtree-set-floor
            sumtree-set-prev
            sumtree-set-add
            sumtree-set-delete
            sumtree-set-delete-range
            sumtree-set-filter
            sumtree-set-union
            sumtree-set-intersection
            sumtree-set-difference
            sumtree-set-subset?
            sumtree-set-equal?
            sumtree-set-for-each
            sumtree-set-fold
            sumtree-set-for-each-range
            sumtree-set-check-invariants!))

(define %sumtree-base 6)
(define %sumtree-max-children (* 2 %sumtree-base)) ; 12
;; P4: Maximally dense even bulk packing `ceil(n / 12)` guarantees `[B, 2B]`
;; children for all `B >= 2` and `n > 2B` with zero underflow. Benchmarked on
;; 100 MiB ropes & 2.16M-row DisplayMaps vs fanout 8/10/11: cuts node count
;; 36.3–39.0% (rope height 6->5, DisplayMap height 8->6) and speeds bulk builds
;; while keeping point edits well below the 10 us gate (6.68 us vs 5.61 us).
(define %sumtree-bulk-fanout %sumtree-max-children)

(define %test-sumtree-base (make-parameter #f))

(define (assert-valid-sumtree-base who base)
  (when base
    (unless (and (exact-integer? base) (>= base 2) (<= base 64))
      (raise-assertion-error
       who
       (format #f "sumtree base must be #f or exact integer in [2, 64], got ~s" base)))))

(define (call-with-test-sumtree-base base thunk)
  "Run THUNK with newly constructed SumTree nodes using branching base BASE
(or `#f' for default 6). BASE must be `#f' or an exact integer in `[2, 64]'."
  (assert-valid-sumtree-base 'call-with-test-sumtree-base base)
  (parameterize ((%test-sumtree-base base))
    (thunk)))

;;; --- <sumtree-spec> ---

(define-hot-record-type <sumtree-spec>
  (%make-sumtree-spec empty-summary add-summary item-summary coalesce-items base)
  sumtree-spec?
  (empty-summary sumtree-spec-empty-summary)
  (add-summary sumtree-spec-add-summary)
  (item-summary sumtree-spec-item-summary)
  (coalesce-items sumtree-spec-coalesce-items)
  (base sumtree-spec-base))

(define-inlinable (effective-sumtree-base spec)
  (or (sumtree-spec-base spec)
      (%test-sumtree-base)
      %sumtree-base))

(define* (make-sumtree-spec #:key empty-summary add-summary item-summary
                            (coalesce-items #f)
                            (base #f))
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
  (assert-valid-sumtree-base 'make-sumtree-spec base)
  (%make-sumtree-spec empty-summary add-summary item-summary coalesce-items base))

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
  (let ((n (vector-length items))
        (max-ch (* 2 (effective-sumtree-base spec))))
    (if (<= n max-ch)
        (values (make-leaf-node/summaries spec items sums) #f)
        (let ((mid (quotient n 2)))
          (values (make-leaf-node/summaries spec
                                            (vec-slice items 0 mid)
                                            (vec-slice sums 0 mid))
                  (make-leaf-node/summaries spec
                                            (vec-slice items mid n)
                                            (vec-slice sums mid n)))))))

(define (split-or-make-internal spec height children)
  (let ((n (vector-length children))
        (max-ch (* 2 (effective-sumtree-base spec))))
    (if (<= n max-ch)
        (values (make-internal-node spec height children) #f)
        (let ((mid (quotient n 2)))
          (values (make-internal-node spec height (vec-slice children 0 mid))
                  (make-internal-node spec height (vec-slice children mid n)))))))

(define (vec-replace-1 vec idx val)
  (let* ((n (vector-length vec))
         (out (make-vector n)))
    (do ((k 0 (+ k 1))) ((>= k n))
      (vector-set! out k (vector-ref vec k)))
    (vector-set! out idx val)
    out))

(define (vec-replace-1->2 vec idx v1 v2)
  (let* ((n (vector-length vec))
         (out (make-vector (+ n 1))))
    (do ((k 0 (+ k 1))) ((>= k idx))
      (vector-set! out k (vector-ref vec k)))
    (vector-set! out idx v1)
    (vector-set! out (+ idx 1) v2)
    (do ((k (+ idx 1) (+ k 1))) ((>= k n) out)
      (vector-set! out (+ k 1) (vector-ref vec k)))))

(define (finish-leaf-replace spec total-items ch sums i r1 r2)
  (cond
   ((not r1) (values #f #f))
   ((eq? r1 'empty)
    (when (> total-items 1)
      (raise-assertion-error 'sumtree-replace-at
                             "cannot empty a leaf item in a multi-item sumtree"))
    (values 'empty #f))
   ((not r2)
    (let ((item-sum (sumtree-spec-item-summary spec)))
      (values (make-leaf-node/summaries spec
                                        (vec-replace-1 ch i r1)
                                        (vec-replace-1 sums i (item-sum r1)))
              #f)))
   (else
    (let ((item-sum (sumtree-spec-item-summary spec)))
      (split-or-make-leaf spec
                          (vec-replace-1->2 ch i r1 r2)
                          (vec-replace-1->2 sums i (item-sum r1) (item-sum r2)))))))

(define (finish-internal-replace spec h ch i n1 n2)
  (cond
   ((not n1) (values #f #f))
   ((eq? n1 'empty) (values 'empty #f))
   ((not n2)
    (values (make-internal-node spec h (vec-replace-1 ch i n1)) #f))
   (else
    (split-or-make-internal spec h (vec-replace-1->2 ch i n1 n2)))))

(define (finish-root-replace spec n1 n2)
  (cond
   ((not n1) #f)
   ((eq? n1 'empty) (%make-sumtree spec #f))
   (n2 (%make-sumtree spec
                      (make-internal-node spec (+ (node-height n1) 1) (vector n1 n2))))
   (else (%make-sumtree spec n1))))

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

(define (build-level-from-nodes spec height nodes-vec max-ch)
  (let ((n (vector-length nodes-vec)))
    (cond
     ((= n 1) (vector-ref nodes-vec 0))
     ((<= n max-ch)
      (make-internal-node spec height nodes-vec))
     (else
      (let* ((num-parents (quotient (+ n (- max-ch 1)) max-ch))
             (base-sz (quotient n num-parents))
             (extra (modulo n num-parents))
             (parents (make-vector num-parents)))
        (let loop ((idx 0) (off 0))
          (if (>= idx num-parents)
              (build-level-from-nodes spec (+ height 1) parents max-ch)
              (let* ((sz (if (< idx extra) (+ base-sz 1) base-sz))
                     (slice (vec-slice nodes-vec off (+ off sz))))
                (vector-set! parents idx (make-internal-node spec height slice))
                (loop (+ idx 1) (+ off sz))))))))))

(define (sumtree-from-vector spec items-vec)
  (unless (sumtree-spec? spec)
    (raise-assertion-error 'sumtree-from-vector
                           (format #f "expected sumtree-spec, got ~s" spec)))
  (unless (vector? items-vec)
    (raise-assertion-error 'sumtree-from-vector
                           (format #f "expected vector, got ~s" items-vec)))
  (let* ((vec (coalesce-items-vector spec items-vec))
         (n (vector-length vec))
         (max-ch (* 2 (effective-sumtree-base spec))))
    (cond
     ((= n 0) (%make-sumtree spec #f))
     ((<= n max-ch)
      (%make-sumtree spec (make-leaf-node spec (vec-slice vec 0 n))))
     (else
      (let* ((num-leaves (quotient (+ n (- max-ch 1)) max-ch))
             (base-sz (quotient n num-leaves))
             (extra (modulo n num-leaves))
             (leaves (make-vector num-leaves)))
        (let loop ((idx 0) (off 0))
          (if (>= idx num-leaves)
              (%make-sumtree spec (build-level-from-nodes spec 2 leaves max-ch))
              (let* ((sz (if (< idx extra) (+ base-sz 1) base-sz))
                     (slice (vec-slice vec off (+ off sz))))
                (vector-set! leaves idx (make-leaf-node spec slice))
                (loop (+ idx 1) (+ off sz))))))))))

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

;;; --- Hygienic Zero-Allocation Descent, Range-Walk & Point-Edit Macros (R1) ---

(define-syntax sumtree-descend
  (lambda (stx)
    (syntax-case stx ()
      ((_ tree-expr ((acc-var init-expr) ...) clause ...)
       (let ((acc-vars #'(acc-var ...))
             (init-exprs #'(init-expr ...)))
         (for-each (lambda (v)
                     (unless (identifier? v)
                       (syntax-violation 'sumtree-descend
                                         "accumulator must be an identifier"
                                         stx v)))
                   acc-vars)
         (let parse ((rest #'(clause ...))
                     (idx-var #f)
                     (empty-expr #'#f)
                     (exhausted-expr #'#f)
                     (child-spec #f)
                     (let-binds #'())
                     (prune-test #f)
                     (prune-expr #f)
                     (hit-test #f)
                     (adv-binds #'())
                     (adv-exprs #f)
                     (leaf-spec #f)
                     (leaf-body #f))
           (syntax-case rest ()
             (()
              (begin
                (unless child-spec
                  (syntax-violation 'sumtree-descend "missing #:child clause" stx))
                (unless hit-test
                  (syntax-violation 'sumtree-descend "missing #:hit? clause" stx))
                (unless adv-exprs
                  (syntax-violation 'sumtree-descend "missing #:advance clause" stx))
                (unless leaf-body
                  (syntax-violation 'sumtree-descend "missing #:leaf clause" stx))
                (unless (= (length adv-exprs) (length acc-vars))
                  (syntax-violation 'sumtree-descend
                                    "#:advance expression count must match accumulator count"
                                    stx))
                (let* ((acc-tmps (generate-temporaries acc-vars))
                       (idx-tmps (if idx-var (generate-temporaries (list idx-var)) '()))
                       (descend-binds
                        (append (map (lambda (tmp init) #`(#,tmp #,init))
                                     acc-tmps init-exprs)
                                (if idx-var
                                    (list #`(#,(car idx-tmps) 0))
                                    '())))
                       (loop-binds
                        (append (map (lambda (v tmp) #`(#,v #,tmp))
                                     acc-vars acc-tmps)
                                (if idx-var
                                    (list #`(#,idx-var #,(car idx-tmps)))
                                    '())))
                       (descend-args
                        (if idx-var
                            (append acc-vars (list idx-var))
                            acc-vars))
                       (loop-next-args
                        (if idx-var
                            (append adv-exprs
                                    (list #`(+ #,idx-var
                                               (if (= h 1)
                                                   1
                                                   (node-count (vector-ref ch i))))))
                            adv-exprs))
                       (child-binds
                        (syntax-case child-spec ()
                          ((cs)
                           (begin
                             (unless (identifier? #'cs)
                               (syntax-violation 'sumtree-descend
                                                 "#:child summary binder must be an identifier"
                                                 stx #'cs))
                             #'((cs (vector-ref sums i)))))
                          ((cs last?)
                           (begin
                             (unless (and (identifier? #'cs) (identifier? #'last?))
                               (syntax-violation 'sumtree-descend
                                                 "#:child binders must be identifiers"
                                                 stx child-spec))
                             #'((cs (vector-ref sums i))
                                (last? (= i (- n 1))))))
                          (_
                           (syntax-violation 'sumtree-descend
                                             "#:child expects (cs) or (cs last?)"
                                             stx child-spec))))
                       (leaf-expr
                        (syntax-case leaf-spec ()
                          (() #`(begin #,@leaf-body))
                          ((item)
                           (begin
                             (unless (identifier? #'item)
                               (syntax-violation 'sumtree-descend
                                                 "#:leaf binder must be an identifier"
                                                 stx #'item))
                             #`(let ((item (vector-ref ch i)))
                                 #,@leaf-body)))
                          (_
                           (syntax-violation 'sumtree-descend
                                             "#:leaf expects () or (item)"
                                             stx leaf-spec))))
                       (hit-core
                        #`(if (= h 1)
                              #,leaf-expr
                              (descend (vector-ref ch i) #,@descend-args)))
                       (hit-branch
                        (if prune-test
                            #`(if #,prune-test #,prune-expr #,hit-core)
                            hit-core))
                       (miss-call
                        #`(loop (+ i 1) #,@loop-next-args))
                       (miss-branch
                        (if (null? adv-binds)
                            miss-call
                            #`(let* #,adv-binds #,miss-call)))
                       (decision
                        #`(if #,hit-test #,hit-branch #,miss-branch))
                       (body-with-let
                        (if (null? let-binds)
                            decision
                            #`(let* #,let-binds #,decision))))
                  #`(let ((t tree-expr))
                      (assert-sumtree 'sumtree-descend t)
                      (let ((root (%sumtree-root t)))
                        (if (not root)
                            #,empty-expr
                            (let descend ((node root) #,@descend-binds)
                              (let* ((h (node-height node))
                                     (ch (node-children node))
                                     (sums (node-child-summaries node))
                                     (n (vector-length ch)))
                                (let loop ((i 0) #,@loop-binds)
                                  (if (>= i n)
                                      #,exhausted-expr
                                      (let #,child-binds
                                        #,body-with-let)))))))))))
             ((kw . more)
              (let ((k (syntax->datum #'kw)))
                (cond
                 ((eq? k #:index)
                  (syntax-case #'more ()
                    ((v . tl)
                     (begin
                       (unless (identifier? #'v)
                         (syntax-violation 'sumtree-descend "#:index expects an identifier" stx #'v))
                       (parse #'tl #'v empty-expr exhausted-expr child-spec
                              let-binds prune-test prune-expr hit-test
                              adv-binds adv-exprs leaf-spec leaf-body)))
                    (_ (syntax-violation 'sumtree-descend "malformed #:index clause" stx))))
                 ((eq? k #:empty)
                  (syntax-case #'more ()
                    ((e . tl)
                     (parse #'tl idx-var #'e exhausted-expr child-spec
                            let-binds prune-test prune-expr hit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-descend "malformed #:empty clause" stx))))
                 ((eq? k #:exhausted)
                  (syntax-case #'more ()
                    ((e . tl)
                     (parse #'tl idx-var empty-expr #'e child-spec
                            let-binds prune-test prune-expr hit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-descend "malformed #:exhausted clause" stx))))
                 ((eq? k #:child)
                  (syntax-case #'more ()
                    ((spec . tl)
                     (parse #'tl idx-var empty-expr exhausted-expr #'spec
                            let-binds prune-test prune-expr hit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-descend "malformed #:child clause" stx))))
                 ((eq? k #:let)
                  (syntax-case #'more ()
                    ((((lv le) ...) . tl)
                     (parse #'tl idx-var empty-expr exhausted-expr child-spec
                            #'((lv le) ...) prune-test prune-expr hit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-descend "malformed #:let clause" stx))))
                 ((eq? k #:prune)
                  (syntax-case #'more ()
                    ((pt pe . tl)
                     (parse #'tl idx-var empty-expr exhausted-expr child-spec
                            let-binds #'pt #'pe hit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-descend "malformed #:prune clause" stx))))
                 ((eq? k #:hit?)
                  (syntax-case #'more ()
                    ((ht . tl)
                     (parse #'tl idx-var empty-expr exhausted-expr child-spec
                            let-binds prune-test prune-expr #'ht
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-descend "malformed #:hit? clause" stx))))
                 ((eq? k #:advance-let)
                  (syntax-case #'more ()
                    ((((av ae) ...) . tl)
                     (parse #'tl idx-var empty-expr exhausted-expr child-spec
                            let-binds prune-test prune-expr hit-test
                            #'((av ae) ...) adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-descend "malformed #:advance-let clause" stx))))
                 ((eq? k #:advance)
                  (syntax-case #'more ()
                    (((ae ...) . tl)
                     (parse #'tl idx-var empty-expr exhausted-expr child-spec
                            let-binds prune-test prune-expr hit-test
                            adv-binds #'(ae ...) leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-descend "malformed #:advance clause" stx))))
                 ((eq? k #:leaf)
                  (syntax-case #'more ()
                    ((lspec b1 b ...)
                     (parse #'() idx-var empty-expr exhausted-expr child-spec
                            let-binds prune-test prune-expr hit-test
                            adv-binds adv-exprs #'lspec #'(b1 b ...)))
                    (_ (syntax-violation 'sumtree-descend "malformed #:leaf clause" stx))))
                 (else
                  (syntax-violation 'sumtree-descend "unknown clause keyword" stx #'kw))))))))))))

(define-syntax-rule (define-sumtree-descender (name tree-arg arg ...) accs clause ...)
  (define (name tree-arg arg ...)
    (sumtree-descend tree-arg accs clause ...)))

(define-syntax sumtree-walk-range
  (lambda (stx)
    (syntax-case stx ()
      ((_ tree-expr ((acc-var init-expr) ...) clause ...)
       (let ((acc-vars #'(acc-var ...))
             (init-exprs #'(init-expr ...)))
         (for-each (lambda (v)
                     (unless (identifier? v)
                       (syntax-violation 'sumtree-walk-range
                                         "accumulator must be an identifier"
                                         stx v)))
                   acc-vars)
         (let parse ((rest #'(clause ...))
                     (while-test #f)
                     (child-spec #f)
                     (let-binds #'())
                     (visit-test #f)
                     (adv-binds #'())
                     (adv-exprs #f)
                     (leaf-spec #f)
                     (leaf-body #f))
           (syntax-case rest ()
             (()
              (begin
                (unless while-test
                  (syntax-violation 'sumtree-walk-range "missing #:while clause" stx))
                (unless child-spec
                  (syntax-violation 'sumtree-walk-range "missing #:child clause" stx))
                (unless visit-test
                  (syntax-violation 'sumtree-walk-range "missing #:visit? clause" stx))
                (unless adv-exprs
                  (syntax-violation 'sumtree-walk-range "missing #:advance clause" stx))
                (unless leaf-body
                  (syntax-violation 'sumtree-walk-range "missing #:leaf clause" stx))
                (unless (= (length adv-exprs) (length acc-vars))
                  (syntax-violation 'sumtree-walk-range
                                    "#:advance expression count must match accumulator count"
                                    stx))
                (let* ((acc-tmps (generate-temporaries acc-vars))
                       (walk-binds (map (lambda (tmp init) #`(#,tmp #,init))
                                        acc-tmps init-exprs))
                       (loop-binds (map (lambda (v tmp) #`(#,v #,tmp))
                                        acc-vars acc-tmps))
                       (child-binds
                        (syntax-case child-spec ()
                          ((cs)
                           (begin
                             (unless (identifier? #'cs)
                               (syntax-violation 'sumtree-walk-range
                                                 "#:child summary binder must be an identifier"
                                                 stx #'cs))
                             #'((cs (vector-ref sums i)))))
                          ((cs last?)
                           (begin
                             (unless (and (identifier? #'cs) (identifier? #'last?))
                               (syntax-violation 'sumtree-walk-range
                                                 "#:child binders must be identifiers"
                                                 stx child-spec))
                             #'((cs (vector-ref sums i))
                                (last? (= i (- n 1))))))
                          (_
                           (syntax-violation 'sumtree-walk-range
                                             "#:child expects (cs) or (cs last?)"
                                             stx child-spec))))
                       (leaf-expr
                        (syntax-case leaf-spec ()
                          (() #`(begin #,@leaf-body))
                          ((item)
                           (begin
                             (unless (identifier? #'item)
                               (syntax-violation 'sumtree-walk-range
                                                 "#:leaf binder must be an identifier"
                                                 stx #'item))
                             #`(let ((item (vector-ref ch i)))
                                 #,@leaf-body)))
                          (_
                           (syntax-violation 'sumtree-walk-range
                                             "#:leaf expects () or (item)"
                                             stx leaf-spec))))
                       (step-call #`(loop (+ i 1) #,@adv-exprs))
                       (step-branch
                        (if (null? adv-binds)
                            step-call
                            #`(let* #,adv-binds #,step-call)))
                       (visit-and-step
                        #`(begin
                            (when #,visit-test
                              (if (= h 1)
                                  #,leaf-expr
                                  (walk (vector-ref ch i) #,@acc-vars)))
                            #,step-branch))
                       (body-with-let
                        (if (null? let-binds)
                            visit-and-step
                            #`(let* #,let-binds #,visit-and-step))))
                  #`(let ((t tree-expr))
                      (assert-sumtree 'sumtree-walk-range t)
                      (let ((root (%sumtree-root t)))
                        (when root
                          (let walk ((node root) #,@walk-binds)
                            (let* ((h (node-height node))
                                   (ch (node-children node))
                                   (sums (node-child-summaries node))
                                   (n (vector-length ch)))
                              (let loop ((i 0) #,@loop-binds)
                                (when (and (< i n) #,while-test)
                                  (let #,child-binds
                                    #,body-with-let)))))))))))
             ((kw . more)
              (let ((k (syntax->datum #'kw)))
                (cond
                 ((eq? k #:while)
                  (syntax-case #'more ()
                    ((wt . tl)
                     (parse #'tl #'wt child-spec let-binds visit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-walk-range "malformed #:while clause" stx))))
                 ((eq? k #:child)
                  (syntax-case #'more ()
                    ((spec . tl)
                     (parse #'tl while-test #'spec let-binds visit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-walk-range "malformed #:child clause" stx))))
                 ((eq? k #:let)
                  (syntax-case #'more ()
                    ((((lv le) ...) . tl)
                     (parse #'tl while-test child-spec #'((lv le) ...) visit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-walk-range "malformed #:let clause" stx))))
                 ((eq? k #:visit?)
                  (syntax-case #'more ()
                    ((vt . tl)
                     (parse #'tl while-test child-spec let-binds #'vt
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-walk-range "malformed #:visit? clause" stx))))
                 ((eq? k #:advance-let)
                  (syntax-case #'more ()
                    ((((av ae) ...) . tl)
                     (parse #'tl while-test child-spec let-binds visit-test
                            #'((av ae) ...) adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-walk-range "malformed #:advance-let clause" stx))))
                 ((eq? k #:advance)
                  (syntax-case #'more ()
                    (((ae ...) . tl)
                     (parse #'tl while-test child-spec let-binds visit-test
                            adv-binds #'(ae ...) leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-walk-range "malformed #:advance clause" stx))))
                 ((eq? k #:leaf)
                  (syntax-case #'more ()
                    ((lspec b1 b ...)
                     (parse #'() while-test child-spec let-binds visit-test
                            adv-binds adv-exprs #'lspec #'(b1 b ...)))
                    (_ (syntax-violation 'sumtree-walk-range "malformed #:leaf clause" stx))))
                 (else
                  (syntax-violation 'sumtree-walk-range "unknown clause keyword" stx #'kw))))))))))))

(define-syntax sumtree-replace-at
  (lambda (stx)
    (syntax-case stx ()
      ((_ tree-expr ((acc-var init-expr) ...) clause ...)
       (let ((acc-vars #'(acc-var ...))
             (init-exprs #'(init-expr ...)))
         (for-each (lambda (v)
                     (unless (identifier? v)
                       (syntax-violation 'sumtree-replace-at
                                         "accumulator must be an identifier"
                                         stx v)))
                   acc-vars)
         (let parse ((rest #'(clause ...))
                     (idx-var #f)
                     (child-spec #f)
                     (let-binds #'())
                     (hit-test #f)
                     (adv-binds #'())
                     (adv-exprs #f)
                     (leaf-spec #f)
                     (leaf-body #f))
           (syntax-case rest ()
             (()
              (begin
                (unless child-spec
                  (syntax-violation 'sumtree-replace-at "missing #:child clause" stx))
                (unless hit-test
                  (syntax-violation 'sumtree-replace-at "missing #:hit? clause" stx))
                (unless adv-exprs
                  (syntax-violation 'sumtree-replace-at "missing #:advance clause" stx))
                (unless leaf-body
                  (syntax-violation 'sumtree-replace-at "missing #:leaf clause" stx))
                (unless (= (length adv-exprs) (length acc-vars))
                  (syntax-violation 'sumtree-replace-at
                                    "#:advance expression count must match accumulator count"
                                    stx))
                (let* ((acc-tmps (generate-temporaries acc-vars))
                       (idx-tmps (if idx-var (generate-temporaries (list idx-var)) '()))
                       (descend-binds
                        (append (map (lambda (tmp init) #`(#,tmp #,init))
                                     acc-tmps init-exprs)
                                (if idx-var
                                    (list #`(#,(car idx-tmps) 0))
                                    '())))
                       (loop-binds
                        (append (map (lambda (v tmp) #`(#,v #,tmp))
                                     acc-vars acc-tmps)
                                (if idx-var
                                    (list #`(#,idx-var #,(car idx-tmps)))
                                    '())))
                       (descend-args
                        (if idx-var
                            (append acc-vars (list idx-var))
                            acc-vars))
                       (loop-next-args
                        (if idx-var
                            (append adv-exprs
                                    (list #`(+ #,idx-var
                                               (if (= h 1)
                                                   1
                                                   (node-count (vector-ref ch i))))))
                            adv-exprs))
                       (child-binds
                        (syntax-case child-spec ()
                          ((cs)
                           (begin
                             (unless (identifier? #'cs)
                               (syntax-violation 'sumtree-replace-at
                                                 "#:child summary binder must be an identifier"
                                                 stx #'cs))
                             #'((cs (vector-ref sums i)))))
                          ((cs last?)
                           (begin
                             (unless (and (identifier? #'cs) (identifier? #'last?))
                               (syntax-violation 'sumtree-replace-at
                                                 "#:child binders must be identifiers"
                                                 stx child-spec))
                             #'((cs (vector-ref sums i))
                                (last? (= i (- n 1))))))
                          (_
                           (syntax-violation 'sumtree-replace-at
                                             "#:child expects (cs) or (cs last?)"
                                             stx child-spec))))
                       (leaf-expr
                        (syntax-case leaf-spec ()
                          (() #`(begin #,@leaf-body))
                          ((item)
                           (begin
                             (unless (identifier? #'item)
                               (syntax-violation 'sumtree-replace-at
                                                 "#:leaf binder must be an identifier"
                                                 stx #'item))
                             #`(let ((item (vector-ref ch i)))
                                 #,@leaf-body)))
                          (_
                           (syntax-violation 'sumtree-replace-at
                                             "#:leaf expects () or (item)"
                                             stx leaf-spec))))
                       (hit-branch
                        #`(if (= h 1)
                              (call-with-values
                                (lambda () #,leaf-expr)
                                (lambda (r1 r2)
                                  (finish-leaf-replace spec total-items ch sums i r1 r2)))
                              (call-with-values
                                (lambda () (descend (vector-ref ch i) #,@descend-args))
                                (lambda (n1 n2)
                                  (finish-internal-replace spec h ch i n1 n2)))))
                       (miss-call #`(loop (+ i 1) #,@loop-next-args))
                       (miss-branch
                        (if (null? adv-binds)
                            miss-call
                            #`(let* #,adv-binds #,miss-call)))
                       (decision
                        #`(if #,hit-test #,hit-branch #,miss-branch))
                       (body-with-let
                        (if (null? let-binds)
                            decision
                            #`(let* #,let-binds #,decision))))
                  #`(let ((t tree-expr))
                      (assert-sumtree 'sumtree-replace-at t)
                      (let ((spec (sumtree-spec t))
                            (root (%sumtree-root t)))
                        (and root
                             (let ((total-items (node-count root)))
                               (call-with-values
                                 (lambda ()
                                   (let descend ((node root) #,@descend-binds)
                                     (let* ((h (node-height node))
                                            (ch (node-children node))
                                            (sums (node-child-summaries node))
                                            (n (vector-length ch)))
                                       (let loop ((i 0) #,@loop-binds)
                                         (if (>= i n)
                                             (values #f #f)
                                             (let #,child-binds
                                               #,body-with-let))))))
                                 (lambda (n1 n2)
                                   (finish-root-replace spec n1 n2))))))))))
             ((kw . more)
              (let ((k (syntax->datum #'kw)))
                (cond
                 ((eq? k #:index)
                  (syntax-case #'more ()
                    ((v . tl)
                     (begin
                       (unless (identifier? #'v)
                         (syntax-violation 'sumtree-replace-at "#:index expects an identifier" stx #'v))
                       (parse #'tl #'v child-spec let-binds hit-test
                              adv-binds adv-exprs leaf-spec leaf-body)))
                    (_ (syntax-violation 'sumtree-replace-at "malformed #:index clause" stx))))
                 ((eq? k #:child)
                  (syntax-case #'more ()
                    ((spec . tl)
                     (parse #'tl idx-var #'spec let-binds hit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-replace-at "malformed #:child clause" stx))))
                 ((eq? k #:let)
                  (syntax-case #'more ()
                    ((((lv le) ...) . tl)
                     (parse #'tl idx-var child-spec #'((lv le) ...) hit-test
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-replace-at "malformed #:let clause" stx))))
                 ((eq? k #:hit?)
                  (syntax-case #'more ()
                    ((ht . tl)
                     (parse #'tl idx-var child-spec let-binds #'ht
                            adv-binds adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-replace-at "malformed #:hit? clause" stx))))
                 ((eq? k #:advance-let)
                  (syntax-case #'more ()
                    ((((av ae) ...) . tl)
                     (parse #'tl idx-var child-spec let-binds hit-test
                            #'((av ae) ...) adv-exprs leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-replace-at "malformed #:advance-let clause" stx))))
                 ((eq? k #:advance)
                  (syntax-case #'more ()
                    (((ae ...) . tl)
                     (parse #'tl idx-var child-spec let-binds hit-test
                            adv-binds #'(ae ...) leaf-spec leaf-body))
                    (_ (syntax-violation 'sumtree-replace-at "malformed #:advance clause" stx))))
                 ((eq? k #:leaf)
                  (syntax-case #'more ()
                    ((lspec b1 b ...)
                     (parse #'() idx-var child-spec let-binds hit-test
                            adv-binds adv-exprs #'lspec #'(b1 b ...)))
                    (_ (syntax-violation 'sumtree-replace-at "malformed #:leaf clause" stx))))
                 (else
                  (syntax-violation 'sumtree-replace-at "unknown clause keyword" stx #'kw))))))))))))

(define (join-sibling-slice spec h ch sums lo hi)
  ;; Join ch[lo .. hi) inside an existing node of height H into a valid
  ;; balanced non-underflowing <sumtree-node> (or #f when lo >= hi).
  (let ((cnt (- hi lo)))
    (cond
     ((<= cnt 0) #f)
     ((= h 1)
      (make-leaf-node/summaries spec (vec-slice ch lo hi) (vec-slice sums lo hi)))
     ((= cnt 1)
      (vector-ref ch lo))
     ((>= cnt (effective-sumtree-base spec))
      (make-internal-node spec h (vec-slice ch lo hi)))
     (else
      (let jloop ((k (+ lo 1)) (acc-n (vector-ref ch lo)))
        (if (>= k hi)
            acc-n
            (jloop (+ k 1) (join-nodes-raw spec acc-n (vector-ref ch k)))))))))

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
         (empty-s (sumtree-spec-empty-summary spec)))
    (sumtree-descend tree
      ((acc empty-s))
      #:index ib
      #:empty (values #f 0 empty-s)
      #:exhausted (values #f ib acc)
      #:child (cs)
      #:let ((next-acc (add acc cs)))
      #:hit? (pred next-acc)
      #:advance (next-acc)
      #:leaf (item)
      (values item ib acc))))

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
                        (let* ((left-sibs (join-sibling-slice spec h ch sums 0 i))
                               (l-root (join-nodes spec left-sibs (%sumtree-root sub-l)))
                               (right-sibs (join-sibling-slice spec h ch sums (+ i 1) n))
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
         (empty-s (sumtree-spec-empty-summary spec)))
    (sumtree-walk-range tree
      ((acc empty-s))
      #:while (not (end-pred acc))
      #:child (cs)
      #:let ((next-acc (add acc cs)))
      #:visit? (start-pred next-acc)
      #:advance (next-acc)
      #:leaf (item)
      (proc item acc))))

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
         (base (effective-sumtree-base spec))
         (max-ch (* 2 base))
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
                  (unless (and (>= n 1) (<= n max-ch))
                    (error "sumtree invariant: root leaf out of bounds" n max-ch))
                  (unless (and (>= n 2) (<= n max-ch))
                    (error "sumtree invariant: root internal out of bounds" n max-ch)))
              (unless (and (>= n base) (<= n max-ch))
                (error "sumtree invariant: non-root node out of bounds" h n base max-ch)))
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

;;; ============================================================================
;;; Stateful Cursor, Forward Seek & Subtree-Reusing Slice/Suffix (R2)
;;; ============================================================================

(define-once %cursor-default-sentinel (list 'default))

(define-hot-record-type <sumtree-cursor>
  (%make-sumtree-cursor tree empty-acc add-acc height total-items
                        nodes indices prefixes state item-idx end-total)
  sumtree-cursor?
  (tree        sumtree-cursor-tree)
  (empty-acc   %cursor-empty-acc)
  (add-acc     %cursor-add-acc)
  (height      %cursor-height)
  (total-items %cursor-total-items)
  (nodes       %cursor-nodes)
  (indices     %cursor-indices)
  (prefixes    %cursor-prefixes)
  (state       %cursor-state     %set-cursor-state!)
  (item-idx    %cursor-item-idx  %set-cursor-item-idx!)
  (end-total   %cursor-end-total))

(set-record-type-printer!
 <sumtree-cursor>
 (lambda (c port)
   (format port "#<sumtree-cursor ~a ~a/~a>"
           (%cursor-state c)
           (sumtree-cursor-index c)
           (%cursor-total-items c))))

(define (assert-sumtree-cursor who c)
  (unless (sumtree-cursor? c)
    (raise-assertion-error who (format #f "expected sumtree-cursor, got ~s" c))))

(define (cursor-fold-prefix add-acc base sums end-k)
  (let loop ((k 0) (p base))
    (if (>= k end-k)
        p
        (loop (+ k 1) (add-acc p (vector-ref sums k))))))

(define* (make-sumtree-cursor tree #:key (at 'start)
                              (empty-acc %cursor-default-sentinel)
                              (add-acc #f))
  "Create a stateful `<sumtree-cursor>' over immutable TREE.
Optional `#:at' may be `'start' (default, item 0 or `'at-end' if empty),
`'end' (`'at-end'), or `'before-start'. Optional `#:empty-acc' and `#:add-acc'
project child summaries into a custom dimension accumulator (e.g. fixnum bytes)."
  (assert-sumtree 'make-sumtree-cursor tree)
  (unless (memq at '(start end before-start))
    (raise-assertion-error 'make-sumtree-cursor
                           (format #f "at must be 'start, 'end, or 'before-start, got ~s" at)))
  (when (and add-acc (not (procedure? add-acc)))
    (raise-assertion-error 'make-sumtree-cursor
                           (format #f "add-acc must be #f or procedure, got ~s" add-acc)))
  (let* ((spec (sumtree-spec tree))
         (default-acc? (and (eq? empty-acc %cursor-default-sentinel) (not add-acc)))
         (e-acc (if (eq? empty-acc %cursor-default-sentinel)
                    (sumtree-spec-empty-summary spec)
                    empty-acc))
         (a-fn (or add-acc (sumtree-spec-add-summary spec)))
         (root (%sumtree-root tree))
         (h (if root (node-height root) 0))
         (total (if root (node-count root) 0))
         (end-tot (if (not root)
                      e-acc
                      (if default-acc?
                          (node-summary root)
                          (a-fn e-acc (node-summary root)))))
         (c (%make-sumtree-cursor tree e-acc a-fn h total
                                  (make-vector h #f)
                                  (make-vector h 0)
                                  (make-vector h e-acc)
                                  'at-end total end-tot)))
    (sumtree-cursor-reset! c at)
    c))

(define (sumtree-cursor-copy c)
  "Return an independent shallow copy of `<sumtree-cursor>' C in O(height)."
  (assert-sumtree-cursor 'sumtree-cursor-copy c)
  (%make-sumtree-cursor (sumtree-cursor-tree c)
                        (%cursor-empty-acc c)
                        (%cursor-add-acc c)
                        (%cursor-height c)
                        (%cursor-total-items c)
                        (vector-copy (%cursor-nodes c))
                        (vector-copy (%cursor-indices c))
                        (vector-copy (%cursor-prefixes c))
                        (%cursor-state c)
                        (%cursor-item-idx c)
                        (%cursor-end-total c)))

(define (sumtree-cursor-valid? c)
  (assert-sumtree-cursor 'sumtree-cursor-valid? c)
  (eq? (%cursor-state c) 'positioned))

(define (sumtree-cursor-at-end? c)
  (assert-sumtree-cursor 'sumtree-cursor-at-end? c)
  (eq? (%cursor-state c) 'at-end))

(define (sumtree-cursor-before-start? c)
  (assert-sumtree-cursor 'sumtree-cursor-before-start? c)
  (eq? (%cursor-state c) 'before-start))

(define (sumtree-cursor-index c)
  (assert-sumtree-cursor 'sumtree-cursor-index c)
  (let ((st (%cursor-state c)))
    (cond
     ((eq? st 'positioned) (%cursor-item-idx c))
     ((eq? st 'before-start) -1)
     (else (%cursor-total-items c)))))

(define (sumtree-cursor-item c)
  (assert-sumtree-cursor 'sumtree-cursor-item c)
  (if (eq? (%cursor-state c) 'positioned)
      (let* ((d (- (%cursor-height c) 1))
             (leaf (vector-ref (%cursor-nodes c) d))
             (idx (vector-ref (%cursor-indices c) d)))
        (vector-ref (node-children leaf) idx))
      #f))

(define (sumtree-cursor-item-summary c)
  (assert-sumtree-cursor 'sumtree-cursor-item-summary c)
  (if (eq? (%cursor-state c) 'positioned)
      (let* ((d (- (%cursor-height c) 1))
             (leaf (vector-ref (%cursor-nodes c) d))
             (idx (vector-ref (%cursor-indices c) d)))
        (vector-ref (node-child-summaries leaf) idx))
      #f))

(define (sumtree-cursor-prefix c)
  "Return accumulated summary strictly before cursor C's current position."
  (assert-sumtree-cursor 'sumtree-cursor-prefix c)
  (let ((st (%cursor-state c)))
    (cond
     ((eq? st 'positioned)
      (vector-ref (%cursor-prefixes c) (- (%cursor-height c) 1)))
     ((eq? st 'before-start) (%cursor-empty-acc c))
     (else (%cursor-end-total c)))))

(define (sumtree-cursor-end-summary c)
  "Return accumulated summary including C's current item when positioned."
  (assert-sumtree-cursor 'sumtree-cursor-end-summary c)
  (let ((st (%cursor-state c)))
    (cond
     ((eq? st 'positioned)
      (let* ((d (- (%cursor-height c) 1))
             (leaf (vector-ref (%cursor-nodes c) d))
             (idx (vector-ref (%cursor-indices c) d))
             (pref (vector-ref (%cursor-prefixes c) d))
             (cs (vector-ref (node-child-summaries leaf) idx)))
        ((%cursor-add-acc c) pref cs)))
     ((eq? st 'before-start) (%cursor-empty-acc c))
     (else (%cursor-end-total c)))))

(define* (sumtree-cursor-reset! c #:optional (at 'start))
  "Reset cursor C to `'start' (default), `'end', or `'before-start'. Returns
current item or `#f'."
  (assert-sumtree-cursor 'sumtree-cursor-reset! c)
  (cond
   ((eq? at 'before-start)
    (%set-cursor-state! c 'before-start)
    (%set-cursor-item-idx! c -1)
    #f)
   ((eq? at 'end)
    (%set-cursor-state! c 'at-end)
    (%set-cursor-item-idx! c (%cursor-total-items c))
    #f)
   ((eq? at 'start)
    (let ((h (%cursor-height c)))
      (if (= h 0)
          (begin
            (%set-cursor-state! c 'at-end)
            (%set-cursor-item-idx! c 0)
            #f)
          (let ((nodes (%cursor-nodes c))
                (indices (%cursor-indices c))
                (prefixes (%cursor-prefixes c))
                (e-acc (%cursor-empty-acc c)))
            (let descend ((d 0) (nd (%sumtree-root (sumtree-cursor-tree c))))
              (vector-set! nodes d nd)
              (vector-set! indices d 0)
              (vector-set! prefixes d e-acc)
              (when (< (+ d 1) h)
                (descend (+ d 1) (vector-ref (node-children nd) 0))))
            (%set-cursor-state! c 'positioned)
            (%set-cursor-item-idx! c 0)
            (let ((leaf (vector-ref nodes (- h 1))))
              (vector-ref (node-children leaf) 0))))))
   (else
    (raise-assertion-error 'sumtree-cursor-reset!
                           (format #f "at must be 'start, 'end, or 'before-start, got ~s" at)))))

(define (sumtree-cursor-next! c)
  "Advance cursor C to the next item in O(1) amortized time. Returns the new
item, or `#f' upon reaching `'at-end'."
  (assert-sumtree-cursor 'sumtree-cursor-next! c)
  (let ((st (%cursor-state c)))
    (cond
     ((eq? st 'at-end) #f)
     ((eq? st 'before-start) (sumtree-cursor-reset! c 'start))
     (else
      (let ((h (%cursor-height c))
            (nodes (%cursor-nodes c))
            (indices (%cursor-indices c))
            (prefixes (%cursor-prefixes c))
            (add-acc (%cursor-add-acc c)))
        (let climb ((d (- h 1)))
          (if (< d 0)
              (begin
                (%set-cursor-state! c 'at-end)
                (%set-cursor-item-idx! c (%cursor-total-items c))
                #f)
              (let* ((nd (vector-ref nodes d))
                     (i (vector-ref indices d))
                     (ch (node-children nd))
                     (next-i (+ i 1)))
                (if (< next-i (vector-length ch))
                    (let* ((sums (node-child-summaries nd))
                           (new-pref (add-acc (vector-ref prefixes d) (vector-ref sums i))))
                      (vector-set! indices d next-i)
                      (vector-set! prefixes d new-pref)
                      (let descend ((dd (+ d 1)) (parent-ch ch) (parent-i next-i))
                        (when (< dd h)
                          (let ((child-nd (vector-ref parent-ch parent-i)))
                            (vector-set! nodes dd child-nd)
                            (vector-set! indices dd 0)
                            (vector-set! prefixes dd new-pref)
                            (descend (+ dd 1) (node-children child-nd) 0))))
                      (%set-cursor-item-idx! c (+ (%cursor-item-idx c) 1))
                      (let* ((ld (- h 1))
                             (leaf (vector-ref nodes ld)))
                        (vector-ref (node-children leaf) (vector-ref indices ld))))
                    (climb (- d 1)))))))))))

(define (sumtree-cursor-prev! c)
  "Step cursor C backward to the previous item in O(1) amortized time without
requiring an invertible summary monoid. Returns the new item or `#f' at `'before-start'."
  (assert-sumtree-cursor 'sumtree-cursor-prev! c)
  (let ((st (%cursor-state c)))
    (cond
     ((eq? st 'before-start) #f)
     ((eq? st 'at-end)
      (let ((h (%cursor-height c)))
        (if (= h 0)
            (begin
              (%set-cursor-state! c 'before-start)
              (%set-cursor-item-idx! c -1)
              #f)
            (let ((nodes (%cursor-nodes c))
                  (indices (%cursor-indices c))
                  (prefixes (%cursor-prefixes c))
                  (e-acc (%cursor-empty-acc c))
                  (add-acc (%cursor-add-acc c)))
              (let descend ((d 0) (nd (%sumtree-root (sumtree-cursor-tree c))) (base-p e-acc))
                (let* ((ch (node-children nd))
                       (sums (node-child-summaries nd))
                       (last-i (- (vector-length ch) 1))
                       (p (cursor-fold-prefix add-acc base-p sums last-i)))
                  (vector-set! nodes d nd)
                  (vector-set! indices d last-i)
                  (vector-set! prefixes d p)
                  (when (< (+ d 1) h)
                    (descend (+ d 1) (vector-ref ch last-i) p))))
              (%set-cursor-state! c 'positioned)
              (%set-cursor-item-idx! c (- (%cursor-total-items c) 1))
              (let* ((ld (- h 1))
                     (leaf (vector-ref nodes ld)))
                (vector-ref (node-children leaf) (vector-ref indices ld)))))))
     (else
      (let ((h (%cursor-height c))
            (nodes (%cursor-nodes c))
            (indices (%cursor-indices c))
            (prefixes (%cursor-prefixes c))
            (e-acc (%cursor-empty-acc c))
            (add-acc (%cursor-add-acc c)))
        (let climb ((d (- h 1)))
          (if (< d 0)
              (begin
                (%set-cursor-state! c 'before-start)
                (%set-cursor-item-idx! c -1)
                #f)
              (let ((i (vector-ref indices d)))
                (if (> i 0)
                    (let* ((nd (vector-ref nodes d))
                           (ch (node-children nd))
                           (sums (node-child-summaries nd))
                           (new-i (- i 1))
                           (base-p (if (= d 0) e-acc (vector-ref prefixes (- d 1))))
                           (p (cursor-fold-prefix add-acc base-p sums new-i)))
                      (vector-set! indices d new-i)
                      (vector-set! prefixes d p)
                      (let descend ((dd (+ d 1)) (parent-ch ch) (parent-i new-i) (bp p))
                        (when (< dd h)
                          (let* ((child-nd (vector-ref parent-ch parent-i))
                                 (c-ch (node-children child-nd))
                                 (c-sums (node-child-summaries child-nd))
                                 (last-k (- (vector-length c-ch) 1))
                                 (cp (cursor-fold-prefix add-acc bp c-sums last-k)))
                            (vector-set! nodes dd child-nd)
                            (vector-set! indices dd last-k)
                            (vector-set! prefixes dd cp)
                            (descend (+ dd 1) c-ch last-k cp))))
                      (%set-cursor-item-idx! c (- (%cursor-item-idx c) 1))
                      (let* ((ld (- h 1))
                             (leaf (vector-ref nodes ld)))
                        (vector-ref (node-children leaf) (vector-ref indices ld))))
                    (climb (- d 1)))))))))))

(define (cursor-descend-matching! c start-d start-nd start-acc start-idx pred)
  ;; Descend from depth START-D down to leaf h-1 locating the first child where
  ;; `(pred (add-acc acc cs))' holds. Returns item or #f (positioning 'at-end).
  (let ((h (%cursor-height c))
        (nodes (%cursor-nodes c))
        (indices (%cursor-indices c))
        (prefixes (%cursor-prefixes c))
        (add-acc (%cursor-add-acc c)))
    (let descend ((d start-d) (nd start-nd) (acc start-acc) (ib start-idx))
      (let* ((ch (node-children nd))
             (sums (node-child-summaries nd))
             (n (vector-length ch))
             (leaf? (= d (- h 1))))
        (let loop ((i 0) (a acc) (idx ib))
          (if (>= i n)
              (begin
                (%set-cursor-state! c 'at-end)
                (%set-cursor-item-idx! c (%cursor-total-items c))
                #f)
              (let ((next-a (add-acc a (vector-ref sums i))))
                (if (pred next-a)
                    (begin
                      (vector-set! nodes d nd)
                      (vector-set! indices d i)
                      (vector-set! prefixes d a)
                      (if leaf?
                          (begin
                            (%set-cursor-state! c 'positioned)
                            (%set-cursor-item-idx! c idx)
                            (vector-ref ch i))
                          (descend (+ d 1) (vector-ref ch i) a idx)))
                    (loop (+ i 1)
                          next-a
                          (+ idx (if leaf? 1 (node-count (vector-ref ch i)))))))))))))

(define (sumtree-cursor-seek! c pred)
  "Seek cursor C from the root in O(log N) to the first item where
`(pred acc-after-item)' holds. Returns the item, or `#f' at `'at-end'."
  (assert-sumtree-cursor 'sumtree-cursor-seek! c)
  (unless (procedure? pred)
    (raise-assertion-error 'sumtree-cursor-seek!
                           (format #f "expected predicate procedure, got ~s" pred)))
  (let ((root (%sumtree-root (sumtree-cursor-tree c))))
    (if (not root)
        (begin
          (%set-cursor-state! c 'at-end)
          (%set-cursor-item-idx! c 0)
          #f)
        (cursor-descend-matching! c 0 root (%cursor-empty-acc c) 0 pred))))

(define (sumtree-cursor-seek-forward! c pred)
  "Monotonically seek cursor C forward in O(log distance) to the first item at
or after C's current position where `(pred acc-after-item)' holds. Returns the
item, or `#f' at `'at-end'."
  (assert-sumtree-cursor 'sumtree-cursor-seek-forward! c)
  (unless (procedure? pred)
    (raise-assertion-error 'sumtree-cursor-seek-forward!
                           (format #f "expected predicate procedure, got ~s" pred)))
  (when (eq? (%cursor-state c) 'before-start)
    (sumtree-cursor-reset! c 'start))
  (if (eq? (%cursor-state c) 'at-end)
      #f
      (let* ((h (%cursor-height c))
             (nodes (%cursor-nodes c))
             (indices (%cursor-indices c))
             (prefixes (%cursor-prefixes c))
             (add-acc (%cursor-add-acc c))
             (ld (- h 1))
             (leaf (vector-ref nodes ld))
             (li (vector-ref indices ld))
             (cur-end (add-acc (vector-ref prefixes ld)
                               (vector-ref (node-child-summaries leaf) li))))
        (if (pred cur-end)
            (vector-ref (node-children leaf) li)
            (let climb ((d ld) (cur-acc cur-end) (cur-idx (+ (%cursor-item-idx c) 1)))
              (if (< d 0)
                  (begin
                    (%set-cursor-state! c 'at-end)
                    (%set-cursor-item-idx! c (%cursor-total-items c))
                    #f)
                  (let* ((nd (vector-ref nodes d))
                         (ch (node-children nd))
                         (sums (node-child-summaries nd))
                         (n (vector-length ch))
                         (leaf? (= d ld)))
                    (let sib ((j (+ (vector-ref indices d) 1)) (a cur-acc) (idx cur-idx))
                      (if (>= j n)
                          (climb (- d 1) a idx)
                          (let ((next-a (add-acc a (vector-ref sums j))))
                            (if (pred next-a)
                                (begin
                                  (vector-set! indices d j)
                                  (vector-set! prefixes d a)
                                  (if leaf?
                                      (begin
                                        (%set-cursor-state! c 'positioned)
                                        (%set-cursor-item-idx! c idx)
                                        (vector-ref ch j))
                                      (cursor-descend-matching! c (+ d 1) (vector-ref ch j)
                                                                a idx pred)))
                                (sib (+ j 1)
                                     next-a
                                     (+ idx (if leaf? 1 (node-count (vector-ref ch j))))))))))))))))

(define (sumtree-cursor-slice! c pred)
  "Advance cursor C forward to the first item where `(pred acc-after-item)' holds
(or `'at-end'), returning an invariant-valid `<sumtree>' containing all items in
`[old-pos, new-pos)' while reusing whole bypassed subtrees in O(log distance)."
  (assert-sumtree-cursor 'sumtree-cursor-slice! c)
  (unless (procedure? pred)
    (raise-assertion-error 'sumtree-cursor-slice!
                           (format #f "expected predicate procedure, got ~s" pred)))
  (let* ((tree (sumtree-cursor-tree c))
         (spec (sumtree-spec tree)))
    (when (eq? (%cursor-state c) 'before-start)
      (sumtree-cursor-reset! c 'start))
    (if (eq? (%cursor-state c) 'at-end)
        (%make-sumtree spec #f)
        (let* ((h (%cursor-height c))
               (nodes (%cursor-nodes c))
               (indices (%cursor-indices c))
               (prefixes (%cursor-prefixes c))
               (add-acc (%cursor-add-acc c))
               (ld (- h 1))
               (leaf (vector-ref nodes ld))
               (li (vector-ref indices ld))
               (cur-end (add-acc (vector-ref prefixes ld)
                                 (vector-ref (node-child-summaries leaf) li))))
          (if (pred cur-end)
              (%make-sumtree spec #f)
              (let ((started-at-zero? (= (%cursor-item-idx c) 0)))
                (let climb ((d ld) (cur-acc cur-end)
                            (cur-idx (+ (%cursor-item-idx c) 1))
                            (acc-node #f))
                  (if (< d 0)
                      (begin
                        (%set-cursor-state! c 'at-end)
                        (%set-cursor-item-idx! c (%cursor-total-items c))
                        (if started-at-zero? tree (%make-sumtree spec acc-node)))
                      (let* ((nd (vector-ref nodes d))
                             (i (vector-ref indices d))
                             (ch (node-children nd))
                             (sums (node-child-summaries nd))
                             (n (vector-length ch))
                             (nh (- h d))
                             (leaf? (= d ld)))
                        (let sib ((j (+ i 1)) (a cur-acc) (idx cur-idx))
                          (if (>= j n)
                              (let* ((lo (if leaf? i (+ i 1)))
                                     (part (join-sibling-slice spec nh ch sums lo n))
                                     (merged (join-nodes spec acc-node part)))
                                (climb (- d 1) a idx merged))
                              (let ((next-a (add-acc a (vector-ref sums j))))
                                (if (pred next-a)
                                    (if leaf?
                                        (let ((leaf-slice (join-sibling-slice spec 1 ch sums i j)))
                                          (vector-set! indices d j)
                                          (vector-set! prefixes d a)
                                          (%set-cursor-state! c 'positioned)
                                          (%set-cursor-item-idx! c idx)
                                          (%make-sumtree spec leaf-slice))
                                        (let* ((mid-part (join-sibling-slice spec nh ch sums (+ i 1) j))
                                               (base-node (join-nodes spec acc-node mid-part)))
                                          (vector-set! indices d j)
                                          (vector-set! prefixes d a)
                                          (let desc ((dd (+ d 1)) (sub-nd (vector-ref ch j))
                                                     (da a) (didx idx) (snode base-node))
                                            (let* ((dch (node-children sub-nd))
                                                   (dsums (node-child-summaries sub-nd))
                                                   (dn (vector-length dch))
                                                   (dnh (- h dd))
                                                   (dleaf? (= dd ld)))
                                              (let dlp ((k 0) (ka da) (kidx didx))
                                                (if (>= k dn)
                                                    (begin
                                                      (%set-cursor-state! c 'at-end)
                                                      (%set-cursor-item-idx! c (%cursor-total-items c))
                                                      (%make-sumtree spec (join-nodes spec snode sub-nd)))
                                                    (let ((knext (add-acc ka (vector-ref dsums k))))
                                                      (if (pred knext)
                                                          (let* ((left-part (join-sibling-slice spec dnh dch dsums 0 k))
                                                                 (snode2 (join-nodes spec snode left-part)))
                                                            (vector-set! nodes dd sub-nd)
                                                            (vector-set! indices dd k)
                                                            (vector-set! prefixes dd ka)
                                                            (if dleaf?
                                                                (begin
                                                                  (%set-cursor-state! c 'positioned)
                                                                  (%set-cursor-item-idx! c kidx)
                                                                  (%make-sumtree spec snode2))
                                                                (desc (+ dd 1) (vector-ref dch k)
                                                                      ka kidx snode2)))
                                                          (dlp (+ k 1)
                                                               knext
                                                               (+ kidx (if dleaf?
                                                                           1
                                                                           (node-count (vector-ref dch k)))))))))))))
                                    (sib (+ j 1)
                                         next-a
                                         (+ idx (if leaf? 1 (node-count (vector-ref ch j))))))))))))))))))

(define (sumtree-cursor-suffix c)
  "Return an invariant-valid `<sumtree>' containing all items from cursor C's
current position to the end of the tree in O(log N), without mutating C."
  (assert-sumtree-cursor 'sumtree-cursor-suffix c)
  (let* ((tree (sumtree-cursor-tree c))
         (spec (sumtree-spec tree))
         (st (%cursor-state c)))
    (cond
     ((eq? st 'at-end) (%make-sumtree spec #f))
     ((eq? st 'before-start) tree)
     ((= (%cursor-item-idx c) 0) tree)
     (else
      (let ((h (%cursor-height c))
            (nodes (%cursor-nodes c))
            (indices (%cursor-indices c)))
        (let climb ((d (- h 1)) (acc-node #f))
          (if (< d 0)
              (%make-sumtree spec acc-node)
              (let* ((nd (vector-ref nodes d))
                     (i (vector-ref indices d))
                     (ch (node-children nd))
                     (sums (node-child-summaries nd))
                     (n (vector-length ch))
                     (nh (- h d))
                     (lo (if (= d (- h 1)) i (+ i 1)))
                     (part (join-sibling-slice spec nh ch sums lo n)))
                (climb (- d 1) (join-nodes spec acc-node part))))))))))

;;; ============================================================================
;;; Ordered Persistent <sumtree-map> & <sumtree-set> (R3, G1, G2)
;;; ============================================================================

(define-once %map-empty-sentinel (list 'sumtree-map-empty))
(define-once %map-absent-sentinel (list 'sumtree-map-absent))

(define-hot-record-type <sumtree-map>
  (%make-sumtree-map key<? aug? empty-aug entry-aug add-aug spec tree)
  sumtree-map?
  (key<?     %map-key<?)
  (aug?      %map-aug?)
  (empty-aug %map-empty-aug)
  (entry-aug %map-entry-aug)
  (add-aug   %map-add-aug)
  (spec      %map-spec)
  (tree      %map-tree))

(set-record-type-printer!
 <sumtree-map>
 (lambda (m port)
   (let ((t (%map-tree m)))
     (format port "#<sumtree-map size=~a height=~a~a>"
             (sumtree-item-count t)
             (sumtree-height t)
             (if (%map-aug? m) " aug" "")))))

(define (assert-sumtree-map who m)
  (unless (sumtree-map? m)
    (raise-assertion-error who (format #f "expected sumtree-map, got ~s" m))))

(define (map-summary-max-key aug? s)
  (if aug? (car s) s))

(define (map-key=? key<? a b)
  (and (not (key<? a b)) (not (key<? b a))))

(define (%map-with-tree m new-tree)
  (if (eq? new-tree (%map-tree m))
      m
      (%make-sumtree-map (%map-key<? m)
                         (%map-aug? m)
                         (%map-empty-aug m)
                         (%map-entry-aug m)
                         (%map-add-aug m)
                         (%map-spec m)
                         new-tree)))

(define* (make-sumtree-map key<? #:key
                           (empty-aug %map-absent-sentinel)
                           (entry-aug #f)
                           (add-aug #f))
  "Create an empty persistent ordered `<sumtree-map>' ordered by strict total
comparator KEY<?. Optional `#:empty-aug', `#:entry-aug' `(lambda (k v) ...)',
and `#:add-aug' `(lambda (a b) ...)' attach a monoid augmentation stored alongside
each subtree's max-key for O(log N + K) interval / secondary-metric pruning."
  (unless (procedure? key<?)
    (raise-assertion-error 'make-sumtree-map
                           (format #f "key<? must be a procedure, got ~s" key<?)))
  (let ((has-empty? (not (eq? empty-aug %map-absent-sentinel)))
        (has-entry? (and entry-aug #t))
        (has-add? (and add-aug #t)))
    (if (or has-empty? has-entry? has-add?)
        (begin
          (unless (and has-empty? has-entry? has-add?)
            (raise-assertion-error
             'make-sumtree-map
             "#:empty-aug, #:entry-aug, and #:add-aug must all be provided together"))
          (unless (procedure? entry-aug)
            (raise-assertion-error 'make-sumtree-map
                                   (format #f "entry-aug must be a procedure, got ~s"
                                           entry-aug)))
          (unless (procedure? add-aug)
            (raise-assertion-error 'make-sumtree-map
                                   (format #f "add-aug must be a procedure, got ~s"
                                           add-aug)))
          (let ((spec (make-sumtree-spec
                       #:empty-summary (cons %map-empty-sentinel empty-aug)
                       #:item-summary (lambda (entry)
                                        (cons (car entry)
                                              (entry-aug (car entry) (cdr entry))))
                       #:add-summary (lambda (a b)
                                       (cond
                                        ((eq? (car a) %map-empty-sentinel) b)
                                        ((eq? (car b) %map-empty-sentinel) a)
                                        (else (cons (car b)
                                                    (add-aug (cdr a) (cdr b)))))))))
            (%make-sumtree-map key<? #t empty-aug entry-aug add-aug
                               spec (sumtree-empty spec))))
        (let ((spec (make-sumtree-spec
                     #:empty-summary %map-empty-sentinel
                     #:item-summary car
                     #:add-summary (lambda (a b)
                                     (if (eq? b %map-empty-sentinel) a b)))))
          (%make-sumtree-map key<? #f #f #f #f
                             spec (sumtree-empty spec))))))

(define (sumtree-map-empty? m)
  (assert-sumtree-map 'sumtree-map-empty? m)
  (sumtree-empty? (%map-tree m)))

(define (sumtree-map-size m)
  (assert-sumtree-map 'sumtree-map-size m)
  (sumtree-item-count (%map-tree m)))

(define (sumtree-map-key<? m)
  (assert-sumtree-map 'sumtree-map-key<? m)
  (%map-key<? m))

(define (sumtree-map-tree m)
  (assert-sumtree-map 'sumtree-map-tree m)
  (%map-tree m))

(define (sumtree-map-augmented? m)
  (assert-sumtree-map 'sumtree-map-augmented? m)
  (%map-aug? m))

(define (sumtree-map-aug-summary m)
  "Return the root augmentation summary of augmented `<sumtree-map>' M
(`empty-aug' when empty), or `#f' for a plain map."
  (assert-sumtree-map 'sumtree-map-aug-summary m)
  (if (not (%map-aug? m))
      #f
      (let ((t (%map-tree m)))
        (if (sumtree-empty? t)
            (%map-empty-aug m)
            (cdr (sumtree-summary t))))))

(define (sumtree-map-clear m)
  (assert-sumtree-map 'sumtree-map-clear m)
  (if (sumtree-empty? (%map-tree m))
      m
      (%map-with-tree m (sumtree-empty (%map-spec m)))))

(define* (sumtree-map-from-sorted-vector key<? vec #:key
                                         (empty-aug %map-absent-sentinel)
                                         (entry-aug #f)
                                         (add-aug #f))
  "Construct a `<sumtree-map>' in O(N) bottom-up from VEC of `(key . val)'
pairs strictly increasing under KEY<?. Raises `&assertion' if any element is
not a pair or keys are unsorted/duplicate."
  (let ((base (make-sumtree-map key<?
                                #:empty-aug empty-aug
                                #:entry-aug entry-aug
                                #:add-aug add-aug)))
    (unless (vector? vec)
      (raise-assertion-error 'sumtree-map-from-sorted-vector
                             (format #f "expected vector, got ~s" vec)))
    (let ((n (vector-length vec)))
      (if (= n 0)
          base
          (begin
            (let ((first (vector-ref vec 0)))
              (unless (pair? first)
                (raise-assertion-error 'sumtree-map-from-sorted-vector
                                       (format #f "expected (key . val) pair at index 0, got ~s"
                                               first)))
              (let loop ((i 1) (prev-k (car first)))
                (when (< i n)
                  (let ((el (vector-ref vec i)))
                    (unless (pair? el)
                      (raise-assertion-error 'sumtree-map-from-sorted-vector
                                             (format #f "expected (key . val) pair at index ~a, got ~s"
                                                     i el)))
                    (let ((k (car el)))
                      (unless (key<? prev-k k)
                        (raise-assertion-error
                         'sumtree-map-from-sorted-vector
                         (format #f "keys not strictly increasing at index ~a: ~s then ~s"
                                 i prev-k k)))
                      (loop (+ i 1) k))))))
            (%map-with-tree base (sumtree-from-vector (%map-spec base) vec)))))))

(define* (alist->sumtree-map key<? alist #:key
                             (empty-aug %map-absent-sentinel)
                             (entry-aug #f)
                             (add-aug #f))
  "Construct a `<sumtree-map>' in O(N log N) via stable sort + deduplication
(last-wins on duplicate keys) + O(N) bottom-up build."
  (let ((base (make-sumtree-map key<?
                                #:empty-aug empty-aug
                                #:entry-aug entry-aug
                                #:add-aug add-aug)))
    (unless (list? alist)
      (raise-assertion-error 'alist->sumtree-map
                             (format #f "expected alist, got ~s" alist)))
    (for-each (lambda (el)
                (unless (pair? el)
                  (raise-assertion-error 'alist->sumtree-map
                                         (format #f "expected (key . val) pair, got ~s" el))))
              alist)
    (if (null? alist)
        base
        (let* ((sorted (stable-sort alist (lambda (a b) (key<? (car a) (car b)))))
               ;; Deduplicate adjacent equivalent keys, keeping last occurrence.
               (dedup-rev
                (let loop ((cur (car sorted)) (rest (cdr sorted)) (acc '()) (cnt 1))
                  (if (null? rest)
                      (cons cnt (cons cur acc))
                      (let ((nxt (car rest)))
                        (if (key<? (car cur) (car nxt))
                            (loop nxt (cdr rest) (cons cur acc) (+ cnt 1))
                            (loop nxt (cdr rest) acc cnt))))))
               (cnt (car dedup-rev))
               (vec (make-vector cnt)))
          (let fill ((i (- cnt 1)) (xs (cdr dedup-rev)))
            (when (>= i 0)
              (vector-set! vec i (car xs))
              (fill (- i 1) (cdr xs))))
          (%map-with-tree base (sumtree-from-vector (%map-spec base) vec))))))

(define (sumtree-map->alist m)
  (assert-sumtree-map 'sumtree-map->alist m)
  (sumtree->list (%map-tree m)))

(define (sumtree-map->vector m)
  (assert-sumtree-map 'sumtree-map->vector m)
  (sumtree->vector (%map-tree m)))

(define (sumtree-map-keys m)
  (assert-sumtree-map 'sumtree-map-keys m)
  (reverse (sumtree-fold (lambda (entry acc) (cons (car entry) acc))
                         '()
                         (%map-tree m))))

(define (sumtree-map-values m)
  (assert-sumtree-map 'sumtree-map-values m)
  (reverse (sumtree-fold (lambda (entry acc) (cons (cdr entry) acc))
                         '()
                         (%map-tree m))))

;;; --- Point Lookup & Ordered Bounds (O(log N), zero-alloc) ---

(define (map-find-entry m key)
  (let ((key<? (%map-key<? m))
        (aug? (%map-aug? m)))
    (sumtree-descend (%map-tree m) ()
      #:empty #f
      #:exhausted #f
      #:child (cs)
      #:let ((cmax (map-summary-max-key aug? cs)))
      #:hit? (not (key<? cmax key))
      #:advance ()
      #:leaf (entry)
      (if (key<? key (car entry)) #f entry))))

(define (sumtree-map-entry m key)
  (assert-sumtree-map 'sumtree-map-entry m)
  (map-find-entry m key))

(define* (sumtree-map-ref m key #:optional (default #f))
  (assert-sumtree-map 'sumtree-map-ref m)
  (let ((entry (map-find-entry m key)))
    (if entry (cdr entry) default)))

(define (sumtree-map-contains? m key)
  (assert-sumtree-map 'sumtree-map-contains? m)
  (and (map-find-entry m key) #t))

(define (sumtree-map-min-entry m)
  (assert-sumtree-map 'sumtree-map-min-entry m)
  (sumtree-first-item (%map-tree m)))

(define (sumtree-map-max-entry m)
  (assert-sumtree-map 'sumtree-map-max-entry m)
  (sumtree-last-item (%map-tree m)))

(define (map-lower-bound-entry tree key<? aug? key)
  (sumtree-descend tree ()
    #:empty #f
    #:exhausted #f
    #:child (cs)
    #:let ((cmax (map-summary-max-key aug? cs)))
    #:hit? (not (key<? cmax key))
    #:advance ()
    #:leaf (entry)
    entry))

(define (map-upper-bound-entry tree key<? aug? key)
  (sumtree-descend tree ()
    #:empty #f
    #:exhausted #f
    #:child (cs)
    #:let ((cmax (map-summary-max-key aug? cs)))
    #:hit? (key<? key cmax)
    #:advance ()
    #:leaf (entry)
    entry))

(define (sumtree-map-lower-bound m key)
  "Return the first `(key . val)' entry with `k >= KEY', or `#f'."
  (assert-sumtree-map 'sumtree-map-lower-bound m)
  (map-lower-bound-entry (%map-tree m) (%map-key<? m) (%map-aug? m) key))

(define (sumtree-map-upper-bound m key)
  "Return the first `(key . val)' entry with `k > KEY', or `#f'."
  (assert-sumtree-map 'sumtree-map-upper-bound m)
  (map-upper-bound-entry (%map-tree m) (%map-key<? m) (%map-aug? m) key))

(define (map-find-predecessor tree key<? aug? key inclusive?)
  ;; Greatest entry with k <= key (inclusive? = #t) or k < key (#f), O(height), 0-alloc.
  (let ((root (%sumtree-root tree)))
    (and root
         (let descend ((node root) (best #f) (best-is-node? #f))
           (let* ((h (node-height node))
                  (ch (node-children node))
                  (sums (node-child-summaries node))
                  (n (vector-length ch)))
             (let loop ((i 0) (b best) (b-node? best-is-node?))
               (if (>= i n)
                   (and b (if b-node? (node-last-item b) b))
                   (let ((cmax (map-summary-max-key aug? (vector-ref sums i))))
                     (if (if inclusive?
                             (not (key<? key cmax))
                             (key<? cmax key))
                         (loop (+ i 1) (vector-ref ch i) (> h 1))
                         (if (= h 1)
                             (and b (if b-node? (node-last-item b) b))
                             (descend (vector-ref ch i) b b-node?)))))))))))

(define (sumtree-map-floor-entry m key)
  "Return the greatest `(key . val)' entry with `k <= KEY', or `#f'."
  (assert-sumtree-map 'sumtree-map-floor-entry m)
  (map-find-predecessor (%map-tree m) (%map-key<? m) (%map-aug? m) key #t))

(define (sumtree-map-prev-entry m key)
  "Return the greatest `(key . val)' entry with `k < KEY', or `#f'."
  (assert-sumtree-map 'sumtree-map-prev-entry m)
  (map-find-predecessor (%map-tree m) (%map-key<? m) (%map-aug? m) key #f))

;;; --- Point Insert, Update, Delete & Range Delete (O(log N)) ---

(define (sumtree-map-insert m key value)
  "Return a persistent `<sumtree-map>' mapping KEY to VALUE in O(log N).
Returns M unchanged (`eq?') when KEY is already mapped to an `eq?' value with
an `eq?' key."
  (assert-sumtree-map 'sumtree-map-insert m)
  (let* ((tree (%map-tree m))
         (key<? (%map-key<? m))
         (aug? (%map-aug? m))
         (root (%sumtree-root tree)))
    (cond
     ((or (not root)
          (key<? (map-summary-max-key aug? (node-summary root)) key))
      (%map-with-tree m (sumtree-push tree (cons key value))))
     (else
      (let ((new-tree
             (sumtree-replace-at tree ()
               #:child (cs)
               #:let ((cmax (map-summary-max-key aug? cs)))
               #:hit? (not (key<? cmax key))
               #:advance ()
               #:leaf (entry)
               (let ((ek (car entry)))
                 (if (key<? key ek)
                     (values (cons key value) entry)
                     (if (and (eq? ek key) (eq? (cdr entry) value))
                         (values #f #f)
                         (values (cons key value) #f)))))))
        (if new-tree (%map-with-tree m new-tree) m))))))

(define* (sumtree-map-update m key proc #:optional (default %map-absent-sentinel))
  "Update KEY in `<sumtree-map>' M in O(log N) via `(proc old-val)'.
When DEFAULT is omitted and KEY is absent, returns M unchanged (`eq?').
When DEFAULT is provided and KEY is absent, inserts `(cons key (proc default))'."
  (assert-sumtree-map 'sumtree-map-update m)
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-map-update
                           (format #f "expected procedure, got ~s" proc)))
  (let* ((tree (%map-tree m))
         (key<? (%map-key<? m))
         (aug? (%map-aug? m))
         (root (%sumtree-root tree))
         (has-default? (not (eq? default %map-absent-sentinel))))
    (cond
     ((or (not root)
          (key<? (map-summary-max-key aug? (node-summary root)) key))
      (if has-default?
          (%map-with-tree m (sumtree-push tree (cons key (proc default))))
          m))
     (else
      (let ((new-tree
             (sumtree-replace-at tree ()
               #:child (cs)
               #:let ((cmax (map-summary-max-key aug? cs)))
               #:hit? (not (key<? cmax key))
               #:advance ()
               #:leaf (entry)
               (let ((ek (car entry)))
                 (if (key<? key ek)
                     (if has-default?
                         (values (cons key (proc default)) entry)
                         (values #f #f))
                     (let* ((old-val (cdr entry))
                            (new-val (proc old-val)))
                       (if (and (eq? ek key) (eq? new-val old-val))
                           (values #f #f)
                           (values (cons key new-val) #f))))))))
        (if new-tree (%map-with-tree m new-tree) m))))))

(define (map-split-at-key tree key<? aug? key inclusive-right?)
  ;; Split TREE in O(log N) without invoking add-aug.
  ;; inclusive-right? = #t -> left: k < key,  right: k >= key
  ;; inclusive-right? = #f -> left: k <= key, right: k > key
  ;; Returns (values left-node-or-#f right-node-or-#f).
  (let ((spec (sumtree-spec tree))
        (root (%sumtree-root tree)))
    (if (not root)
        (values #f #f)
        (let descend ((node root))
          (let* ((h (node-height node))
                 (ch (node-children node))
                 (sums (node-child-summaries node))
                 (n (vector-length ch)))
            (let loop ((i 0))
              (cond
               ((>= i n)
                (values node #f))
               ((let ((cmax (map-summary-max-key aug? (vector-ref sums i))))
                  (if inclusive-right?
                      (not (key<? cmax key))
                      (key<? key cmax)))
                (if (= h 1)
                    (values (and (> i 0)
                                 (make-leaf-node/summaries
                                  spec
                                  (vec-slice ch 0 i)
                                  (vec-slice sums 0 i)))
                            (make-leaf-node/summaries
                             spec
                             (vec-slice ch i n)
                             (vec-slice sums i n)))
                    (call-with-values (lambda () (descend (vector-ref ch i)))
                      (lambda (sub-l sub-r)
                        (let* ((left-sibs (join-sibling-slice spec h ch sums 0 i))
                               (l-root (join-nodes-raw spec left-sibs sub-l))
                               (right-sibs (join-sibling-slice spec h ch sums (+ i 1) n))
                               (r-root (join-nodes-raw spec sub-r right-sibs)))
                          (values l-root r-root))))))
               (else
                (loop (+ i 1))))))))))

(define (sumtree-map-delete m key)
  "Delete KEY from `<sumtree-map>' M in O(log N). Returns M unchanged (`eq?')
when KEY is absent."
  (assert-sumtree-map 'sumtree-map-delete m)
  (if (not (map-find-entry m key))
      m
      (let ((spec (%map-spec m))
            (tree (%map-tree m))
            (key<? (%map-key<? m))
            (aug? (%map-aug? m)))
        (call-with-values (lambda () (map-split-at-key tree key<? aug? key #t))
          (lambda (left-node right-node)
            (let ((rest-right (node-drop-first-item spec right-node)))
              (%map-with-tree m (%make-sumtree spec (join-nodes-raw spec left-node rest-right)))))))))

(define* (sumtree-map-delete-range m start-key end-key #:key
                                   (start-inclusive? #t)
                                   (end-inclusive? #f))
  "Delete all entries in `<sumtree-map>' M whose keys fall in the interval
bounded by START-KEY (`#f' for unbounded below) and END-KEY (`#f' for unbounded
above) in O(log N). Returns M unchanged (`eq?') when no entries match."
  (assert-sumtree-map 'sumtree-map-delete-range m)
  (let* ((tree (%map-tree m))
         (spec (%map-spec m))
         (key<? (%map-key<? m))
         (aug? (%map-aug? m)))
    (cond
     ((sumtree-empty? tree) m)
     ((and (not start-key) (not end-key))
      (sumtree-map-clear m))
     ((and start-key end-key
           (or (key<? end-key start-key)
               (and (not (key<? start-key end-key))
                    (not (and start-inclusive? end-inclusive?)))))
      m)
     ((not start-key)
      (let* ((first-entry (sumtree-first-item tree))
             (fk (car first-entry)))
        (if (if end-inclusive?
                (key<? end-key fk)
                (not (key<? fk end-key)))
            m
            (call-with-values
              (lambda () (map-split-at-key tree key<? aug? end-key (not end-inclusive?)))
              (lambda (_del right-node)
                (%map-with-tree m (%make-sumtree spec right-node)))))))
     ((not end-key)
      (let ((first-in (if start-inclusive?
                          (map-lower-bound-entry tree key<? aug? start-key)
                          (map-upper-bound-entry tree key<? aug? start-key))))
        (if (not first-in)
            m
            (call-with-values
              (lambda () (map-split-at-key tree key<? aug? start-key start-inclusive?))
              (lambda (left-node _del)
                (%map-with-tree m (%make-sumtree spec left-node)))))))
     (else
      (let ((first-in (if start-inclusive?
                          (map-lower-bound-entry tree key<? aug? start-key)
                          (map-upper-bound-entry tree key<? aug? start-key))))
        (if (or (not first-in)
                (let ((fk (car first-in)))
                  (if end-inclusive?
                      (key<? end-key fk)
                      (not (key<? fk end-key)))))
            m
            (call-with-values
              (lambda () (map-split-at-key tree key<? aug? start-key start-inclusive?))
              (lambda (left-node mid-and-right)
                (call-with-values
                  (lambda ()
                    (map-split-at-key (%make-sumtree spec mid-and-right)
                                      key<? aug? end-key (not end-inclusive?)))
                  (lambda (_del right-node)
                    (%map-with-tree m (%make-sumtree spec
                                                     (join-nodes-raw spec left-node right-node)))))))))))))

;;; --- Bulk O(N) / O(N + M) Transformations (G1) ---

(define (sumtree-map-filter pred m)
  "Return a new `<sumtree-map>' retaining entries where `(pred k v)' is truthy,
built in O(N) bottom-up. Returns M unchanged (`eq?') when all entries are kept."
  (unless (procedure? pred)
    (raise-assertion-error 'sumtree-map-filter
                           (format #f "expected predicate procedure, got ~s" pred)))
  (assert-sumtree-map 'sumtree-map-filter m)
  (let* ((tree (%map-tree m))
         (n (sumtree-item-count tree)))
    (if (= n 0)
        m
        (let ((buf (make-vector n))
              (kept 0))
          (sumtree-for-each
           (lambda (entry)
             (when (pred (car entry) (cdr entry))
               (vector-set! buf kept entry)
               (set! kept (+ kept 1))))
           tree)
          (cond
           ((= kept n) m)
           ((= kept 0) (sumtree-map-clear m))
           (else
            (%map-with-tree m (sumtree-from-vector (%map-spec m)
                                                   (vector-copy buf 0 kept)))))))))

(define (sumtree-map-map proc m)
  "Return a new `<sumtree-map>' with values replaced by `(proc k v)', built in
O(N) bottom-up. Returns M unchanged (`eq?') when every mapped value is `eq?' to
its original."
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-map-map
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree-map 'sumtree-map-map m)
  (let* ((tree (%map-tree m))
         (n (sumtree-item-count tree)))
    (if (= n 0)
        m
        (let ((buf (make-vector n))
              (idx 0)
              (changed? #f))
          (sumtree-for-each
           (lambda (entry)
             (let* ((k (car entry))
                    (v (cdr entry))
                    (nv (proc k v)))
               (if (eq? nv v)
                   (vector-set! buf idx entry)
                   (begin
                     (set! changed? #t)
                     (vector-set! buf idx (cons k nv))))
               (set! idx (+ idx 1))))
           tree)
          (if (not changed?)
              m
              (%map-with-tree m (sumtree-from-vector (%map-spec m) buf)))))))

(define (assert-same-map-comparator who m1 m2)
  (unless (eq? (%map-key<? m1) (%map-key<? m2))
    (raise-assertion-error
     who
     "cannot combine sumtree-maps with different key<? comparators")))

(define* (sumtree-map-merge m1 m2 #:optional (resolve #f))
  "Merge `<sumtree-map>' M1 and M2 in O(N + M) sorted two-cursor pass with
bottom-up build. On key collision, calls `(resolve k v1 v2)' if provided,
otherwise right-wins (M2). Result inherits M1's augmentation spec."
  (assert-sumtree-map 'sumtree-map-merge m1)
  (assert-sumtree-map 'sumtree-map-merge m2)
  (assert-same-map-comparator 'sumtree-map-merge m1 m2)
  (when (and resolve (not (procedure? resolve)))
    (raise-assertion-error 'sumtree-map-merge
                           (format #f "resolve must be #f or procedure, got ~s" resolve)))
  (let ((n1 (sumtree-map-size m1))
        (n2 (sumtree-map-size m2)))
    (cond
     ((= n2 0) m1)
     ((and (eq? m1 m2) (not resolve)) m1)
     ((= n1 0)
      (if (and (eq? (%map-aug? m1) (%map-aug? m2))
               (eq? (%map-entry-aug m1) (%map-entry-aug m2))
               (eq? (%map-add-aug m1) (%map-add-aug m2))
               (eq? (%map-empty-aug m1) (%map-empty-aug m2)))
          m2
          (%map-with-tree m1 (sumtree-from-vector (%map-spec m1)
                                                  (sumtree->vector (%map-tree m2))))))
     (else
      (let* ((key<? (%map-key<? m1))
             (buf (make-vector (+ n1 n2)))
             (out 0)
             (c1 (sumtree-map-cursor m1))
             (c2 (sumtree-map-cursor m2)))
        (let loop ()
          (let ((v1? (sumtree-cursor-valid? c1))
                (v2? (sumtree-cursor-valid? c2)))
            (cond
             ((and v1? v2?)
              (let* ((e1 (sumtree-cursor-item c1))
                     (e2 (sumtree-cursor-item c2))
                     (k1 (car e1))
                     (k2 (car e2)))
                (cond
                 ((key<? k1 k2)
                  (vector-set! buf out e1)
                  (set! out (+ out 1))
                  (sumtree-cursor-next! c1)
                  (loop))
                 ((key<? k2 k1)
                  (vector-set! buf out e2)
                  (set! out (+ out 1))
                  (sumtree-cursor-next! c2)
                  (loop))
                 (else
                  (let ((merged (if resolve
                                    (let ((nv (resolve k1 (cdr e1) (cdr e2))))
                                      (if (eq? nv (cdr e1)) e1 (cons k1 nv)))
                                    e2)))
                    (vector-set! buf out merged)
                    (set! out (+ out 1))
                    (sumtree-cursor-next! c1)
                    (sumtree-cursor-next! c2)
                    (loop))))))
             (v1?
              (vector-set! buf out (sumtree-cursor-item c1))
              (set! out (+ out 1))
              (sumtree-cursor-next! c1)
              (loop))
             (v2?
              (vector-set! buf out (sumtree-cursor-item c2))
              (set! out (+ out 1))
              (sumtree-cursor-next! c2)
              (loop)))))
        (let ((final-vec (if (= out (+ n1 n2)) buf (vector-copy buf 0 out))))
          (%map-with-tree m1 (sumtree-from-vector (%map-spec m1) final-vec))))))))

;;; --- Cursors, Range Walks & Augmented Queries (G2) ---

(define* (sumtree-map-cursor m #:key (at 'start) (from-key #f) (inclusive? #t))
  "Return a `<sumtree-cursor>' over `<sumtree-map>' M whose entries are
`(key . val)' pairs and whose projected dimension is the max-key (skipping
augmentation monoid work). When `#:from-key' is non-`#f', seeks in O(log N) to
the first entry with `k >= from-key' (`#:inclusive? #t') or `k > from-key' (`#f')."
  (assert-sumtree-map 'sumtree-map-cursor m)
  (let* ((tree (%map-tree m))
         (key<? (%map-key<? m))
         (aug? (%map-aug? m))
         (c (make-sumtree-cursor
             tree
             #:at (if from-key 'start at)
             #:empty-acc %map-empty-sentinel
             #:add-acc (if aug?
                           (lambda (_a cs) (car cs))
                           (lambda (_a cs) cs)))))
    (when from-key
      (sumtree-cursor-seek!
       c
       (lambda (cmax)
         (and (not (eq? cmax %map-empty-sentinel))
              (if inclusive?
                  (not (key<? cmax from-key))
                  (key<? from-key cmax))))))
    c))

(define (sumtree-map-for-each proc m)
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-map-for-each
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree-map 'sumtree-map-for-each m)
  (sumtree-for-each (lambda (entry) (proc (car entry) (cdr entry)))
                    (%map-tree m)))

(define (sumtree-map-fold proc init m)
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-map-fold
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree-map 'sumtree-map-fold m)
  (sumtree-fold (lambda (entry acc) (proc (car entry) (cdr entry) acc))
                init
                (%map-tree m)))

(define (map-walk-range! proc m start-key end-key start-inclusive? end-inclusive? prune-aug?)
  (let ((tree (%map-tree m))
        (key<? (%map-key<? m))
        (aug? (%map-aug? m)))
    (unless (or (sumtree-empty? tree)
                (and start-key end-key
                     (or (key<? end-key start-key)
                         (and (not (key<? start-key end-key))
                              (not (and start-inclusive? end-inclusive?))))))
      (sumtree-walk-range tree
        ((past-end? #f))
        #:while (not past-end?)
        #:child (cs)
        #:let ((cmax (map-summary-max-key aug? cs)))
        #:visit? (and (or (not start-key)
                          (if start-inclusive?
                              (not (key<? cmax start-key))
                              (key<? start-key cmax)))
                      (or (not prune-aug?)
                          (not (prune-aug? (cdr cs)))))
        #:advance ((and end-key (not (key<? cmax end-key))))
        #:leaf (entry)
        (let ((k (car entry)))
          (when (or (not end-key)
                    (if end-inclusive?
                        (not (key<? end-key k))
                        (key<? k end-key)))
            (proc k (cdr entry))))))))

(define* (sumtree-map-for-each-range proc m #:key
                                     (start-key #f)
                                     (end-key #f)
                                     (start-inclusive? #t)
                                     (end-inclusive? #f))
  "Visit every `(k . v)' in `<sumtree-map>' M within the key range bounded by
`#:start-key' (`#f' unbounded) and `#:end-key' (`#f' unbounded), calling
`(proc k v)' in ascending key order."
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-map-for-each-range
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree-map 'sumtree-map-for-each-range m)
  (map-walk-range! proc m start-key end-key start-inclusive? end-inclusive? #f))

(define* (sumtree-map-range->alist m #:key
                                   (start-key #f)
                                   (end-key #f)
                                   (start-inclusive? #t)
                                   (end-inclusive? #f))
  "Return an ascending alist of entries in `<sumtree-map>' M within the key
range bounded by `#:start-key' and `#:end-key'."
  (assert-sumtree-map 'sumtree-map-range->alist m)
  (let ((acc '()))
    (map-walk-range! (lambda (k v) (set! acc (cons (cons k v) acc)))
                     m start-key end-key start-inclusive? end-inclusive? #f)
    (reverse acc)))

(define* (sumtree-map-query-aug proc m #:key
                                (start-key #f)
                                (end-key #f)
                                (start-inclusive? #t)
                                (end-inclusive? #f)
                                (prune-aug? #f))
  "Visit every entry in augmented `<sumtree-map>' M matching the key bounds and
NOT pruned by `(prune-aug? aug)' (returning `#t' to skip an entire subtree or
leaf entry), calling `(proc k v)' in ascending key order."
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-map-query-aug
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree-map 'sumtree-map-query-aug m)
  (unless (%map-aug? m)
    (raise-assertion-error 'sumtree-map-query-aug
                           "expected an augmented sumtree-map"))
  (when (and prune-aug? (not (procedure? prune-aug?)))
    (raise-assertion-error 'sumtree-map-query-aug
                           (format #f "prune-aug? must be #f or procedure, got ~s"
                                   prune-aug?)))
  (map-walk-range! proc m start-key end-key start-inclusive? end-inclusive? prune-aug?))

;;; --- Structural & Ordering Invariant Checker ---

(define* (sumtree-map-check-invariants! m #:key (aug=? equal?))
  "Verify B+ tree invariants, strict ascending key ordering, and (when augmented)
augmentation summary parity for `<sumtree-map>' M. Returns `#t' or raises
`&assertion'."
  (assert-sumtree-map 'sumtree-map-check-invariants! m)
  (unless (procedure? aug=?)
    (raise-assertion-error 'sumtree-map-check-invariants!
                           (format #f "aug=? must be a procedure, got ~s" aug=?)))
  (let* ((tree (%map-tree m))
         (key<? (%map-key<? m))
         (aug? (%map-aug? m))
         (sum=? (if aug?
                    (lambda (a b)
                      (and (pair? a) (pair? b)
                           (cond
                            ((eq? (car a) %map-empty-sentinel)
                             (and (eq? (car b) %map-empty-sentinel)
                                  (aug=? (cdr a) (cdr b))))
                            ((eq? (car b) %map-empty-sentinel) #f)
                            (else
                             (and (map-key=? key<? (car a) (car b))
                                  (aug=? (cdr a) (cdr b)))))))
                    (lambda (a b)
                      (cond
                       ((eq? a %map-empty-sentinel) (eq? b %map-empty-sentinel))
                       ((eq? b %map-empty-sentinel) #f)
                       (else (map-key=? key<? a b)))))))
    (with-exception-handler
      (lambda (ex)
        (if (assertion-failure? ex)
            (raise-exception ex)
            (raise-assertion-error
             'sumtree-map-check-invariants!
             (format #f "~a"
                     (if (exception-with-message? ex)
                         (exception-message ex)
                         ex)))))
      (lambda ()
        (sumtree-check-invariants! tree #:summary=? sum=?))
      #:unwind? #t)
    (let ((has-prev? #f)
          (prev-k #f)
          (aug-acc (and aug? (%map-empty-aug m)))
          (aug-started? #f)
          (entry-aug (%map-entry-aug m))
          (add-aug (%map-add-aug m)))
      (sumtree-for-each
       (lambda (entry)
         (unless (pair? entry)
           (raise-assertion-error 'sumtree-map-check-invariants!
                                  (format #f "leaf item is not a (key . val) pair: ~s" entry)))
         (let ((k (car entry)))
           (when has-prev?
             (unless (and (key<? prev-k k) (not (key<? k prev-k)))
               (raise-assertion-error
                'sumtree-map-check-invariants!
                (format #f "keys not strictly increasing: ~s then ~s" prev-k k))))
           (set! has-prev? #t)
           (set! prev-k k)
           (when aug?
             (let ((ea (entry-aug k (cdr entry))))
               (if aug-started?
                   (set! aug-acc (add-aug aug-acc ea))
                   (begin
                     (set! aug-acc ea)
                     (set! aug-started? #t)))))))
       tree)
      (when aug?
        (let ((root-aug (sumtree-map-aug-summary m)))
          (unless (aug=? aug-acc root-aug)
            (raise-assertion-error
             'sumtree-map-check-invariants!
             (format #f "augmentation summary mismatch: folded ~s != root ~s"
                     aug-acc root-aug))))))
    #t))

;;; ============================================================================
;;; Ordered Persistent <sumtree-set> (R3)
;;; ============================================================================

(define-hot-record-type <sumtree-set>
  (%make-sumtree-set map)
  sumtree-set?
  (map %set-map))

(set-record-type-printer!
 <sumtree-set>
 (lambda (s port)
   (let ((t (%map-tree (%set-map s))))
     (format port "#<sumtree-set size=~a height=~a>"
             (sumtree-item-count t)
             (sumtree-height t)))))

(define (assert-sumtree-set who s)
  (unless (sumtree-set? s)
    (raise-assertion-error who (format #f "expected sumtree-set, got ~s" s))))

(define (%set-with-map s m)
  (if (eq? m (%set-map s)) s (%make-sumtree-set m)))

(define (assert-same-set-comparator who s1 s2)
  (unless (eq? (%map-key<? (%set-map s1)) (%map-key<? (%set-map s2)))
    (raise-assertion-error
     who
     "cannot combine sumtree-sets with different key<? comparators")))

(define (make-sumtree-set key<?)
  "Create an empty persistent ordered `<sumtree-set>' ordered by strict total
comparator KEY<?."
  (unless (procedure? key<?)
    (raise-assertion-error 'make-sumtree-set
                           (format #f "key<? must be a procedure, got ~s" key<?)))
  (%make-sumtree-set (make-sumtree-map key<?)))

(define (sumtree-set-empty? s)
  (assert-sumtree-set 'sumtree-set-empty? s)
  (sumtree-map-empty? (%set-map s)))

(define (sumtree-set-size s)
  (assert-sumtree-set 'sumtree-set-size s)
  (sumtree-map-size (%set-map s)))

(define (sumtree-set-key<? s)
  (assert-sumtree-set 'sumtree-set-key<? s)
  (%map-key<? (%set-map s)))

(define (sumtree-set-tree s)
  (assert-sumtree-set 'sumtree-set-tree s)
  (%map-tree (%set-map s)))

(define (sumtree-set-clear s)
  (assert-sumtree-set 'sumtree-set-clear s)
  (%set-with-map s (sumtree-map-clear (%set-map s))))

(define (list->sumtree-set key<? lst)
  "Construct a `<sumtree-set>' in O(N log N) via stable sort + deduplication +
O(N) bottom-up build."
  (unless (procedure? key<?)
    (raise-assertion-error 'list->sumtree-set
                           (format #f "key<? must be a procedure, got ~s" key<?)))
  (unless (list? lst)
    (raise-assertion-error 'list->sumtree-set
                           (format #f "expected list, got ~s" lst)))
  (let ((base (make-sumtree-map key<?)))
    (if (null? lst)
        (%make-sumtree-set base)
        (let* ((sorted (stable-sort lst key<?))
               (dedup-rev
                (let loop ((cur (car sorted)) (rest (cdr sorted)) (acc '()) (cnt 1))
                  (if (null? rest)
                      (cons cnt (cons (cons cur #t) acc))
                      (let ((nxt (car rest)))
                        (if (key<? cur nxt)
                            (loop nxt (cdr rest) (cons (cons cur #t) acc) (+ cnt 1))
                            (loop nxt (cdr rest) acc cnt))))))
               (cnt (car dedup-rev))
               (vec (make-vector cnt)))
          (let fill ((i (- cnt 1)) (xs (cdr dedup-rev)))
            (when (>= i 0)
              (vector-set! vec i (car xs))
              (fill (- i 1) (cdr xs))))
          (%make-sumtree-set
           (%map-with-tree base (sumtree-from-vector (%map-spec base) vec)))))))

(define (sumtree-set->list s)
  (assert-sumtree-set 'sumtree-set->list s)
  (sumtree-map-keys (%set-map s)))

(define (sumtree-set->vector s)
  (assert-sumtree-set 'sumtree-set->vector s)
  (let* ((t (%map-tree (%set-map s)))
         (n (sumtree-item-count t))
         (out (make-vector n))
         (idx 0))
    (sumtree-for-each (lambda (entry)
                        (vector-set! out idx (car entry))
                        (set! idx (+ idx 1)))
                      t)
    out))

(define (sumtree-set-contains? s key)
  (assert-sumtree-set 'sumtree-set-contains? s)
  (sumtree-map-contains? (%set-map s) key))

(define (sumtree-set-min s)
  (assert-sumtree-set 'sumtree-set-min s)
  (let ((e (sumtree-map-min-entry (%set-map s))))
    (and e (car e))))

(define (sumtree-set-max s)
  (assert-sumtree-set 'sumtree-set-max s)
  (let ((e (sumtree-map-max-entry (%set-map s))))
    (and e (car e))))

(define (sumtree-set-lower-bound s key)
  (assert-sumtree-set 'sumtree-set-lower-bound s)
  (let ((e (sumtree-map-lower-bound (%set-map s) key)))
    (and e (car e))))

(define (sumtree-set-upper-bound s key)
  (assert-sumtree-set 'sumtree-set-upper-bound s)
  (let ((e (sumtree-map-upper-bound (%set-map s) key)))
    (and e (car e))))

(define (sumtree-set-floor s key)
  (assert-sumtree-set 'sumtree-set-floor s)
  (let ((e (sumtree-map-floor-entry (%set-map s) key)))
    (and e (car e))))

(define (sumtree-set-prev s key)
  (assert-sumtree-set 'sumtree-set-prev s)
  (let ((e (sumtree-map-prev-entry (%set-map s) key)))
    (and e (car e))))

(define (sumtree-set-add s key)
  "Insert KEY into `<sumtree-set>' S in O(log N). Returns S unchanged (`eq?')
when an equivalent key is already present."
  (assert-sumtree-set 'sumtree-set-add s)
  (let* ((m (%set-map s))
         (tree (%map-tree m))
         (key<? (%map-key<? m))
         (root (%sumtree-root tree)))
    (cond
     ((or (not root)
          (key<? (node-summary root) key))
      (%make-sumtree-set (%map-with-tree m (sumtree-push tree (cons key #t)))))
     (else
      (let ((new-tree
             (sumtree-replace-at tree ()
               #:child (cmax)
               #:hit? (not (key<? cmax key))
               #:advance ()
               #:leaf (entry)
               (if (key<? key (car entry))
                   (values (cons key #t) entry)
                   (values #f #f)))))
        (if new-tree
            (%make-sumtree-set (%map-with-tree m new-tree))
            s))))))

(define (sumtree-set-delete s key)
  (assert-sumtree-set 'sumtree-set-delete s)
  (%set-with-map s (sumtree-map-delete (%set-map s) key)))

(define* (sumtree-set-delete-range s start-key end-key #:key
                                   (start-inclusive? #t)
                                   (end-inclusive? #f))
  (assert-sumtree-set 'sumtree-set-delete-range s)
  (%set-with-map s (sumtree-map-delete-range (%set-map s) start-key end-key
                                             #:start-inclusive? start-inclusive?
                                             #:end-inclusive? end-inclusive?)))

(define (sumtree-set-filter pred s)
  (unless (procedure? pred)
    (raise-assertion-error 'sumtree-set-filter
                           (format #f "expected predicate procedure, got ~s" pred)))
  (assert-sumtree-set 'sumtree-set-filter s)
  (%set-with-map s (sumtree-map-filter (lambda (k _v) (pred k)) (%set-map s))))

(define (sumtree-set-union s1 s2)
  (assert-sumtree-set 'sumtree-set-union s1)
  (assert-sumtree-set 'sumtree-set-union s2)
  (assert-same-set-comparator 'sumtree-set-union s1 s2)
  (cond
   ((sumtree-set-empty? s2) s1)
   ((sumtree-set-empty? s1) s2)
   ((eq? s1 s2) s1)
   (else (%set-with-map s1 (sumtree-map-merge (%set-map s1) (%set-map s2))))))

(define (sumtree-set-intersection s1 s2)
  (assert-sumtree-set 'sumtree-set-intersection s1)
  (assert-sumtree-set 'sumtree-set-intersection s2)
  (assert-same-set-comparator 'sumtree-set-intersection s1 s2)
  (let ((n1 (sumtree-set-size s1))
        (n2 (sumtree-set-size s2)))
    (cond
     ((= n1 0) s1)
     ((= n2 0) (sumtree-set-clear s1))
     ((eq? s1 s2) s1)
     (else
      (let* ((m1 (%set-map s1))
             (m2 (%set-map s2))
             (key<? (%map-key<? m1))
             (buf (make-vector (min n1 n2)))
             (out 0)
             (c1 (sumtree-map-cursor m1))
             (c2 (sumtree-map-cursor m2)))
        (let loop ()
          (when (and (sumtree-cursor-valid? c1) (sumtree-cursor-valid? c2))
            (let* ((e1 (sumtree-cursor-item c1))
                   (e2 (sumtree-cursor-item c2))
                   (k1 (car e1))
                   (k2 (car e2)))
              (cond
               ((key<? k1 k2)
                (sumtree-cursor-next! c1)
                (loop))
               ((key<? k2 k1)
                (sumtree-cursor-next! c2)
                (loop))
               (else
                (vector-set! buf out e1)
                (set! out (+ out 1))
                (sumtree-cursor-next! c1)
                (sumtree-cursor-next! c2)
                (loop))))))
        (cond
         ((= out 0) (sumtree-set-clear s1))
         ((= out n1) s1)
         (else
          (let ((final-vec (if (= out (vector-length buf))
                               buf
                               (vector-copy buf 0 out))))
            (%make-sumtree-set
             (%map-with-tree m1 (sumtree-from-vector (%map-spec m1) final-vec)))))))))))

(define (sumtree-set-difference s1 s2)
  (assert-sumtree-set 'sumtree-set-difference s1)
  (assert-sumtree-set 'sumtree-set-difference s2)
  (assert-same-set-comparator 'sumtree-set-difference s1 s2)
  (let ((n1 (sumtree-set-size s1))
        (n2 (sumtree-set-size s2)))
    (cond
     ((or (= n1 0) (= n2 0)) s1)
     ((eq? s1 s2) (sumtree-set-clear s1))
     (else
      (let* ((m1 (%set-map s1))
             (m2 (%set-map s2))
             (key<? (%map-key<? m1))
             (buf (make-vector n1))
             (out 0)
             (c1 (sumtree-map-cursor m1))
             (c2 (sumtree-map-cursor m2)))
        (let loop ()
          (when (sumtree-cursor-valid? c1)
            (if (not (sumtree-cursor-valid? c2))
                (begin
                  (vector-set! buf out (sumtree-cursor-item c1))
                  (set! out (+ out 1))
                  (sumtree-cursor-next! c1)
                  (loop))
                (let* ((e1 (sumtree-cursor-item c1))
                       (e2 (sumtree-cursor-item c2))
                       (k1 (car e1))
                       (k2 (car e2)))
                  (cond
                   ((key<? k1 k2)
                    (vector-set! buf out e1)
                    (set! out (+ out 1))
                    (sumtree-cursor-next! c1)
                    (loop))
                   ((key<? k2 k1)
                    (sumtree-cursor-next! c2)
                    (loop))
                   (else
                    (sumtree-cursor-next! c1)
                    (sumtree-cursor-next! c2)
                    (loop)))))))
        (cond
         ((= out 0) (sumtree-set-clear s1))
         ((= out n1) s1)
         (else
          (%make-sumtree-set
           (%map-with-tree m1 (sumtree-from-vector (%map-spec m1)
                                                   (vector-copy buf 0 out)))))))))))

(define (sumtree-set-subset? s1 s2)
  (assert-sumtree-set 'sumtree-set-subset? s1)
  (assert-sumtree-set 'sumtree-set-subset? s2)
  (assert-same-set-comparator 'sumtree-set-subset? s1 s2)
  (let ((n1 (sumtree-set-size s1))
        (n2 (sumtree-set-size s2)))
    (cond
     ((or (eq? s1 s2) (= n1 0)) #t)
     ((> n1 n2) #f)
     (else
      (let* ((m1 (%set-map s1))
             (m2 (%set-map s2))
             (key<? (%map-key<? m1))
             (c1 (sumtree-map-cursor m1))
             (c2 (sumtree-map-cursor m2)))
        (let loop ()
          (if (not (sumtree-cursor-valid? c1))
              #t
              (let* ((k1 (car (sumtree-cursor-item c1)))
                     (e2 (sumtree-cursor-seek-forward!
                          c2
                          (lambda (cmax) (not (key<? cmax k1))))))
                (if (or (not e2) (key<? k1 (car e2)))
                    #f
                    (begin
                      (sumtree-cursor-next! c1)
                      (sumtree-cursor-next! c2)
                      (loop)))))))))))

(define (sumtree-set-equal? s1 s2)
  (assert-sumtree-set 'sumtree-set-equal? s1)
  (assert-sumtree-set 'sumtree-set-equal? s2)
  (assert-same-set-comparator 'sumtree-set-equal? s1 s2)
  (let ((n1 (sumtree-set-size s1))
        (n2 (sumtree-set-size s2)))
    (cond
     ((eq? s1 s2) #t)
     ((not (= n1 n2)) #f)
     ((= n1 0) #t)
     (else
      (let* ((m1 (%set-map s1))
             (m2 (%set-map s2))
             (key<? (%map-key<? m1))
             (c1 (sumtree-map-cursor m1))
             (c2 (sumtree-map-cursor m2)))
        (let loop ()
          (if (not (sumtree-cursor-valid? c1))
              #t
              (let ((k1 (car (sumtree-cursor-item c1)))
                    (k2 (car (sumtree-cursor-item c2))))
                (if (map-key=? key<? k1 k2)
                    (begin
                      (sumtree-cursor-next! c1)
                      (sumtree-cursor-next! c2)
                      (loop))
                    #f)))))))))

(define (sumtree-set-for-each proc s)
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-set-for-each
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree-set 'sumtree-set-for-each s)
  (sumtree-map-for-each (lambda (k _v) (proc k)) (%set-map s)))

(define (sumtree-set-fold proc init s)
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-set-fold
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree-set 'sumtree-set-fold s)
  (sumtree-map-fold (lambda (k _v acc) (proc k acc)) init (%set-map s)))

(define* (sumtree-set-for-each-range proc s #:key
                                     (start-key #f)
                                     (end-key #f)
                                     (start-inclusive? #t)
                                     (end-inclusive? #f))
  (unless (procedure? proc)
    (raise-assertion-error 'sumtree-set-for-each-range
                           (format #f "expected procedure, got ~s" proc)))
  (assert-sumtree-set 'sumtree-set-for-each-range s)
  (map-walk-range! (lambda (k _v) (proc k))
                   (%set-map s) start-key end-key start-inclusive? end-inclusive? #f))

(define (sumtree-set-check-invariants! s)
  (assert-sumtree-set 'sumtree-set-check-invariants! s)
  (let ((m (%set-map s)))
    (sumtree-map-check-invariants! m)
    (sumtree-for-each
     (lambda (entry)
       (unless (eq? (cdr entry) #t)
         (raise-assertion-error 'sumtree-set-check-invariants!
                                (format #f "set entry value must be #t, got ~s" (cdr entry)))))
     (%map-tree m))
    #t))
