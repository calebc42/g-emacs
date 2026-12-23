;;; guixmacs --- Transactional Buffer, Biased SumTree Anchors, Undo Tree & Syntax Fiber
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Milestone 1C over (guixmacs sumtree), (guixmacs rope), and
;;; (guixmacs treesitter):
;;;   - INV-B5: Zero eager (fibers ...) imports (strictly #:autoload)
;;;   - Lock-free atomic-box <buffer-snapshot> publication
;;;   - Monotonic integer-tuple locus SumTree for O(log F) 'left/'right <anchor>s
;;;     with exact anchor un-collapse across deletion + undo/redo
;;;   - Persistent branching undo tree with nested transactions
;;;   - Coalesced incremental Tree-sitter syntax-maintainer Fiber (aborting stale
;;;     500 us slices immediately when buffer-version advances)

(define-module (guixmacs buffer)
  #:use-module (srfi srfi-1)
  #:use-module (srfi srfi-9)
  #:use-module (srfi srfi-11)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs sumtree)
  #:use-module (guixmacs rope)
  #:use-module (guixmacs treesitter)
  ;; INV-B5: strictly lazy Fibers autoloads
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers channels) (make-channel put-message get-message get-operation)
  #:autoload (fibers operations) (perform-operation choice-operation)
  #:autoload (fibers scheduler) (current-scheduler yield-current-task)
  #:export (;; Anchors
            <anchor>
            anchor?
            anchor-bias
            %anchor-min
            %anchor-max
            buffer-anchor-at
            snapshot-resolve-anchor
            snapshot-resolve-anchor-point
            anchor<?
            ;; Buffer snapshots
            <buffer-snapshot>
            buffer-snapshot?
            buffer-snapshot-buffer-id
            buffer-snapshot-version
            buffer-snapshot-rope
            buffer-snapshot-fragments
            buffer-snapshot-language
            buffer-snapshot-syntax-tree
            buffer-snapshot-syntax-version
            ;; Undo nodes
            <undo-node>
            undo-node?
            undo-node-id
            undo-node-parent-id
            undo-node-children-ids
            undo-node-active-child-id
            undo-node-label
            undo-node-version-before
            undo-node-version-after
            ;; Buffers & mutations
            <buffer>
            buffer?
            make-buffer
            buffer-id
            buffer-name
            buffer-language
            buffer-version
            buffer-snapshot
            buffer-text
            buffer-byte-length
            buffer-line-count
            buffer-insert!
            buffer-delete!
            buffer-replace!
            call-with-buffer-transaction
            ;; Branching undo tree
            buffer-can-undo?
            buffer-can-redo?
            buffer-undo!
            buffer-redo!
            buffer-undo-current-node
            buffer-undo-branches
            buffer-switch-undo-branch!
            ;; Syntax maintenance (synchronous + coalesced background Fiber)
            buffer-set-language!
            buffer-reparse-now!
            start-buffer-syntax-fiber!
            stop-buffer-syntax-fiber!
            buffer-syntax-fiber-running?))

;;; ============================================================================
;;; 1. Monotonic Dense Locus Keys & Fragment SumTree
;;; ============================================================================

(define %locus-step 32768)

(define (key<? a b)
  "Strict lexicographic order on positive-ending non-negative integer tuples."
  (cond
   ((null? b) #f)
   ((null? a) #t)
   ((< (car a) (car b)) #t)
   ((> (car a) (car b)) #f)
   (else (key<? (cdr a) (cdr b)))))

(define (locus-base-between a b)
  "Return a fresh non-empty base tuple BASE such that for every p >= 1,
A < (append BASE (list p)) < B. A=#f means -inf; B=#f means +inf."
  (cond
   ((and (not a) (not b))
    (list %locus-step))
   ((not a)
    (let ((b0 (car b))
          (br (cdr b)))
      (cond
       ((> b0 1) (list (quotient b0 2)))
       ((= b0 1) (list 0 %locus-step))
       (else (cons 0 (locus-base-between #f br))))))
   ((not b)
    (list (+ (car a) %locus-step)))
   (else
    (let ((a0 (car a))
          (ar (cdr a))
          (b0 (car b))
          (br (cdr b)))
      (cond
       ((= a0 b0)
        (cons a0 (locus-base-between (if (null? ar) #f ar) br)))
       ((> (- b0 a0) 1)
        (list (quotient (+ a0 b0) 2)))
       (else
        (cons a0 (locus-base-between (if (null? ar) #f ar) #f))))))))

(define-record-type <fragment>
  (%make-fragment base start-off len visible? min-key max-key)
  fragment?
  (base      fragment-base)
  (start-off fragment-start-off)
  (len       fragment-len)
  (visible?  fragment-visible?)
  (min-key   fragment-min-key)
  (max-key   fragment-max-key))

(define (frag-byte-key base start-off local-off)
  (append base (list (* (+ start-off local-off 1) %locus-step))))

(define (make-fragment base start-off len visible?)
  (%make-fragment base start-off len visible?
                  (frag-byte-key base start-off 0)
                  (frag-byte-key base start-off (- len 1))))

(define (fragment-visible-bytes f)
  (if (fragment-visible? f) (fragment-len f) 0))

(define (fragment-split f k)
  "Split fragment F at 0 < K < (fragment-len F) into `(values left right)'."
  (let ((base (fragment-base f))
        (so   (fragment-start-off f))
        (len  (fragment-len f))
        (vis  (fragment-visible? f)))
    (values (make-fragment base so k vis)
            (make-fragment base (+ so k) (- len k) vis))))

(define (fragment-set-visible f vis?)
  (if (eq? (fragment-visible? f) vis?)
      f
      (%make-fragment (fragment-base f)
                      (fragment-start-off f)
                      (fragment-len f)
                      vis?
                      (fragment-min-key f)
                      (fragment-max-key f))))

(define-record-type <frag-summary>
  (%make-frag-summary visible-bytes min-key max-key)
  frag-summary?
  (visible-bytes frag-summary-visible-bytes)
  (min-key       frag-summary-min-key)
  (max-key       frag-summary-max-key))

(define %empty-frag-summary (%make-frag-summary 0 #f #f))

(define (frag-summary-add a b)
  (cond
   ((not (frag-summary-min-key a)) b)
   ((not (frag-summary-min-key b)) a)
   (else
    (%make-frag-summary (+ (frag-summary-visible-bytes a)
                           (frag-summary-visible-bytes b))
                        (frag-summary-min-key a)
                        (frag-summary-max-key b)))))

(define (frag-item-summary f)
  (%make-frag-summary (fragment-visible-bytes f)
                      (fragment-min-key f)
                      (fragment-max-key f)))

(define (frag-coalesce a b)
  (if (and (eq? (fragment-visible? a) (fragment-visible? b))
           (equal? (fragment-base a) (fragment-base b))
           (= (+ (fragment-start-off a) (fragment-len a))
              (fragment-start-off b)))
      (list (%make-fragment (fragment-base a)
                            (fragment-start-off a)
                            (+ (fragment-len a) (fragment-len b))
                            (fragment-visible? a)
                            (fragment-min-key a)
                            (fragment-max-key b)))
      #f))

(define %fragments-spec
  (make-sumtree-spec #:empty-summary %empty-frag-summary
                     #:add-summary frag-summary-add
                     #:item-summary frag-item-summary
                     #:coalesce-items frag-coalesce))

(define %empty-fragments-tree (sumtree-empty %fragments-spec))

(define (make-initial-fragments byte-len)
  (if (<= byte-len 0)
      %empty-fragments-tree
      (sumtree-push %empty-fragments-tree
                    (make-fragment (list %locus-step) 0 byte-len #t))))

(define (fragments-split-at-visible ftree byte-off)
  "Split FTREE so `left' has exact visible-bytes == BYTE-OFF."
  (sumtree-split-at
   ftree
   (lambda (s) (> (frag-summary-visible-bytes s) byte-off))
   (lambda (frag prefix-s)
     (let ((local (- byte-off (frag-summary-visible-bytes prefix-s))))
       (cond
        ((not (fragment-visible? frag)) (values frag #f))
        ((<= local 0) (values #f frag))
        ((>= local (fragment-len frag)) (values frag #f))
        (else (fragment-split frag local)))))))

(define (fragments-hide-all ftree)
  (if (or (sumtree-empty? ftree)
          (zero? (frag-summary-visible-bytes (sumtree-summary ftree))))
      ftree
      (let* ((items (sumtree->vector ftree))
             (n (vector-length items)))
        (do ((i 0 (+ i 1))) ((>= i n))
          (vector-set! items i (fragment-set-visible (vector-ref items i) #f)))
        (sumtree-from-vector %fragments-spec items))))

(define (fragments-apply-replace ftree start-byte old-end-byte ins-len)
  "Apply replacement `[START-BYTE, OLD-END-BYTE)' -> INS-LEN bytes to FTREE in O(log F)."
  (let ((del-len (- old-end-byte start-byte)))
    (if (and (= del-len 0) (= ins-len 0))
        ftree
        (call-with-values (lambda () (fragments-split-at-visible ftree start-byte))
          (lambda (left rest)
            (call-with-values
              (lambda ()
                (if (= del-len 0)
                    (values %empty-fragments-tree rest)
                    (fragments-split-at-visible rest del-len)))
              (lambda (mid right)
                (let* ((mid-hidden (if (= del-len 0)
                                       %empty-fragments-tree
                                       (fragments-hide-all mid)))
                       (left+mid (if (sumtree-empty? mid-hidden)
                                     left
                                     (sumtree-concat left mid-hidden))))
                  (if (= ins-len 0)
                      (sumtree-concat left+mid right)
                      (let* ((left-max (frag-summary-max-key (sumtree-summary left+mid)))
                             (right-min (frag-summary-min-key (sumtree-summary right)))
                             (new-base (locus-base-between left-max right-min))
                             (new-frag (make-fragment new-base 0 ins-len #t)))
                        (sumtree-concat (sumtree-push left+mid new-frag) right)))))))))))

(define (fragments-byte-key-at ftree byte-off)
  "Return the locus key of visible byte BYTE-OFF (0 <= BYTE-OFF < total-visible) in O(log F)."
  (let ((root (%sumtree-root ftree)))
    (let descend ((node root) (vis-acc 0))
      (let* ((h (node-height node))
             (ch (node-children node))
             (sums (node-child-summaries node)))
        (let loop ((i 0) (acc vis-acc))
          (let* ((cs (vector-ref sums i))
                 (next-acc (+ acc (frag-summary-visible-bytes cs))))
            (if (> next-acc byte-off)
                (if (= h 1)
                    (let ((f (vector-ref ch i)))
                      (frag-byte-key (fragment-base f)
                                     (fragment-start-off f)
                                     (- byte-off acc)))
                    (descend (vector-ref ch i) acc))
                (loop (+ i 1) next-acc))))))))

(define (fragment-count-bytes-for-key f key bias)
  "Count visible bytes in fragment F strictly `< KEY' (bias='right) or `<= KEY' (bias='left)."
  (if (not (fragment-visible? f))
      0
      (let ((len (fragment-len f))
            (so  (fragment-start-off f)))
        (let cmp ((b (fragment-base f)) (k key))
          (cond
           ((null? b)
            (if (null? k)
                0
                (let* ((k0 (car k))
                       (kr (cdr k))
                       (max-idx (if (or (eq? bias 'left) (pair? kr))
                                    (quotient k0 %locus-step)
                                    (if (<= k0 0) 0 (quotient (- k0 1) %locus-step))))
                       (cnt (- max-idx so)))
                  (cond ((<= cnt 0) 0)
                        ((>= cnt len) len)
                        (else cnt)))))
           ((null? k) 0)
           ((< (car k) (car b)) 0)
           ((> (car k) (car b)) len)
           (else (cmp (cdr b) (cdr k))))))))

(define (fragments-resolve-key ftree key bias)
  "Zero-alloc O(log F) descent resolving locus KEY with BIAS ('left or 'right) to visible byte."
  (let ((root (%sumtree-root ftree)))
    (if (not root)
        0
        (let ((left? (eq? bias 'left)))
          (let descend ((node root) (vis-acc 0))
            (let* ((h (node-height node))
                   (ch (node-children node))
                   (sums (node-child-summaries node))
                   (n (vector-length ch)))
              (let loop ((i 0) (acc vis-acc))
                (if (>= i n)
                    acc
                    (let* ((cs (vector-ref sums i))
                           (cvis (frag-summary-visible-bytes cs))
                           (cmin (frag-summary-min-key cs))
                           (cmax (frag-summary-max-key cs)))
                      (cond
                       ;; Entire subtree precedes key
                       ((if left? (not (key<? key cmax)) (key<? cmax key))
                        (loop (+ i 1) (+ acc cvis)))
                       ;; Entire subtree (and all following) lies after key
                       ((if left? (key<? key cmin) (not (key<? cmin key)))
                        acc)
                       ;; Key falls inside this child's key range
                       ((= h 1)
                        (+ acc (fragment-count-bytes-for-key (vector-ref ch i) key bias)))
                       (else
                        (descend (vector-ref ch i) acc))))))))))))

;;; ============================================================================
;;; 2. Biased <anchor> Records
;;; ============================================================================

(define-record-type <anchor>
  (%make-anchor kind key bias)
  anchor?
  (kind anchor-kind)
  (key  anchor-key)
  (bias anchor-bias))

(define %anchor-min (%make-anchor 'min #f 'left))
(define %anchor-max (%make-anchor 'max #f 'right))

(define (assert-anchor who obj)
  (unless (anchor? obj)
    (raise-assertion-error who (format #f "expected <anchor>, got ~s" obj))))

(define (assert-bias who bias)
  (unless (or (eq? bias 'left) (eq? bias 'right))
    (raise-assertion-error who (format #f "bias must be 'left or 'right, got ~s" bias))))

;;; ============================================================================
;;; 3. Buffer Snapshots, Undo Nodes & Buffer Records
;;; ============================================================================

(define-record-type <buffer-snapshot>
  (%make-buffer-snapshot buffer-id version rope fragments language syntax-tree syntax-version)
  buffer-snapshot?
  (buffer-id      buffer-snapshot-buffer-id)
  (version        buffer-snapshot-version)
  (rope           buffer-snapshot-rope)
  (fragments      buffer-snapshot-fragments)
  (language       buffer-snapshot-language)
  (syntax-tree    buffer-snapshot-syntax-tree)
  (syntax-version buffer-snapshot-syntax-version))

(define-record-type <undo-node>
  (%make-undo-node id parent-id children-ids active-child-id
                   version-before version-after
                   rope-before fragments-before
                   rope-after fragments-after
                   forward-deltas inverse-deltas label)
  undo-node?
  (id               undo-node-id)
  (parent-id        undo-node-parent-id)
  (children-ids     undo-node-children-ids set-undo-node-children-ids!)
  (active-child-id  undo-node-active-child-id set-undo-node-active-child-id!)
  (version-before   undo-node-version-before)
  (version-after    undo-node-version-after)
  (rope-before      undo-node-rope-before)
  (fragments-before undo-node-fragments-before)
  (rope-after       undo-node-rope-after)
  (fragments-after  undo-node-fragments-after)
  (forward-deltas   undo-node-forward-deltas)
  (inverse-deltas   undo-node-inverse-deltas)
  (label            undo-node-label))

(define-record-type <buffer>
  (%make-buffer id name-box lock snap-box
                undo-table next-undo-id-box current-undo-box
                tx-depth-box tx-state-box
                ;; Syntax maintenance state
                syntax-deltas-box syntax-wake-box syntax-stop-box
                syntax-running-box syntax-on-change-box)
  buffer?
  (id                   buffer-id)
  (name-box             buffer-name-box)
  (lock                 buffer-lock)
  (snap-box             buffer-snap-box)
  (undo-table           buffer-undo-table)
  (next-undo-id-box     buffer-next-undo-id-box)
  (current-undo-box     buffer-current-undo-box)
  (tx-depth-box         buffer-tx-depth-box)
  (tx-state-box         buffer-tx-state-box)
  (syntax-deltas-box    buffer-syntax-deltas-box)
  (syntax-wake-box      buffer-syntax-wake-box)
  (syntax-stop-box      buffer-syntax-stop-box)
  (syntax-running-box   buffer-syntax-running-box)
  (syntax-on-change-box buffer-syntax-on-change-box))

(define %next-buffer-id (make-atomic-box 0))
(define %max-queued-syntax-deltas 256)

(define (assert-buffer who obj)
  (unless (buffer? obj)
    (raise-assertion-error who (format #f "expected <buffer>, got ~s" obj))))

(define (with-buffer-lock buf thunk)
  "Fibers- and multi-thread-safe non-reentrant lock using atomic-box CAS and
`with-exception-handler #:unwind? #t' (INV-F1: zero dynamic-wind barriers, zero
OS-thread mutex self-deadlock when Fibers preempts onto the same thread)."
  (let ((box (buffer-lock buf)))
    (let acquire ()
      (unless (eq? (atomic-box-compare-and-swap! box #f #t) #f)
        (when (current-scheduler)
          (yield-current-task))
        (acquire)))
    (call-with-values
      (lambda ()
        (with-exception-handler
          (lambda (ex)
            (atomic-box-set! box #f)
            (raise-exception ex))
          thunk
          #:unwind? #t))
      (lambda vals
        (atomic-box-set! box #f)
        (apply values vals)))))

(define* (make-buffer #:optional (initial-text "")
                      #:key (name "*scratch*") (language #f))
  "Create a new transactional `<buffer>' initialized with INITIAL-TEXT
(string, bytevector, or `<rope>')."
  (when language
    (unless (ts-language? language)
      (raise-assertion-error 'make-buffer
                             (format #f "language must be #f or <ts-language>, got ~s" language))))
  (let* ((id (atomic-next-id! %next-buffer-id))
         (rope (cond
                ((rope? initial-text) initial-text)
                ((string? initial-text) (string->rope initial-text))
                ((bytevector? initial-text) (bytevector->rope initial-text))
                (else
                 (raise-assertion-error
                  'make-buffer
                  (format #f "initial-text must be string, bytevector, or rope, got ~s"
                          initial-text)))))
         (frags (make-initial-fragments (rope-byte-length rope)))
         (snap (%make-buffer-snapshot id 0 rope frags language #f -1))
         (undo-tbl (make-hash-table 64))
         (root-node (%make-undo-node 0 #f '() #f 0 0 rope frags rope frags '() '() 'root)))
    (hashv-set! undo-tbl 0 root-node)
    (%make-buffer id
                  (make-atomic-box (if (string? name) name (format #f "~a" name)))
                  (make-atomic-box #f)
                  (make-atomic-box snap)
                  undo-tbl
                  (make-atomic-box 0)
                  (make-atomic-box 0)
                  (make-atomic-box 0)
                  (make-atomic-box #f)
                  (make-atomic-box '())
                  (make-atomic-box #f)
                  (make-atomic-box #f)
                  (make-atomic-box #f)
                  (make-atomic-box #f))))

(define (buffer-name buf)
  (assert-buffer 'buffer-name buf)
  (atomic-box-ref (buffer-name-box buf)))

(define (buffer-snapshot buf)
  "Lock-free O(1) read of the current immutable `<buffer-snapshot>'."
  (assert-buffer 'buffer-snapshot buf)
  (atomic-box-ref (buffer-snap-box buf)))

(define (buffer-version buf)
  (buffer-snapshot-version (buffer-snapshot buf)))

(define (buffer-language buf)
  (buffer-snapshot-language (buffer-snapshot buf)))

(define (buffer-text buf)
  (rope->string (buffer-snapshot-rope (buffer-snapshot buf))))

(define (buffer-byte-length buf)
  (rope-byte-length (buffer-snapshot-rope (buffer-snapshot buf))))

(define (buffer-line-count buf)
  (rope-line-count (buffer-snapshot-rope (buffer-snapshot buf))))

;;; ============================================================================
;;; 4. Anchor Creation & O(log F) Resolution
;;; ============================================================================

(define* (buffer-anchor-at target byte-off #:optional (bias 'right))
  "Create a biased `<anchor>' (`'left' or `'right') at BYTE-OFF in TARGET
(`<buffer>' or `<buffer-snapshot>')."
  (assert-bias 'buffer-anchor-at bias)
  (let* ((snap (cond
                ((buffer-snapshot? target) target)
                ((buffer? target) (buffer-snapshot target))
                (else (raise-assertion-error
                       'buffer-anchor-at
                       (format #f "expected <buffer> or <buffer-snapshot>, got ~s" target)))))
         (rope (buffer-snapshot-rope snap))
         (total (rope-byte-length rope)))
    (assert-exact-int-range 'buffer-anchor-at "byte-off" byte-off 0 total)
    (let ((frags (buffer-snapshot-fragments snap)))
      (if (eq? bias 'left)
          (if (= byte-off 0)
              %anchor-min
              (%make-anchor 'locus (fragments-byte-key-at frags (- byte-off 1)) 'left))
          (if (= byte-off total)
              %anchor-max
              (%make-anchor 'locus (fragments-byte-key-at frags byte-off) 'right))))))

(define (snapshot-resolve-anchor target anchor)
  "Resolve ANCHOR to its exact current byte offset in TARGET (`<buffer-snapshot>' or `<buffer>')
in O(log F)."
  (assert-anchor 'snapshot-resolve-anchor anchor)
  (let* ((snap (cond
                ((buffer-snapshot? target) target)
                ((buffer? target) (buffer-snapshot target))
                (else (raise-assertion-error
                       'snapshot-resolve-anchor
                       (format #f "expected <buffer> or <buffer-snapshot>, got ~s" target)))))
         (kind (anchor-kind anchor)))
    (cond
     ((eq? kind 'min) 0)
     ((eq? kind 'max) (rope-byte-length (buffer-snapshot-rope snap)))
     (else
      (fragments-resolve-key (buffer-snapshot-fragments snap)
                             (anchor-key anchor)
                             (anchor-bias anchor))))))

(define (snapshot-resolve-anchor-point target anchor)
  "Resolve ANCHOR to `(row . col-bytes)' in TARGET."
  (let* ((snap (if (buffer? target) (buffer-snapshot target) target))
         (off (snapshot-resolve-anchor snap anchor)))
    (call-with-values
      (lambda () (rope-byte->point (buffer-snapshot-rope snap) off))
      cons)))

(define (anchor<? target a b)
  (< (snapshot-resolve-anchor target a)
     (snapshot-resolve-anchor target b)))

;;; ============================================================================
;;; 5. Edits, Transactions & Branching Undo Tree
;;; ============================================================================

(define (invert-rope-delta delta)
  (make-rope-edit-delta
   (rope-edit-delta-start-byte delta)
   (rope-edit-delta-new-end-byte delta)
   (rope-edit-delta-old-end-byte delta)
   (rope-edit-delta-start-point delta)
   (rope-edit-delta-new-end-point delta)
   (rope-edit-delta-old-end-point delta)))

(define (enqueue-syntax-deltas-locked! buf from-ver to-ver deltas)
  ;; Each entry is (from-ver to-ver . deltas); drop history on overflow (triggers clean full reparse).
  (let ((q (atomic-box-ref (buffer-syntax-deltas-box buf))))
    (cond
     ((eq? q 'overflow) #f)
     ((>= (length q) %max-queued-syntax-deltas)
      (atomic-box-set! (buffer-syntax-deltas-box buf) 'overflow))
     (else
      (atomic-box-set! (buffer-syntax-deltas-box buf)
                       (cons (cons* from-ver to-ver deltas) q))))))

(define (notify-syntax-fiber! buf)
  (let ((wake-fn (atomic-box-ref (buffer-syntax-wake-box buf))))
    (when wake-fn
      (false-if-exception (wake-fn)))))

(define (commit-undo-node-locked! buf ver-before ver-after
                                  rope-before frags-before
                                  rope-after frags-after
                                  fwd-deltas inv-deltas label)
  (let* ((parent-id (atomic-box-ref (buffer-current-undo-box buf)))
         (parent (hashv-ref (buffer-undo-table buf) parent-id))
         (nid (atomic-next-id! (buffer-next-undo-id-box buf)))
         (node (%make-undo-node nid parent-id '() #f
                                ver-before ver-after
                                rope-before frags-before
                                rope-after frags-after
                                fwd-deltas inv-deltas label)))
    (hashv-set! (buffer-undo-table buf) nid node)
    (set-undo-node-children-ids! parent
                                 (append (undo-node-children-ids parent) (list nid)))
    (set-undo-node-active-child-id! parent nid)
    (atomic-box-set! (buffer-current-undo-box buf) nid)
    nid))

(define (buffer-replace! buf start-byte old-end-byte replacement)
  "Replace `[START-BYTE, OLD-END-BYTE)' in BUF with REPLACEMENT (string, bytevector,
or `<rope>'). Returns `(values new-snapshot delta)'."
  (assert-buffer 'buffer-replace! buf)
  (let ((rep-rope (cond
                   ((rope? replacement) replacement)
                   ((string? replacement) (string->rope replacement))
                   ((bytevector? replacement) (bytevector->rope replacement))
                   (else
                    (raise-assertion-error
                     'buffer-replace!
                     (format #f "replacement must be string, bytevector, or rope, got ~s"
                             replacement))))))
    (let-values (((new-snap delta)
                  (with-buffer-lock buf
                    (lambda ()
                      (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
                             (rope (buffer-snapshot-rope snap))
                             (frags (buffer-snapshot-fragments snap))
                             (ver (buffer-snapshot-version snap))
                             (ins-len (rope-byte-length rep-rope)))
                        (call-with-values
                          (lambda () (rope-replace/delta rope start-byte old-end-byte rep-rope))
                          (lambda (new-rope delta)
                            (let* ((new-frags (fragments-apply-replace frags start-byte old-end-byte ins-len))
                                   (new-ver (+ ver 1))
                                   (inv-delta (invert-rope-delta delta))
                                   (new-snap (%make-buffer-snapshot
                                              (buffer-id buf)
                                              new-ver
                                              new-rope
                                              new-frags
                                              (buffer-snapshot-language snap)
                                              (buffer-snapshot-syntax-tree snap)
                                              (buffer-snapshot-syntax-version snap))))
                              (atomic-box-set! (buffer-snap-box buf) new-snap)
                              (enqueue-syntax-deltas-locked! buf ver new-ver (list delta))
                              (if (> (atomic-box-ref (buffer-tx-depth-box buf)) 0)
                                  ;; Accumulate into active transaction
                                  (let ((tx (atomic-box-ref (buffer-tx-state-box buf))))
                                    (vector-set! tx 3 (cons delta (vector-ref tx 3)))
                                    (vector-set! tx 4 (cons inv-delta (vector-ref tx 4)))
                                    (vector-set! tx 5 #t))
                                  ;; Standalone edit -> immediate undo node
                                  (commit-undo-node-locked! buf ver new-ver
                                                            rope frags new-rope new-frags
                                                            (list delta) (list inv-delta) 'edit))
                              (values new-snap delta)))))))))
      (notify-syntax-fiber! buf)
      (values new-snap delta))))

(define (buffer-insert! buf byte-off text)
  "Insert TEXT (string, bytevector, or `<rope>') at BYTE-OFF in BUF."
  (buffer-replace! buf byte-off byte-off text))

(define (buffer-delete! buf start-byte end-byte)
  "Delete `[START-BYTE, END-BYTE)' from BUF."
  (buffer-replace! buf start-byte end-byte rope-empty))

(define* (call-with-buffer-transaction buf thunk #:key (label 'transaction))
  "Group all edits inside THUNK into a single atomic undo step (supports nesting).
On exception unwind, rolls back uncommitted partial edits cleanly."
  (assert-buffer 'call-with-buffer-transaction buf)
  (unless (procedure? thunk)
    (raise-assertion-error 'call-with-buffer-transaction
                           (format #f "expected thunk procedure, got ~s" thunk)))
  (let ((outermost? #f))
    (with-buffer-lock buf
      (lambda ()
        (let ((d (atomic-box-ref (buffer-tx-depth-box buf))))
          (when (= d 0)
            (set! outermost? #t)
            (let ((snap (atomic-box-ref (buffer-snap-box buf))))
              ;; tx vector: #(ver-before rope-before frags-before rev-fwd-deltas inv-deltas mutated? label)
              (atomic-box-set! (buffer-tx-state-box buf)
                               (vector (buffer-snapshot-version snap)
                                       (buffer-snapshot-rope snap)
                                       (buffer-snapshot-fragments snap)
                                       '() '() #f label))))
          (atomic-box-set! (buffer-tx-depth-box buf) (+ d 1)))))
    (let ((ok-exit? #f))
      (let ((res
             (with-exception-handler
               (lambda (ex)
                 (with-buffer-lock buf
                   (lambda ()
                     (let ((d (- (atomic-box-ref (buffer-tx-depth-box buf)) 1)))
                       (atomic-box-set! (buffer-tx-depth-box buf) (max 0 d))
                       (when (and outermost? (atomic-box-ref (buffer-tx-state-box buf)))
                         (let* ((tx (atomic-box-ref (buffer-tx-state-box buf)))
                                (mutated? (vector-ref tx 5)))
                           (atomic-box-set! (buffer-tx-state-box buf) #f)
                           (when mutated?
                             ;; Roll back to pre-transaction snapshot
                             (let* ((cur (atomic-box-ref (buffer-snap-box buf)))
                                    (ver (buffer-snapshot-version cur))
                                    (rb-ver (+ ver 1))
                                    (rb-snap (%make-buffer-snapshot
                                              (buffer-id buf) rb-ver
                                              (vector-ref tx 1) (vector-ref tx 2)
                                              (buffer-snapshot-language cur)
                                              (buffer-snapshot-syntax-tree cur)
                                              (buffer-snapshot-syntax-version cur))))
                               (atomic-box-set! (buffer-snap-box buf) rb-snap)
                               (enqueue-syntax-deltas-locked! buf ver rb-ver (vector-ref tx 4)))))))))
                 (when outermost? (notify-syntax-fiber! buf))
                 (raise-exception ex))
               (lambda ()
                 (let ((v (thunk)))
                   (set! ok-exit? #t)
                   v))
               #:unwind? #t)))
        (when ok-exit?
          (with-buffer-lock buf
            (lambda ()
              (let ((d (- (atomic-box-ref (buffer-tx-depth-box buf)) 1)))
                (atomic-box-set! (buffer-tx-depth-box buf) (max 0 d))
                (when (and outermost? (atomic-box-ref (buffer-tx-state-box buf)))
                  (let* ((tx (atomic-box-ref (buffer-tx-state-box buf)))
                         (mutated? (vector-ref tx 5)))
                    (atomic-box-set! (buffer-tx-state-box buf) #f)
                    (when mutated?
                      (let ((cur (atomic-box-ref (buffer-snap-box buf))))
                        (commit-undo-node-locked! buf
                                                  (vector-ref tx 0)
                                                  (buffer-snapshot-version cur)
                                                  (vector-ref tx 1)
                                                  (vector-ref tx 2)
                                                  (buffer-snapshot-rope cur)
                                                  (buffer-snapshot-fragments cur)
                                                  (reverse (vector-ref tx 3))
                                                  (vector-ref tx 4)
                                                  (vector-ref tx 6))))))))))
        res))))

(define (buffer-undo-current-node buf)
  (assert-buffer 'buffer-undo-current-node buf)
  (with-buffer-lock buf
    (lambda ()
      (hashv-ref (buffer-undo-table buf) (atomic-box-ref (buffer-current-undo-box buf))))))

(define (buffer-can-undo? buf)
  (and (undo-node-parent-id (buffer-undo-current-node buf)) #t))

(define (buffer-can-redo? buf)
  (and (undo-node-active-child-id (buffer-undo-current-node buf)) #t))

(define (buffer-undo-branches buf)
  "Return the list of child `<undo-node>' IDs branching from the current undo position."
  (undo-node-children-ids (buffer-undo-current-node buf)))

(define (buffer-undo! buf)
  "Step back one node in the branching undo tree. Returns `#t' on undo, `#f' at root."
  (assert-buffer 'buffer-undo! buf)
  (let ((did?
         (with-buffer-lock buf
           (lambda ()
             (let* ((cur-id (atomic-box-ref (buffer-current-undo-box buf)))
                    (node (hashv-ref (buffer-undo-table buf) cur-id))
                    (pid (undo-node-parent-id node)))
               (if (not pid)
                   #f
                   (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
                          (ver (buffer-snapshot-version snap))
                          (new-ver (+ ver 1))
                          (new-snap (%make-buffer-snapshot
                                     (buffer-id buf)
                                     new-ver
                                     (undo-node-rope-before node)
                                     (undo-node-fragments-before node)
                                     (buffer-snapshot-language snap)
                                     (buffer-snapshot-syntax-tree snap)
                                     (buffer-snapshot-syntax-version snap))))
                     (atomic-box-set! (buffer-current-undo-box buf) pid)
                     (atomic-box-set! (buffer-snap-box buf) new-snap)
                     (enqueue-syntax-deltas-locked! buf ver new-ver (undo-node-inverse-deltas node))
                     #t)))))))
    (when did? (notify-syntax-fiber! buf))
    did?))

(define (buffer-redo! buf)
  "Step forward along the active child branch in the undo tree. Returns `#t' or `#f'."
  (assert-buffer 'buffer-redo! buf)
  (let ((did?
         (with-buffer-lock buf
           (lambda ()
             (let* ((cur-id (atomic-box-ref (buffer-current-undo-box buf)))
                    (node (hashv-ref (buffer-undo-table buf) cur-id))
                    (cid (undo-node-active-child-id node)))
               (if (not cid)
                   #f
                   (let* ((child (hashv-ref (buffer-undo-table buf) cid))
                          (snap (atomic-box-ref (buffer-snap-box buf)))
                          (ver (buffer-snapshot-version snap))
                          (new-ver (+ ver 1))
                          (new-snap (%make-buffer-snapshot
                                     (buffer-id buf)
                                     new-ver
                                     (undo-node-rope-after child)
                                     (undo-node-fragments-after child)
                                     (buffer-snapshot-language snap)
                                     (buffer-snapshot-syntax-tree snap)
                                     (buffer-snapshot-syntax-version snap))))
                     (atomic-box-set! (buffer-current-undo-box buf) cid)
                     (atomic-box-set! (buffer-snap-box buf) new-snap)
                     (enqueue-syntax-deltas-locked! buf ver new-ver (undo-node-forward-deltas child))
                     #t)))))))
    (when did? (notify-syntax-fiber! buf))
    did?))

(define (buffer-switch-undo-branch! buf child-id)
  "Select CHILD-ID as the active redo branch from the current undo node and step into it."
  (assert-buffer 'buffer-switch-undo-branch! buf)
  (let ((did?
         (with-buffer-lock buf
           (lambda ()
             (let* ((cur-id (atomic-box-ref (buffer-current-undo-box buf)))
                    (node (hashv-ref (buffer-undo-table buf) cur-id)))
               (if (not (memv child-id (undo-node-children-ids node)))
                   #f
                   (let* ((child (hashv-ref (buffer-undo-table buf) child-id))
                          (snap (atomic-box-ref (buffer-snap-box buf)))
                          (ver (buffer-snapshot-version snap))
                          (new-ver (+ ver 1))
                          (new-snap (%make-buffer-snapshot
                                     (buffer-id buf)
                                     new-ver
                                     (undo-node-rope-after child)
                                     (undo-node-fragments-after child)
                                     (buffer-snapshot-language snap)
                                     (buffer-snapshot-syntax-tree snap)
                                     (buffer-snapshot-syntax-version snap))))
                     (set-undo-node-active-child-id! node child-id)
                     (atomic-box-set! (buffer-current-undo-box buf) child-id)
                     (atomic-box-set! (buffer-snap-box buf) new-snap)
                     (enqueue-syntax-deltas-locked! buf ver new-ver (undo-node-forward-deltas child))
                     #t)))))))
    (when did? (notify-syntax-fiber! buf))
    did?))

;;; ============================================================================
;;; 6. Incremental Syntax Maintenance (Synchronous + Coalesced Fiber)
;;; ============================================================================

(define (buffer-set-language! buf lang)
  (assert-buffer 'buffer-set-language! buf)
  (when lang
    (unless (ts-language? lang)
      (raise-assertion-error 'buffer-set-language!
                             (format #f "expected #f or <ts-language>, got ~s" lang))))
  (with-buffer-lock buf
    (lambda ()
      (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
             (new-snap (%make-buffer-snapshot (buffer-id buf)
                                              (buffer-snapshot-version snap)
                                              (buffer-snapshot-rope snap)
                                              (buffer-snapshot-fragments snap)
                                              lang #f -1)))
        (atomic-box-set! (buffer-snap-box buf) new-snap)
        (atomic-box-set! (buffer-syntax-deltas-box buf) '()))))
  (notify-syntax-fiber! buf)
  #t)

(define (collect-contiguous-deltas raw-q from-ver to-ver)
  "Extract an ordered list of `<rope-edit-delta>' stepping contiguously from
FROM-VER to TO-VER, or `#f' if history overflowed or has a gap."
  (cond
   ((= from-ver to-ver) '())
   ((or (eq? raw-q 'overflow) (null? raw-q)) #f)
   (else
    ;; raw-q is stored newest-first; reverse to chronological order
    (let ((entries (reverse raw-q)))
      (let loop ((rest entries) (cur from-ver) (acc '()))
        (cond
         ((= cur to-ver) acc)
         ((null? rest) #f)
         (else
          (let* ((e (car rest))
                 (v0 (car e))
                 (v1 (cadr e))
                 (ds (cddr e)))
            (cond
             ((< v1 cur) (loop (cdr rest) cur acc))
             ((= v0 cur) (loop (cdr rest) v1 (append acc ds)))
             (else #f))))))))))

(define (publish-syntax-tree! buf target-ver new-tree)
  (with-buffer-lock buf
    (lambda ()
      (let ((cur (atomic-box-ref (buffer-snap-box buf))))
        (when (<= (buffer-snapshot-syntax-version cur) target-ver)
          (let ((updated (%make-buffer-snapshot (buffer-snapshot-buffer-id cur)
                                                (buffer-snapshot-version cur)
                                                (buffer-snapshot-rope cur)
                                                (buffer-snapshot-fragments cur)
                                                (buffer-snapshot-language cur)
                                                new-tree
                                                target-ver)))
            (atomic-box-set! (buffer-snap-box buf) updated)
            ;; Prune deltas older than target-ver if queue hasn't overflowed
            (let ((q (atomic-box-ref (buffer-syntax-deltas-box buf))))
              (cond
               ((= (buffer-snapshot-version cur) target-ver)
                (atomic-box-set! (buffer-syntax-deltas-box buf) '()))
               ((pair? q)
                (atomic-box-set! (buffer-syntax-deltas-box buf)
                                 (filter (lambda (e) (> (cadr e) target-ver)) q)))))))))))

(define* (parse-buffer-once! buf parser prev-tree prev-ver
                             #:key (slice-budget-us 500) (cancel? #f))
  (let* ((snap (buffer-snapshot buf))
         (lang (buffer-snapshot-language snap))
         (target-ver (buffer-snapshot-version snap))
         (rope (buffer-snapshot-rope snap)))
    (cond
     ((not lang)
      (values #f prev-tree prev-ver))
     ((and prev-tree (= prev-ver target-ver))
      (values (ok prev-tree) prev-tree prev-ver))
     (else
      (let* ((q (with-buffer-lock buf
                  (lambda () (atomic-box-ref (buffer-syntax-deltas-box buf)))))
             (deltas (and prev-tree
                          (ts-tree-alive? prev-tree)
                          (eq? (ts-tree-language prev-tree) lang)
                          (collect-contiguous-deltas q prev-ver target-ver)))
             (edited-old (and deltas
                              (let ((cp (ts-tree-copy prev-tree)))
                                (for-each (lambda (d) (ts-tree-apply-delta! cp d)) deltas)
                                cp))))
        (let ((res (ts-parse-rope parser rope
                                  #:old-tree edited-old
                                  #:slice-budget-us slice-budget-us
                                  #:cancel? cancel?)))
          (when (ok? res)
            (let ((new-tree (ok-value res)))
              (publish-syntax-tree! buf target-ver new-tree)
              (let ((cb (atomic-box-ref (buffer-syntax-on-change-box buf))))
                (when cb
                  (let ((changed (and edited-old (ts-tree-changed-ranges edited-old new-tree))))
                    (false-if-exception (cb target-ver new-tree changed)))))))
          (when edited-old
            (ts-tree-free! edited-old))
          (if (ok? res)
              (values res (ok-value res) target-ver)
              (values res prev-tree prev-ver))))))))

(define* (buffer-reparse-now! buf #:key (slice-budget-us 1500))
  "Synchronously parse (or incrementally reparse) BUF to its current version and
publish the resulting `<ts-tree>' onto `<buffer-snapshot>'. Returns `(ok <ts-tree>)'
or `(err <kernel-error>)' (or `#f' when no language is attached)."
  (assert-buffer 'buffer-reparse-now! buf)
  (let* ((snap (buffer-snapshot buf))
         (lang (buffer-snapshot-language snap)))
    (if (not lang)
        #f
        (let ((parser (make-ts-parser lang)))
          (let ((res
                 (with-exception-handler
                   (lambda (ex)
                     (ts-parser-free! parser)
                     (raise-exception ex))
                   (lambda ()
                     (call-with-values
                       (lambda ()
                         (parse-buffer-once! buf parser
                                             (buffer-snapshot-syntax-tree snap)
                                             (buffer-snapshot-syntax-version snap)
                                             #:slice-budget-us slice-budget-us))
                       (lambda (r _t _v) r)))
                   #:unwind? #t)))
            (ts-parser-free! parser)
            res)))))

(define (buffer-syntax-fiber-running? buf)
  (assert-buffer 'buffer-syntax-fiber-running? buf)
  (and (atomic-box-ref (buffer-syntax-running-box buf)) #t))

(define* (start-buffer-syntax-fiber! buf #:key (slice-budget-us 500) (on-parse #f))
  "Spawn a coalesced background syntax-maintainer Fiber for BUF.
Must be called inside an active Fibers scheduler. Aborts stale `500 us' parse
slices immediately when newer edits advance `buffer-version'."
  (assert-buffer 'start-buffer-syntax-fiber! buf)
  (require-fibers-scheduler 'start-buffer-syntax-fiber!)
  (when (and on-parse (not (procedure? on-parse)))
    (raise-assertion-error 'start-buffer-syntax-fiber!
                           "on-parse must be #f or a procedure"))
  (if (not (eq? (atomic-box-compare-and-swap! (buffer-syntax-running-box buf) #f #t) #f))
      #f
      (let ((wake-ch (make-channel))
            (stop-ch (make-channel))
            (pending-wake (make-atomic-box #f)))
        (atomic-box-set! (buffer-syntax-stop-box buf) stop-ch)
        (atomic-box-set! (buffer-syntax-on-change-box buf) on-parse)
        (atomic-box-set!
         (buffer-syntax-wake-box buf)
         (lambda ()
           (when (eq? (atomic-box-compare-and-swap! pending-wake #f #t) #f)
             (when (current-scheduler)
               (spawn-fiber (lambda () (put-message wake-ch 'wake)))))))
        (spawn-fiber
         (lambda ()
           (let ((parser (make-ts-parser))
                 (cur-lang #f))
             (define (ensure-lang! lang)
               (when (and lang (not (eq? lang cur-lang)))
                 (ts-parser-set-language! parser lang)
                 (set! cur-lang lang)))
             (with-exception-handler
               (lambda (ex)
                 (ts-parser-free! parser)
                 (atomic-box-set! (buffer-syntax-wake-box buf) #f)
                 (atomic-box-set! (buffer-syntax-running-box buf) #f)
                 (raise-exception ex))
               (lambda ()
                 (let loop ((prev-tree (buffer-snapshot-syntax-tree (buffer-snapshot buf)))
                            (prev-ver  (buffer-snapshot-syntax-version (buffer-snapshot buf))))
                   (atomic-box-set! pending-wake #f)
                   (let* ((snap (buffer-snapshot buf))
                          (lang (buffer-snapshot-language snap))
                          (target-ver (buffer-snapshot-version snap))
                          (stopped? (not (atomic-box-ref (buffer-syntax-running-box buf)))))
                     (cond
                      (stopped?
                       (ts-parser-free! parser))
                      ((and lang (or (not prev-tree) (< prev-ver target-ver)))
                       (ensure-lang! lang)
                       (call-with-values
                         (lambda ()
                           (parse-buffer-once!
                            buf parser prev-tree prev-ver
                            #:slice-budget-us slice-budget-us
                            #:cancel? (lambda ()
                                        (or (not (atomic-box-ref (buffer-syntax-running-box buf)))
                                            (> (buffer-version buf) target-ver)))))
                         (lambda (_res next-tree next-ver)
                           ;; If a newer edit arrived mid-parse, immediately coalesce & reparse
                           (if (and (atomic-box-ref (buffer-syntax-running-box buf))
                                    (> (buffer-version buf) next-ver))
                               (begin
                                 (yield-current-task)
                                 (loop next-tree next-ver))
                               (let ((sig (perform-operation
                                           (choice-operation
                                            (get-operation stop-ch)
                                            (get-operation wake-ch)))))
                                 (if (eq? sig 'stop)
                                     (ts-parser-free! parser)
                                     (loop next-tree next-ver)))))))
                      (else
                       (let ((sig (perform-operation
                                   (choice-operation
                                    (get-operation stop-ch)
                                    (get-operation wake-ch)))))
                         (if (eq? sig 'stop)
                             (ts-parser-free! parser)
                             (loop prev-tree prev-ver))))))))
               #:unwind? #t))))
        #t)))

(define (stop-buffer-syntax-fiber! buf)
  "Signal BUF's background syntax-maintainer Fiber to stop cleanly."
  (assert-buffer 'stop-buffer-syntax-fiber! buf)
  (let ((was-running (atomic-box-swap! (buffer-syntax-running-box buf) #f))
        (stop-ch (atomic-box-swap! (buffer-syntax-stop-box buf) #f)))
    (atomic-box-set! (buffer-syntax-wake-box buf) #f)
    (when (and was-running stop-ch (current-scheduler))
      (spawn-fiber (lambda () (put-message stop-ch 'stop))))
    was-running))
