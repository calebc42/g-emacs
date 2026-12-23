;;; guixmacs --- Transactional Buffer, Biased SumTree Anchors, Undo Tree & Syntax Fiber
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Milestone 1C + Slice H4 hardening over (guixmacs sumtree),
;;; (guixmacs rope), and (guixmacs treesitter):
;;;   - INV-B5: Zero eager (fibers ...) imports (strictly #:autoload)
;;;   - Lock-free atomic-box <buffer-snapshot> publication with Fiber-isolated
;;;     staged nested transactions and prompt-abort cleanup (B-01, M-02)
;;;   - O(1)-depth monotonic integer-tuple locus SumTree with forward sequential
;;;     fragment extension (B-03), cross-buffer <anchor> validation (B-02),
;;;     strict total-order `anchor<?' / `anchor-locus<?' (B-06), and exact
;;;     anchor un-collapse across deletion + undo/redo
;;;   - Persistent branching undo tree with bounded `#:max-undo-entries' (B-06)
;;;   - Language-tagged syntax publication & zero-helper-fiber condition-based
;;;     syntax-maintainer Fiber (B-04, B-05)
;;;   - Lock-free bounded edit-delta ring (`buffer-deltas-since') for DisplayMap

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
  ;; INV-B5: strictly lazy Fibers autoloads (avoid shadowing core `wait')
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers conditions) (make-condition signal-condition! wait-operation)
  #:autoload (fibers operations) (perform-operation)
  #:autoload (fibers scheduler) (current-scheduler yield-current-task)
  #:export (;; Anchors
            <anchor>
            anchor?
            anchor-buffer-id
            anchor-bias
            %anchor-min
            %anchor-max
            buffer-anchor-at
            snapshot-resolve-anchor
            snapshot-resolve-anchor-point
            anchor-locus<?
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
            buffer-deltas-since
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
;;; 1. O(1)-Depth Monotonic Dense Locus Keys & Fragment SumTree (B-03)
;;; ============================================================================

(define %locus-step (ash 1 48))

(define (key<? a b)
  "Strict lexicographic order on signed exact-integer tuples."
  (cond
   ((null? b) #f)
   ((null? a) #t)
   ((< (car a) (car b)) #t)
   ((> (car a) (car b)) #f)
   (else (key<? (cdr a) (cdr b)))))

(define (locus-base-between a b)
  "Return a fresh non-empty base tuple BASE such that for every p >= 1,
A < (append BASE (list (* p %locus-step))) < B. A=#f means -inf; B=#f means +inf.
BOF prepends step negatively by `%locus-step' so tuple depth stays strictly O(1)."
  (cond
   ((and (not a) (not b))
    (list %locus-step))
   ((not a)
    (list (- (car b) %locus-step)))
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

(define-hot-record-type <fragment>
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

(define-hot-record-type <frag-summary>
  (%make-frag-summary visible-bytes min-key max-key)
  frag-summary?
  (visible-bytes frag-summary-visible-bytes)
  (min-key       frag-summary-min-key)
  (max-key       frag-summary-max-key))

(define-once %empty-frag-summary (%make-frag-summary 0 #f #f))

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

(define-once %fragments-spec
  (make-sumtree-spec #:empty-summary %empty-frag-summary
                     #:add-summary frag-summary-add
                     #:item-summary frag-item-summary
                     #:coalesce-items frag-coalesce))

(define-once %empty-fragments-tree (sumtree-empty %fragments-spec))

(define (make-initial-fragments byte-len)
  "Returns `(values frags ext-guard)'."
  (if (<= byte-len 0)
      (values %empty-fragments-tree #f)
      (let ((base (list %locus-step)))
        (values (sumtree-push %empty-fragments-tree
                              (make-fragment base 0 byte-len #t))
                (cons base byte-len)))))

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

(define (fragments-apply-replace ftree start-byte old-end-byte ins-len ext-guard)
  "Apply replacement `[START-BYTE, OLD-END-BYTE)' -> INS-LEN bytes to FTREE in O(log F).
Returns `(values new-ftree new-ext-guard)'. When DEL-LEN == 0 and the immediately
preceding visible fragment matches EXT-GUARD with no right-neighbor key collision,
extends that fragment forward so sequential typing stays F = O(1) (B-03)."
  (let ((del-len (- old-end-byte start-byte)))
    (if (and (= del-len 0) (= ins-len 0))
        (values ftree ext-guard)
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
                      (values (sumtree-concat left+mid right) #f)
                      (let* ((right-min (frag-summary-min-key (sumtree-summary right)))
                             (prev (and (= del-len 0)
                                        (not (sumtree-empty? left+mid))
                                        (sumtree-last-item left+mid)))
                             (can-extend?
                              (and prev
                                   ext-guard
                                   (fragment-visible? prev)
                                   (eq? (fragment-base prev) (car ext-guard))
                                   (= (+ (fragment-start-off prev) (fragment-len prev))
                                      (cdr ext-guard))
                                   (let ((ext-max (frag-byte-key (fragment-base prev)
                                                                 (cdr ext-guard)
                                                                 (- ins-len 1))))
                                     (or (not right-min) (key<? ext-max right-min))))))
                        (if can-extend?
                            (let* ((ext-base (fragment-base prev))
                                   (ext-start (cdr ext-guard))
                                   (new-frag (make-fragment ext-base ext-start ins-len #t)))
                              (values (sumtree-concat (sumtree-push left+mid new-frag) right)
                                      (cons ext-base (+ ext-start ins-len))))
                            (let* ((left-max (frag-summary-max-key (sumtree-summary left+mid)))
                                   (new-base (locus-base-between left-max right-min))
                                   (new-frag (make-fragment new-base 0 ins-len #t)))
                              (values (sumtree-concat (sumtree-push left+mid new-frag) right)
                                      (cons new-base ins-len))))))))))))))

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
                       (max-idx (if (<= k0 0)
                                    0
                                    (if (or (eq? bias 'left) (pair? kr))
                                        (quotient k0 %locus-step)
                                        (quotient (- k0 1) %locus-step))))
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
;;; 2. Cross-Buffer Biased <anchor> Records & Total Ordering (B-02, B-06)
;;; ============================================================================

(define-hot-record-type <anchor>
  (%make-anchor buffer-id kind key bias)
  anchor?
  (buffer-id anchor-buffer-id)
  (kind      anchor-kind)
  (key       anchor-key)
  (bias      anchor-bias))

(define-once %anchor-min (%make-anchor #f 'min #f 'left))
(define-once %anchor-max (%make-anchor #f 'max #f 'right))

(define (assert-anchor who obj)
  (unless (anchor? obj)
    (raise-assertion-error who (format #f "expected <anchor>, got ~s" obj))))

(define (assert-bias who bias)
  (unless (or (eq? bias 'left) (eq? bias 'right))
    (raise-assertion-error who (format #f "bias must be 'left or 'right, got ~s" bias))))

(define (assert-anchor-for-snapshot who snap anchor)
  (assert-anchor who anchor)
  (let ((aid (anchor-buffer-id anchor)))
    (when (and aid (not (= aid (buffer-snapshot-buffer-id snap))))
      (raise-assertion-error
       who
       (format #f "anchor belongs to buffer ~a, cannot resolve against buffer ~a"
               aid (buffer-snapshot-buffer-id snap))))))

(define (anchor-kind-rank a)
  (case (anchor-kind a)
    ((min) 0)
    ((locus) 1)
    ((max) 2)
    (else 3)))

(define (anchor-bias-rank a)
  ;; For the same byte key K (representing byte p):
  ;;   ('locus K 'right) sits immediately before byte p (offset p),
  ;;   ('locus K 'left)  sits immediately after  byte p (offset p + 1).
  ;; Therefore (K, 'right) < (K, 'left).
  (if (eq? (anchor-bias a) 'right) 0 1))

(define (anchor-locus<? a b)
  "Strict total order on `<anchor>' records:
'min < ('locus K 'right) < ('locus K 'left) < 'max (ordered by `key<?' on K)."
  (assert-anchor 'anchor-locus<? a)
  (assert-anchor 'anchor-locus<? b)
  (let ((aid (anchor-buffer-id a))
        (bid (anchor-buffer-id b)))
    (when (and aid bid (not (= aid bid)))
      (raise-assertion-error
       'anchor-locus<?
       (format #f "cannot compare anchors from different buffers (~a vs ~a)" aid bid))))
  (let ((ra (anchor-kind-rank a))
        (rb (anchor-kind-rank b)))
    (cond
     ((< ra rb) #t)
     ((> ra rb) #f)
     ((not (= ra 1)) #f) ; both 'min or both 'max
     (else
      (let ((ka (anchor-key a))
            (kb (anchor-key b)))
        (cond
         ((key<? ka kb) #t)
         ((key<? kb ka) #f)
         (else (< (anchor-bias-rank a) (anchor-bias-rank b)))))))))

;;; ============================================================================
;;; 3. Buffer Snapshots, Undo Nodes & Buffer Records
;;; ============================================================================

(define-hot-record-type <buffer-snapshot>
  (%make-buffer-snapshot buffer-id version rope fragments language syntax-tree syntax-version)
  buffer-snapshot?
  (buffer-id      buffer-snapshot-buffer-id)
  (version        buffer-snapshot-version)
  (rope           buffer-snapshot-rope)
  (fragments      buffer-snapshot-fragments)
  (language       buffer-snapshot-language)
  (syntax-tree    buffer-snapshot-syntax-tree)
  (syntax-version buffer-snapshot-syntax-version))

(define-hot-record-type <undo-node>
  (%make-undo-node id parent-id children-ids active-child-id
                   version-before version-after
                   rope-before fragments-before
                   rope-after fragments-after
                   forward-deltas inverse-deltas label)
  undo-node?
  (id               undo-node-id)
  (parent-id        undo-node-parent-id set-undo-node-parent-id!)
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

(define-hot-record-type <buffer>
  (%make-buffer id name-box lock snap-box
                undo-table next-undo-id-box current-undo-box
                undo-root-id-box undo-count-box max-undo-entries
                ext-guard-box
                ;; Fiber-isolated staged transaction gate (B-01)
                tx-owner-box tx-stack-box tx-staged-snap-box tx-wait-cond-box
                ;; Syntax maintenance & DisplayMap delta ring (B-04, B-05, H5)
                syntax-deltas-box syntax-session-box display-deltas-box)
  buffer?
  (id                 buffer-id)
  (name-box           buffer-name-box)
  (lock               buffer-lock)
  (snap-box           buffer-snap-box)
  (undo-table         buffer-undo-table)
  (next-undo-id-box   buffer-next-undo-id-box)
  (current-undo-box   buffer-current-undo-box)
  (undo-root-id-box   buffer-undo-root-id-box)
  (undo-count-box     buffer-undo-count-box)
  (max-undo-entries   buffer-max-undo-entries)
  (ext-guard-box      buffer-ext-guard-box)
  (tx-owner-box       buffer-tx-owner-box)
  (tx-stack-box       buffer-tx-stack-box)
  (tx-staged-snap-box buffer-tx-staged-snap-box)
  (tx-wait-cond-box   buffer-tx-wait-cond-box)
  (syntax-deltas-box  buffer-syntax-deltas-box)
  (syntax-session-box buffer-syntax-session-box)
  (display-deltas-box buffer-display-deltas-box))

(define-once %next-buffer-id (make-atomic-box 0))
(define-once %tx-owner-token (make-parameter #f))
(define %max-queued-syntax-deltas 256)
(define %max-display-deltas 512)
(define %display-deltas-trim-slack 64)
(define %default-max-undo-entries 10000)

(define (assert-buffer who obj)
  (unless (buffer? obj)
    (raise-assertion-error who (format #f "expected <buffer>, got ~s" obj))))

(define (with-buffer-lock buf thunk)
  "Delegates to Fibers-safe `with-nonblocking-lock' (CAS + deferred eval-cancel)."
  (with-nonblocking-lock (buffer-lock buf) thunk))

(define* (make-buffer #:optional (initial-text "")
                      #:key (name "*scratch*") (language #f)
                      (max-undo-entries %default-max-undo-entries))
  "Create a new transactional `<buffer>' initialized with INITIAL-TEXT
(string, bytevector, or `<rope>'). MAX-UNDO-ENTRIES defaults to 10000 (`#f'
for unbounded, `0' to disable undo recording)."
  (when language
    (unless (ts-language? language)
      (raise-assertion-error 'make-buffer
                             (format #f "language must be #f or <ts-language>, got ~s" language))))
  (when max-undo-entries
    (unless (exact-nonneg-int? max-undo-entries)
      (raise-assertion-error
       'make-buffer
       (format #f "max-undo-entries must be #f or non-negative exact integer, got ~s"
               max-undo-entries))))
  (let* ((id (atomic-next-id! %next-buffer-id))
         (rope (cond
                ((rope? initial-text) initial-text)
                ((string? initial-text) (string->rope initial-text))
                ((bytevector? initial-text) (bytevector->rope initial-text))
                (else
                 (raise-assertion-error
                  'make-buffer
                  (format #f "initial-text must be string, bytevector, or rope, got ~s"
                          initial-text))))))
    (let-values (((frags ext-guard) (make-initial-fragments (rope-byte-length rope))))
      (let* ((snap (%make-buffer-snapshot id 0 rope frags language #f -1))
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
                      (make-atomic-box 0)
                      max-undo-entries
                      (make-atomic-box ext-guard)
                      (make-atomic-box #f)
                      (make-atomic-box '())
                      (make-atomic-box #f)
                      (make-atomic-box #f)
                      (make-atomic-box '())
                      (make-atomic-box #f)
                      (make-atomic-box (cons 0 '())))))))

(define (buffer-name buf)
  (assert-buffer 'buffer-name buf)
  (atomic-box-ref (buffer-name-box buf)))

(define (buffer-snapshot buf)
  "Lock-free O(1) read of the current `<buffer-snapshot>'. Returns the staged
snapshot to the Fiber owning an active transaction, and the committed MVCC
snapshot to all other Fibers."
  (assert-buffer 'buffer-snapshot buf)
  (let ((tok (%tx-owner-token)))
    (if (and tok (eq? tok (atomic-box-ref (buffer-tx-owner-box buf))))
        (or (atomic-box-ref (buffer-tx-staged-snap-box buf))
            (atomic-box-ref (buffer-snap-box buf)))
        (atomic-box-ref (buffer-snap-box buf)))))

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
;;; 4. Anchor Creation & O(log F) Resolution (B-02, B-06)
;;; ============================================================================

(define* (buffer-anchor-at target byte-off #:optional (bias 'right))
  "Create a biased `<anchor>' (`'left' or `'right') at UTF-8 boundary BYTE-OFF
in TARGET (`<buffer>' or `<buffer-snapshot>')."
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
    (unless (rope-valid-char-boundary? rope byte-off)
      (raise-assertion-error
       'buffer-anchor-at
       (format #f "byte offset ~a splits a multi-byte UTF-8 codepoint" byte-off)))
    (let ((frags (buffer-snapshot-fragments snap))
          (bid (buffer-snapshot-buffer-id snap)))
      (if (eq? bias 'left)
          (if (= byte-off 0)
              %anchor-min
              (%make-anchor bid 'locus (fragments-byte-key-at frags (- byte-off 1)) 'left))
          (if (= byte-off total)
              %anchor-max
              (%make-anchor bid 'locus (fragments-byte-key-at frags byte-off) 'right))))))

(define (snapshot-resolve-anchor target anchor)
  "Resolve ANCHOR to its exact current byte offset in TARGET (`<buffer-snapshot>' or `<buffer>')
in O(log F). Rejects anchors belonging to a different buffer."
  (assert-anchor 'snapshot-resolve-anchor anchor)
  (let* ((snap (cond
                ((buffer-snapshot? target) target)
                ((buffer? target) (buffer-snapshot target))
                (else (raise-assertion-error
                       'snapshot-resolve-anchor
                       (format #f "expected <buffer> or <buffer-snapshot>, got ~s" target))))))
    (assert-anchor-for-snapshot 'snapshot-resolve-anchor snap anchor)
    (let ((kind (anchor-kind anchor)))
      (cond
       ((eq? kind 'min) 0)
       ((eq? kind 'max) (rope-byte-length (buffer-snapshot-rope snap)))
       (else
        (fragments-resolve-key (buffer-snapshot-fragments snap)
                               (anchor-key anchor)
                               (anchor-bias anchor)))))))

(define (snapshot-resolve-anchor-point target anchor)
  "Resolve ANCHOR to `(row . col-bytes)' in TARGET."
  (let* ((snap (if (buffer? target) (buffer-snapshot target) target))
         (off (snapshot-resolve-anchor snap anchor)))
    (call-with-values
      (lambda () (rope-byte->point (buffer-snapshot-rope snap) off))
      cons)))

(define (anchor<? target a b)
  "Strict total order on anchors A and B resolved against TARGET (`<buffer>' or
`<buffer-snapshot>'), breaking equal-offset ties via `anchor-locus<?'."
  (let* ((snap (cond
                ((buffer-snapshot? target) target)
                ((buffer? target) (buffer-snapshot target))
                (else (raise-assertion-error
                       'anchor<?
                       (format #f "expected <buffer> or <buffer-snapshot>, got ~s" target)))))
         (pa (snapshot-resolve-anchor snap a))
         (pb (snapshot-resolve-anchor snap b)))
    (cond
     ((< pa pb) #t)
     ((> pa pb) #f)
     (else (anchor-locus<? a b)))))

;;; ============================================================================
;;; 5. Edits, Staged Nested Transactions, Delta Rings & Bounded Undo Tree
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

(define (enqueue-display-deltas-locked! buf from-ver to-ver deltas)
  ;; Bounded ring of newest %max-display-deltas entries (immutable list for lock-free reads).
  (let* ((cur (atomic-box-ref (buffer-display-deltas-box buf)))
         (cnt (+ (car cur) 1))
         (lst (cons (cons* from-ver to-ver deltas) (cdr cur))))
    (if (> cnt (+ %max-display-deltas %display-deltas-trim-slack))
        (atomic-box-set! (buffer-display-deltas-box buf)
                         (cons %max-display-deltas (take lst %max-display-deltas)))
        (atomic-box-set! (buffer-display-deltas-box buf)
                         (cons cnt lst)))))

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
             ((<= v1 cur) (loop (cdr rest) cur acc))
             ((= v0 cur) (loop (cdr rest) v1 (append acc ds)))
             (else #f))))))))))

(define (buffer-deltas-since buf from-ver to-ver)
  "Lock-free O(dV) extraction of contiguous `<rope-edit-delta>'s between
FROM-VER and TO-VER from BUF's bounded display delta ring, or `#f' if
history wrapped past FROM-VER."
  (assert-buffer 'buffer-deltas-since buf)
  (unless (exact-nonneg-int? from-ver)
    (raise-assertion-error 'buffer-deltas-since
                           (format #f "from-ver must be non-negative exact integer, got ~s" from-ver)))
  (unless (and (exact-nonneg-int? to-ver) (>= to-ver from-ver))
    (raise-assertion-error 'buffer-deltas-since
                           (format #f "to-ver must be exact integer >= ~a, got ~s" from-ver to-ver)))
  (collect-contiguous-deltas (cdr (atomic-box-ref (buffer-display-deltas-box buf)))
                             from-ver to-ver))

(define (notify-syntax-fiber! buf)
  (let ((sess (atomic-box-ref (buffer-syntax-session-box buf))))
    (when sess
      (let ((c (atomic-box-ref (vector-ref sess 1))))
        (when c
          (false-if-exception (signal-condition! c)))))))

(define (signal-tx-waiters! wait-cond)
  (when wait-cond
    (false-if-exception (signal-condition! wait-cond))))

(define (wait-outside-lock-for-tx! wait-cond)
  (if wait-cond
      (perform-operation (wait-operation wait-cond))
      (usleep 100)))

(define (ensure-tx-wait-cond-locked! buf)
  (let ((c (atomic-box-ref (buffer-tx-wait-cond-box buf))))
    (cond
     (c c)
     ((current-scheduler)
      (let ((nc (make-condition)))
        (atomic-box-set! (buffer-tx-wait-cond-box buf) nc)
        nc))
     (else #f))))

(define (delete-undo-subtree-locked! tbl nid)
  (let ((node (hashv-ref tbl nid)))
    (if (not node)
        0
        (let ((sub-removed
               (let lp ((cids (undo-node-children-ids node)) (acc 0))
                 (if (null? cids)
                     acc
                     (lp (cdr cids) (+ acc (delete-undo-subtree-locked! tbl (car cids))))))))
          (hashv-remove! tbl nid)
          (+ 1 sub-removed)))))

(define (find-path-child-of-root-locked tbl root-id cur-id)
  (if (= cur-id root-id)
      #f
      (let loop ((nid cur-id))
        (let* ((n (hashv-ref tbl nid))
               (pid (and n (undo-node-parent-id n))))
          (cond
           ((not pid) #f)
           ((= pid root-id) nid)
           (else (loop pid)))))))

(define (prune-undo-table-locked! buf)
  (let ((max-entries (buffer-max-undo-entries buf)))
    (when (and max-entries (> max-entries 0))
      (let ((tbl (buffer-undo-table buf))
            (cnt-box (buffer-undo-count-box buf)))
        (let loop ()
          (let ((cnt (atomic-box-ref cnt-box)))
            (when (> cnt max-entries)
              (let* ((root-id (atomic-box-ref (buffer-undo-root-id-box buf)))
                     (cur-id (atomic-box-ref (buffer-current-undo-box buf)))
                     (root (hashv-ref tbl root-id))
                     (kids (and root (undo-node-children-ids root))))
                (cond
                 ((or (not root) (null? kids)) #f)
                 ;; O(1) linear fast path: advance root along its sole child
                 ((and (not (= root-id cur-id)) (null? (cdr kids)))
                  (let* ((sole (car kids))
                         (sole-node (hashv-ref tbl sole)))
                    (set-undo-node-parent-id! sole-node #f)
                    (hashv-remove! tbl root-id)
                    (atomic-box-set! (buffer-undo-root-id-box buf) sole)
                    (atomic-box-set! cnt-box (- cnt 1))
                    (loop)))
                 ;; Branching fallback: prune oldest off-path branch from root
                 (else
                  (let* ((path-child (find-path-child-of-root-locked tbl root-id cur-id))
                         (active-child (undo-node-active-child-id root))
                         (victim
                          (or (find (lambda (cid)
                                      (and (not (eqv? cid path-child))
                                           (not (eqv? cid active-child))))
                                    kids)
                              (find (lambda (cid) (not (eqv? cid path-child))) kids))))
                    (if victim
                        (let ((rem (delv victim kids)))
                          (set-undo-node-children-ids! root rem)
                          (when (eqv? active-child victim)
                            (set-undo-node-active-child-id!
                             root (and (pair? rem) (last rem))))
                          (let ((removed (delete-undo-subtree-locked! tbl victim)))
                            (atomic-box-set! cnt-box (max 0 (- cnt removed))))
                          (loop))
                        (when (and path-child (not (= root-id cur-id)))
                          (let ((pnode (hashv-ref tbl path-child)))
                            (set-undo-node-parent-id! pnode #f)
                            (hashv-remove! tbl root-id)
                            (atomic-box-set! (buffer-undo-root-id-box buf) path-child)
                            (atomic-box-set! cnt-box (- cnt 1))
                            (loop)))))))))))))))

(define (commit-undo-node-locked! buf ver-before ver-after
                                  rope-before frags-before
                                  rope-after frags-after
                                  fwd-deltas inv-deltas label)
  (let ((max-entries (buffer-max-undo-entries buf)))
    (if (and max-entries (= max-entries 0))
        #f
        (let* ((parent-id (atomic-box-ref (buffer-current-undo-box buf)))
               (parent (hashv-ref (buffer-undo-table buf) parent-id))
               (nid (atomic-next-id! (buffer-next-undo-id-box buf)))
               (node (%make-undo-node nid parent-id '() #f
                                      ver-before ver-after
                                      rope-before frags-before
                                      rope-after frags-after
                                      fwd-deltas inv-deltas label)))
          (hashv-set! (buffer-undo-table buf) nid node)
          (let ((cnt-box (buffer-undo-count-box buf)))
            (atomic-box-set! cnt-box (+ (atomic-box-ref cnt-box) 1)))
          (set-undo-node-children-ids! parent
                                       (append (undo-node-children-ids parent) (list nid)))
          (set-undo-node-active-child-id! parent nid)
          (atomic-box-set! (buffer-current-undo-box buf) nid)
          (prune-undo-table-locked! buf)
          nid))))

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
    (let loop ()
      (let-values (((status v1 v2)
                    (with-buffer-lock buf
                      (lambda ()
                        (let ((owner (atomic-box-ref (buffer-tx-owner-box buf)))
                              (my-tok (%tx-owner-token)))
                          (cond
                           ;; Another Fiber holds the transaction gate: wait outside lock
                           ((and owner (not (eq? owner my-tok)))
                            (values 'wait (ensure-tx-wait-cond-locked! buf) #f))
                           ;; Owning Fiber inside an active staged transaction (B-01)
                           ((and owner (eq? owner my-tok))
                            (let* ((stack (atomic-box-ref (buffer-tx-stack-box buf)))
                                   (top (car stack))
                                   (rope (vector-ref top 0))
                                   (frags (vector-ref top 1))
                                   (staged (atomic-box-ref (buffer-tx-staged-snap-box buf)))
                                   (ins-len (rope-byte-length rep-rope)))
                              (let-values (((new-rope delta)
                                            (rope-replace/delta rope start-byte old-end-byte rep-rope)))
                                (let-values (((new-frags new-guard)
                                              (fragments-apply-replace
                                               frags start-byte old-end-byte ins-len
                                               (atomic-box-ref (buffer-ext-guard-box buf)))))
                                  (let* ((inv-delta (invert-rope-delta delta))
                                         (new-staged (%make-buffer-snapshot
                                                      (buffer-id buf)
                                                      (buffer-snapshot-version staged)
                                                      new-rope
                                                      new-frags
                                                      (buffer-snapshot-language staged)
                                                      (buffer-snapshot-syntax-tree staged)
                                                      (buffer-snapshot-syntax-version staged))))
                                    (vector-set! top 0 new-rope)
                                    (vector-set! top 1 new-frags)
                                    (vector-set! top 2 (cons delta (vector-ref top 2)))
                                    (vector-set! top 3 (cons inv-delta (vector-ref top 3)))
                                    (vector-set! top 4 #t)
                                    (atomic-box-set! (buffer-ext-guard-box buf) new-guard)
                                    (atomic-box-set! (buffer-tx-staged-snap-box buf) new-staged)
                                    (values 'staged new-staged delta))))))
                           ;; Standalone edit (no active transaction)
                           (else
                            (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
                                   (rope (buffer-snapshot-rope snap))
                                   (frags (buffer-snapshot-fragments snap))
                                   (ver (buffer-snapshot-version snap))
                                   (ins-len (rope-byte-length rep-rope)))
                              (let-values (((new-rope delta)
                                            (rope-replace/delta rope start-byte old-end-byte rep-rope)))
                                (let-values (((new-frags new-guard)
                                              (fragments-apply-replace
                                               frags start-byte old-end-byte ins-len
                                               (atomic-box-ref (buffer-ext-guard-box buf)))))
                                  (let* ((new-ver (+ ver 1))
                                         (inv-delta (invert-rope-delta delta))
                                         (new-snap (%make-buffer-snapshot
                                                    (buffer-id buf)
                                                    new-ver
                                                    new-rope
                                                    new-frags
                                                    (buffer-snapshot-language snap)
                                                    (buffer-snapshot-syntax-tree snap)
                                                    (buffer-snapshot-syntax-version snap))))
                                    (atomic-box-set! (buffer-ext-guard-box buf) new-guard)
                                    (atomic-box-set! (buffer-snap-box buf) new-snap)
                                    (enqueue-syntax-deltas-locked! buf ver new-ver (list delta))
                                    (enqueue-display-deltas-locked! buf ver new-ver (list delta))
                                    (commit-undo-node-locked! buf ver new-ver
                                                              rope frags new-rope new-frags
                                                              (list delta) (list inv-delta) 'edit)
                                    (values 'committed new-snap delta))))))))))))
        (cond
         ((eq? status 'wait)
          (wait-outside-lock-for-tx! v1)
          (loop))
         ((eq? status 'committed)
          (notify-syntax-fiber! buf)
          (values v1 v2))
         (else
          (values v1 v2)))))))

(define (buffer-insert! buf byte-off text)
  "Insert TEXT (string, bytevector, or `<rope>') at BYTE-OFF in BUF."
  (buffer-replace! buf byte-off byte-off text))

(define (buffer-delete! buf start-byte end-byte)
  "Delete `[START-BYTE, END-BYTE)' from BUF."
  (buffer-replace! buf start-byte end-byte rope-empty))

(define* (call-with-buffer-transaction buf thunk #:key (label 'transaction))
  "Group all edits inside THUNK into a single atomic MVCC commit & undo step
(supports Fiber isolation, nested rollback on caught inner exceptions, and
prompt-abort cleanup via `call-with-eval-cleanup')."
  (assert-buffer 'call-with-buffer-transaction buf)
  (unless (procedure? thunk)
    (raise-assertion-error 'call-with-buffer-transaction
                           (format #f "expected thunk procedure, got ~s" thunk)))
  (let* ((existing-tok (%tx-owner-token))
         (my-tok (or existing-tok (list 'tx-owner))))
    ;; Frame layout: #(cur-rope cur-frags rev-fwd-deltas inv-deltas mutated? label
    ;;                 base-rope base-frags base-staged-snap base-ext-guard)
    (let acquire ()
      (let-values (((status wait-cond outermost?)
                    (with-buffer-lock buf
                      (lambda ()
                        (let ((owner (atomic-box-ref (buffer-tx-owner-box buf))))
                          (cond
                           ((and owner (not (eq? owner my-tok)))
                            (values 'wait (ensure-tx-wait-cond-locked! buf) #f))
                           ((not owner)
                            (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
                                   (rope (buffer-snapshot-rope snap))
                                   (frags (buffer-snapshot-fragments snap))
                                   (guard (atomic-box-ref (buffer-ext-guard-box buf)))
                                   (frame (vector rope frags '() '() #f label
                                                  rope frags snap guard)))
                              (atomic-box-set! (buffer-tx-owner-box buf) my-tok)
                              (atomic-box-set! (buffer-tx-stack-box buf) (list frame))
                              (atomic-box-set! (buffer-tx-staged-snap-box buf) snap)
                              (values 'ok #f #t)))
                           (else
                            ;; Nested transaction on the owning Fiber
                            (let* ((stack (atomic-box-ref (buffer-tx-stack-box buf)))
                                   (outer (car stack))
                                   (rope (vector-ref outer 0))
                                   (frags (vector-ref outer 1))
                                   (staged (atomic-box-ref (buffer-tx-staged-snap-box buf)))
                                   (guard (atomic-box-ref (buffer-ext-guard-box buf)))
                                   (frame (vector rope frags '() '() #f label
                                                  rope frags staged guard)))
                              (atomic-box-set! (buffer-tx-stack-box buf) (cons frame stack))
                              (values 'ok #f #f)))))))))
        (if (eq? status 'wait)
            (begin
              (wait-outside-lock-for-tx! wait-cond)
              (acquire))
            (let ((settled? #f))
              (define (rollback-frame!)
                (unless settled?
                  (set! settled? #t)
                  (let ((wcond
                         (with-buffer-lock buf
                           (lambda ()
                             (let ((stack (atomic-box-ref (buffer-tx-stack-box buf))))
                               (if (null? stack)
                                   #f
                                   (let ((top (car stack))
                                         (rest (cdr stack)))
                                     (atomic-box-set! (buffer-ext-guard-box buf)
                                                      (vector-ref top 9))
                                     (if (or outermost? (null? rest))
                                         (begin
                                           (atomic-box-set! (buffer-tx-stack-box buf) '())
                                           (atomic-box-set! (buffer-tx-staged-snap-box buf) #f)
                                           (atomic-box-set! (buffer-tx-owner-box buf) #f)
                                           (atomic-box-swap! (buffer-tx-wait-cond-box buf) #f))
                                         (begin
                                           (atomic-box-set! (buffer-tx-stack-box buf) rest)
                                           (atomic-box-set! (buffer-tx-staged-snap-box buf)
                                                            (vector-ref top 8))
                                           #f)))))))))
                    (signal-tx-waiters! wcond))))

              (define (commit-frame!)
                (unless settled?
                  (set! settled? #t)
                  (let-values (((notify? wcond)
                                (with-buffer-lock buf
                                  (lambda ()
                                    (let* ((stack (atomic-box-ref (buffer-tx-stack-box buf)))
                                           (top (car stack))
                                           (rest (cdr stack))
                                           (mutated? (vector-ref top 4)))
                                      (if (or outermost? (null? rest))
                                          (begin
                                            (atomic-box-set! (buffer-tx-stack-box buf) '())
                                            (atomic-box-set! (buffer-tx-staged-snap-box buf) #f)
                                            (atomic-box-set! (buffer-tx-owner-box buf) #f)
                                            (let ((wc (atomic-box-swap! (buffer-tx-wait-cond-box buf) #f)))
                                              (if (not mutated?)
                                                  (values #f wc)
                                                  (let* ((cur (atomic-box-ref (buffer-snap-box buf)))
                                                         (ver (buffer-snapshot-version cur))
                                                         (new-ver (+ ver 1))
                                                         (new-rope (vector-ref top 0))
                                                         (new-frags (vector-ref top 1))
                                                         (fwd-deltas (reverse (vector-ref top 2)))
                                                         (inv-deltas (vector-ref top 3))
                                                         (new-snap (%make-buffer-snapshot
                                                                    (buffer-id buf)
                                                                    new-ver
                                                                    new-rope
                                                                    new-frags
                                                                    (buffer-snapshot-language cur)
                                                                    (buffer-snapshot-syntax-tree cur)
                                                                    (buffer-snapshot-syntax-version cur))))
                                                    (atomic-box-set! (buffer-snap-box buf) new-snap)
                                                    (enqueue-syntax-deltas-locked! buf ver new-ver fwd-deltas)
                                                    (enqueue-display-deltas-locked! buf ver new-ver fwd-deltas)
                                                    (commit-undo-node-locked!
                                                     buf ver new-ver
                                                     (vector-ref top 6) (vector-ref top 7)
                                                     new-rope new-frags
                                                     fwd-deltas inv-deltas (vector-ref top 5))
                                                    (values #t wc)))))
                                          ;; Merge inner frame into enclosing frame
                                          (let ((outer (car rest)))
                                            (when mutated?
                                              (vector-set! outer 0 (vector-ref top 0))
                                              (vector-set! outer 1 (vector-ref top 1))
                                              (vector-set! outer 2
                                                           (append (vector-ref top 2)
                                                                   (vector-ref outer 2)))
                                              (vector-set! outer 3
                                                           (append (vector-ref top 3)
                                                                   (vector-ref outer 3)))
                                              (vector-set! outer 4 #t))
                                            (atomic-box-set! (buffer-tx-stack-box buf) rest)
                                            (values #f #f))))))))
                    (signal-tx-waiters! wcond)
                    (when notify?
                      (notify-syntax-fiber! buf)))))

              (call-with-eval-cleanup
               rollback-frame!
               (lambda ()
                 (parameterize ((%tx-owner-token my-tok))
                   (with-exception-handler
                     (lambda (ex)
                       (rollback-frame!)
                       (raise-exception ex))
                     (lambda ()
                       (call-with-values thunk
                         (lambda vals
                           (commit-frame!)
                           (apply values vals))))
                     #:unwind? #t))))))))))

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

(define (call-outside-tx-locked who buf body-locked)
  ;; Wait if another Fiber owns BUF's transaction gate; reject if called inside own tx.
  (let loop ()
    (let-values (((status val)
                  (with-buffer-lock buf
                    (lambda ()
                      (let ((owner (atomic-box-ref (buffer-tx-owner-box buf)))
                            (my-tok (%tx-owner-token)))
                        (cond
                         ((and owner (eq? owner my-tok))
                          (raise-assertion-error
                           who
                           "operation is forbidden inside an active buffer transaction"))
                         (owner
                          (values 'wait (ensure-tx-wait-cond-locked! buf)))
                         (else
                          (values 'ok (body-locked)))))))))
      (if (eq? status 'wait)
          (begin
            (wait-outside-lock-for-tx! val)
            (loop))
          val))))

(define (buffer-undo! buf)
  "Step back one node in the branching undo tree. Returns `#t' on undo, `#f' at root."
  (assert-buffer 'buffer-undo! buf)
  (let ((did?
         (call-outside-tx-locked
          'buffer-undo! buf
          (lambda ()
            (let* ((cur-id (atomic-box-ref (buffer-current-undo-box buf)))
                   (node (hashv-ref (buffer-undo-table buf) cur-id))
                   (pid (undo-node-parent-id node)))
              (if (not pid)
                  #f
                  (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
                         (ver (buffer-snapshot-version snap))
                         (new-ver (+ ver 1))
                         (inv-deltas (undo-node-inverse-deltas node))
                         (new-snap (%make-buffer-snapshot
                                    (buffer-id buf)
                                    new-ver
                                    (undo-node-rope-before node)
                                    (undo-node-fragments-before node)
                                    (buffer-snapshot-language snap)
                                    (buffer-snapshot-syntax-tree snap)
                                    (buffer-snapshot-syntax-version snap))))
                    (atomic-box-set! (buffer-ext-guard-box buf) #f)
                    (atomic-box-set! (buffer-current-undo-box buf) pid)
                    (atomic-box-set! (buffer-snap-box buf) new-snap)
                    (enqueue-syntax-deltas-locked! buf ver new-ver inv-deltas)
                    (enqueue-display-deltas-locked! buf ver new-ver inv-deltas)
                    #t)))))))
    (when did? (notify-syntax-fiber! buf))
    did?))

(define (buffer-redo! buf)
  "Step forward along the active child branch in the undo tree. Returns `#t' or `#f'."
  (assert-buffer 'buffer-redo! buf)
  (let ((did?
         (call-outside-tx-locked
          'buffer-redo! buf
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
                         (fwd-deltas (undo-node-forward-deltas child))
                         (new-snap (%make-buffer-snapshot
                                    (buffer-id buf)
                                    new-ver
                                    (undo-node-rope-after child)
                                    (undo-node-fragments-after child)
                                    (buffer-snapshot-language snap)
                                    (buffer-snapshot-syntax-tree snap)
                                    (buffer-snapshot-syntax-version snap))))
                    (atomic-box-set! (buffer-ext-guard-box buf) #f)
                    (atomic-box-set! (buffer-current-undo-box buf) cid)
                    (atomic-box-set! (buffer-snap-box buf) new-snap)
                    (enqueue-syntax-deltas-locked! buf ver new-ver fwd-deltas)
                    (enqueue-display-deltas-locked! buf ver new-ver fwd-deltas)
                    #t)))))))
    (when did? (notify-syntax-fiber! buf))
    did?))

(define (buffer-switch-undo-branch! buf child-id)
  "Select CHILD-ID as the active redo branch from the current undo node and step into it."
  (assert-buffer 'buffer-switch-undo-branch! buf)
  (let ((did?
         (call-outside-tx-locked
          'buffer-switch-undo-branch! buf
          (lambda ()
            (let* ((cur-id (atomic-box-ref (buffer-current-undo-box buf)))
                   (node (hashv-ref (buffer-undo-table buf) cur-id)))
              (if (not (memv child-id (undo-node-children-ids node)))
                  #f
                  (let* ((child (hashv-ref (buffer-undo-table buf) child-id))
                         (snap (atomic-box-ref (buffer-snap-box buf)))
                         (ver (buffer-snapshot-version snap))
                         (new-ver (+ ver 1))
                         (fwd-deltas (undo-node-forward-deltas child))
                         (new-snap (%make-buffer-snapshot
                                    (buffer-id buf)
                                    new-ver
                                    (undo-node-rope-after child)
                                    (undo-node-fragments-after child)
                                    (buffer-snapshot-language snap)
                                    (buffer-snapshot-syntax-tree snap)
                                    (buffer-snapshot-syntax-version snap))))
                    (atomic-box-set! (buffer-ext-guard-box buf) #f)
                    (set-undo-node-active-child-id! node child-id)
                    (atomic-box-set! (buffer-current-undo-box buf) child-id)
                    (atomic-box-set! (buffer-snap-box buf) new-snap)
                    (enqueue-syntax-deltas-locked! buf ver new-ver fwd-deltas)
                    (enqueue-display-deltas-locked! buf ver new-ver fwd-deltas)
                    #t)))))))
    (when did? (notify-syntax-fiber! buf))
    did?))

;;; ============================================================================
;;; 6. Language-Tagged Syntax Maintenance & Condition-Based Fiber (B-04, B-05)
;;; ============================================================================

(define (buffer-set-language! buf lang)
  (assert-buffer 'buffer-set-language! buf)
  (when lang
    (unless (ts-language? lang)
      (raise-assertion-error 'buffer-set-language!
                             (format #f "expected #f or <ts-language>, got ~s" lang))))
  (call-outside-tx-locked
   'buffer-set-language! buf
   (lambda ()
     (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
            (ver (buffer-snapshot-version snap))
            (new-ver (+ ver 1))
            (new-snap (%make-buffer-snapshot (buffer-id buf)
                                             new-ver
                                             (buffer-snapshot-rope snap)
                                             (buffer-snapshot-fragments snap)
                                             lang #f -1)))
       (atomic-box-set! (buffer-snap-box buf) new-snap)
       (atomic-box-set! (buffer-syntax-deltas-box buf) '())
       (enqueue-display-deltas-locked! buf ver new-ver '()))))
  (notify-syntax-fiber! buf)
  #t)

(define (publish-syntax-tree! buf target-ver lang new-tree)
  (with-buffer-lock buf
    (lambda ()
      (let ((cur (atomic-box-ref (buffer-snap-box buf))))
        (if (and (eq? (buffer-snapshot-language cur) lang)
                 (<= (buffer-snapshot-syntax-version cur) target-ver))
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
                                   (filter (lambda (e) (> (cadr e) target-ver)) q)))))
              #t)
            #f)))))

(define* (parse-buffer-once! buf parser prev-tree prev-ver
                             #:key (slice-budget-us 500) (cancel? #f) (on-parse #f))
  ;; Always read the committed snapshot directly (background syntax Fiber never sees staged edits).
  (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
         (lang (buffer-snapshot-language snap))
         (target-ver (buffer-snapshot-version snap))
         (rope (buffer-snapshot-rope snap)))
    (cond
     ((not lang)
      (values #f #f -1))
     ((and prev-tree
           (ts-tree-alive? prev-tree)
           (eq? (ts-tree-language prev-tree) lang)
           (= prev-ver target-ver))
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
        (let ((cleanup-edited!
               (lambda ()
                 (when edited-old
                   (ts-tree-free! edited-old)
                   (set! edited-old #f)))))
          (with-exception-handler
            (lambda (ex)
              (cleanup-edited!)
              (raise-exception ex))
            (lambda ()
              (let ((res (ts-parse-rope parser rope
                                        #:old-tree edited-old
                                        #:slice-budget-us slice-budget-us
                                        #:cancel? cancel?)))
                (let ((published?
                       (and (ok? res)
                            (publish-syntax-tree! buf target-ver lang (ok-value res)))))
                  (when (and published? on-parse)
                    (let* ((new-tree (ok-value res))
                           (changed (and edited-old
                                         (ts-tree-changed-ranges edited-old new-tree))))
                      (false-if-exception (on-parse target-ver new-tree changed))))
                  (cleanup-edited!)
                  (cond
                   (published?
                    (values res (ok-value res) target-ver))
                   ((ok? res)
                    ;; Language changed or newer tree won the race; discard stale tree
                    (ts-tree-free! (ok-value res))
                    (values #f #f -1))
                   (else
                    (values res prev-tree prev-ver))))))
            #:unwind? #t)))))))

(define* (buffer-reparse-now! buf #:key (slice-budget-us 1500))
  "Synchronously parse (or incrementally reparse) BUF to its current committed
version and publish the resulting `<ts-tree>' onto `<buffer-snapshot>'. Returns
`(ok <ts-tree>)' or `(err <kernel-error>)' (or `#f' when no language is attached)."
  (assert-buffer 'buffer-reparse-now! buf)
  (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
         (lang (buffer-snapshot-language snap)))
    (if (not lang)
        #f
        (let* ((parser (make-ts-parser lang))
               (freed? #f)
               (free-parser!
                (lambda ()
                  (unless freed?
                    (set! freed? #t)
                    (ts-parser-free! parser)))))
          (call-with-eval-cleanup
           free-parser!
           (lambda ()
             (with-exception-handler
               (lambda (ex)
                 (free-parser!)
                 (raise-exception ex))
               (lambda ()
                 (let-values (((res _t _v)
                               (parse-buffer-once! buf parser
                                                   (buffer-snapshot-syntax-tree snap)
                                                   (buffer-snapshot-syntax-version snap)
                                                   #:slice-budget-us slice-budget-us)))
                   (free-parser!)
                   res))
               #:unwind? #t)))))))

(define (buffer-syntax-fiber-running? buf)
  (assert-buffer 'buffer-syntax-fiber-running? buf)
  (and (atomic-box-ref (buffer-syntax-session-box buf)) #t))

(define* (start-buffer-syntax-fiber! buf #:key (slice-budget-us 500) (on-parse #f))
  "Spawn a coalesced background syntax-maintainer Fiber for BUF using a single
per-session condition token (zero helper fibers, zero stop/restart ABA). Must be
called inside an active Fibers scheduler."
  (assert-buffer 'start-buffer-syntax-fiber! buf)
  (require-fibers-scheduler 'start-buffer-syntax-fiber!)
  (when (and on-parse (not (procedure? on-parse)))
    (raise-assertion-error 'start-buffer-syntax-fiber!
                           "on-parse must be #f or a procedure"))
  ;; Session vector: #(alive-box wake-cond-box on-parse)
  (let* ((alive-box (make-atomic-box #t))
         (cond-box (make-atomic-box (make-condition)))
         (sess (vector alive-box cond-box on-parse)))
    (if (not (eq? (atomic-box-compare-and-swap! (buffer-syntax-session-box buf) #f sess) #f))
        #f
        (begin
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
                   (atomic-box-set! alive-box #f)
                   (atomic-box-compare-and-swap! (buffer-syntax-session-box buf) sess #f)
                   (raise-exception ex))
                 (lambda ()
                   (let loop ((prev-tree (buffer-snapshot-syntax-tree (atomic-box-ref (buffer-snap-box buf))))
                              (prev-ver  (buffer-snapshot-syntax-version (atomic-box-ref (buffer-snap-box buf)))))
                     ;; Publish fresh wake condition BEFORE inspecting state so no wakeup is ever lost
                     (let ((wake-c (make-condition)))
                       (atomic-box-set! cond-box wake-c)
                       (if (not (atomic-box-ref alive-box))
                           (ts-parser-free! parser)
                           (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
                                  (lang (buffer-snapshot-language snap))
                                  (target-ver (buffer-snapshot-version snap))
                                  (snap-tree (buffer-snapshot-syntax-tree snap))
                                  (snap-sver (buffer-snapshot-syntax-version snap))
                                  ;; Sync with language switches and synchronous buffer-reparse-now!
                                  (eff-tree
                                   (cond
                                    ((not lang) #f)
                                    ((and snap-tree
                                          (ts-tree-alive? snap-tree)
                                          (eq? (ts-tree-language snap-tree) lang)
                                          (> snap-sver prev-ver))
                                     snap-tree)
                                    ((and prev-tree
                                          (ts-tree-alive? prev-tree)
                                          (eq? (ts-tree-language prev-tree) lang))
                                     prev-tree)
                                    (else #f)))
                                  (eff-ver
                                   (cond
                                    ((not eff-tree) -1)
                                    ((eq? eff-tree snap-tree) snap-sver)
                                    (else prev-ver))))
                             (if (and lang (or (not eff-tree) (< eff-ver target-ver)))
                                 (begin
                                   (ensure-lang! lang)
                                   (let-values (((_res next-tree next-ver)
                                                 (parse-buffer-once!
                                                  buf parser eff-tree eff-ver
                                                  #:slice-budget-us slice-budget-us
                                                  #:on-parse on-parse
                                                  #:cancel?
                                                  (lambda ()
                                                    (or (not (atomic-box-ref alive-box))
                                                        (let ((cur (atomic-box-ref (buffer-snap-box buf))))
                                                          (or (> (buffer-snapshot-version cur) target-ver)
                                                              (not (eq? (buffer-snapshot-language cur) lang)))))))))
                                     (yield-current-task)
                                     (loop next-tree next-ver)))
                                 (begin
                                   (perform-operation (wait-operation wake-c))
                                   (loop eff-tree eff-ver))))))))
                 #:unwind? #t))))
          #t))))

(define (stop-buffer-syntax-fiber! buf)
  "Signal BUF's background syntax-maintainer Fiber to stop cleanly (zero helper fibers)."
  (assert-buffer 'stop-buffer-syntax-fiber! buf)
  (let ((sess (atomic-box-swap! (buffer-syntax-session-box buf) #f)))
    (if (not sess)
        #f
        (begin
          (atomic-box-set! (vector-ref sess 0) #f)
          (let ((c (atomic-box-ref (vector-ref sess 1))))
            (when c
              (false-if-exception (signal-condition! c))))
          #t))))
