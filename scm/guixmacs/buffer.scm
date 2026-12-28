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
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:use-module (guixmacs sumtree)
  #:use-module (guixmacs rope)
  #:use-module (guixmacs treesitter)
  ;; INV-B5: strictly lazy Fibers autoloads (avoid shadowing core `wait')
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers conditions) (make-condition signal-condition! wait-operation)
  #:autoload (fibers operations) (perform-operation choice-operation wrap-operation)
  #:autoload (fibers timers) (sleep-operation)
  #:autoload (fibers scheduler) (current-scheduler yield-current-task)
  #:export (;; Anchors
            <anchor>
            anchor?
            anchor-buffer-id
            anchor-bias
            %anchor-min
            %anchor-max
            buffer-anchor-at
            buffer-anchor-at-point-utf16
            snapshot-resolve-anchor
            snapshot-resolve-anchor-point
            snapshot-resolve-anchor-point-utf16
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
            buffer-read-file
            buffer-id
            buffer-name
            buffer-language
            buffer-eol-style
            buffer-set-eol-style!
            buffer-version
            buffer-snapshot
            buffer-text
            buffer->bytevector
            buffer-byte-length
            buffer-line-count
            buffer-clip-offset
            buffer-byte->point-utf16
            buffer-point-utf16->byte
            buffer-clip-point-utf16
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
            buffer-syntax-fiber-running?
            ;; Cross-structure invariant checker & diagnostics (H1, T5)
            buffer-check-invariants!
            buffer-fragment-count
            buffer-max-locus-depth))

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

;; Return the locus key of visible byte BYTE-OFF (0 <= BYTE-OFF < total-visible) in O(log F).
(define-sumtree-descender (fragments-byte-key-at ftree byte-off)
  ((acc 0))
  #:child (cs)
  #:let ((next-acc (+ acc (frag-summary-visible-bytes cs))))
  #:hit? (> next-acc byte-off)
  #:advance (next-acc)
  #:leaf (f)
  (frag-byte-key (fragment-base f)
                 (fragment-start-off f)
                 (- byte-off acc)))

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
  (let ((left? (eq? bias 'left)))
    (sumtree-descend ftree
      ((acc 0))
      #:empty 0
      #:exhausted acc
      #:child (cs)
      #:let ((cmax (frag-summary-max-key cs)))
      #:prune (let ((cmin (frag-summary-min-key cs)))
                (if left? (key<? key cmin) (not (key<? cmin key))))
              acc
      #:hit? (if left? (key<? key cmax) (not (key<? cmax key)))
      #:advance ((+ acc (frag-summary-visible-bytes cs)))
      #:leaf (f)
      (+ acc (fragment-count-bytes-for-key f key bias)))))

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
  (%make-buffer id name-box eol-box lock snap-box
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
  (eol-box            buffer-eol-box)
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
(define %buffer-read-file-hard-max-bytes (* 512 1024 1024))

(define (assert-buffer who obj)
  (unless (buffer? obj)
    (raise-assertion-error who (format #f "expected <buffer>, got ~s" obj))))

(define (assert-eol-style who style allow-auto?)
  (let ((ok? (if allow-auto?
                 (memq style '(auto lf crlf raw))
                 (memq style '(lf crlf raw)))))
    (unless ok?
      (raise-assertion-error
       who
       (if allow-auto?
           (format #f "eol must be 'auto, 'lf, 'crlf, or 'raw, got ~s" style)
           (format #f "eol-style must be 'lf, 'crlf, or 'raw, got ~s" style))))))

(define (ingest-initial-text who initial-text eol)
  ;; Convert INITIAL-TEXT (rope, string, or bytevector) according to EOL policy (INV-R4),
  ;; returning (values rope resolved-eol) with at most one rope construction.
  (cond
   ((rope? initial-text)
    (case eol
      ((lf)   (values initial-text 'lf))
      ((raw)  (values initial-text 'raw))
      ((crlf) (values (rope-normalize-crlf initial-text) 'crlf))
      (else   ; 'auto
       (case (rope-detect-eol initial-text)
         ((crlf) (values (rope-normalize-crlf initial-text) 'crlf))
         ((raw)  (values initial-text 'raw))
         (else   (values initial-text 'lf))))))
   ((string? initial-text)
    (case eol
      ((lf)   (values (string->rope initial-text) 'lf))
      ((raw)  (values (string->rope initial-text) 'raw))
      ((crlf)
       (if (string-index initial-text #\return)
           (values (bytevector->rope (gm-bytes-strip-crlf (string->utf8 initial-text))) 'crlf)
           (values (string->rope initial-text) 'crlf)))
      (else   ; 'auto
       (if (not (string-index initial-text #\return))
           (values (string->rope initial-text) 'lf)
           (let* ((bv (string->utf8 initial-text))
                  (code (gm-bytes-detect-eol bv)))
             (if (= code 1)
                 (values (bytevector->rope (gm-bytes-strip-crlf bv)) 'crlf)
                 (values (bytevector->rope bv) 'lf)))))))
   ((bytevector? initial-text)
    (case eol
      ((lf)   (values (bytevector->rope initial-text) 'lf))
      ((raw)  (values (bytevector->rope initial-text) 'raw))
      ((crlf) (values (bytevector->rope (gm-bytes-strip-crlf initial-text)) 'crlf))
      (else   ; 'auto
       (let ((code (gm-bytes-detect-eol initial-text)))
         (cond
          ((= code 1) (values (bytevector->rope (gm-bytes-strip-crlf initial-text)) 'crlf))
          ((= code 3) (values (bytevector->rope initial-text) 'raw))
          (else       (values (bytevector->rope initial-text) 'lf)))))))
   (else
    (raise-assertion-error
     who
     (format #f "initial-text must be string, bytevector, or rope, got ~s"
             initial-text)))))

(define (with-buffer-lock buf thunk)
  "Delegates to Fibers-safe `with-nonblocking-lock' (CAS + deferred eval-cancel)."
  (with-nonblocking-lock (buffer-lock buf) thunk))

(define* (make-buffer #:optional (initial-text "")
                      #:key (name "*scratch*") (language #f)
                      (max-undo-entries %default-max-undo-entries)
                      (eol 'auto))
  "Create a new transactional `<buffer>' initialized with INITIAL-TEXT
(string, bytevector, or `<rope>'). MAX-UNDO-ENTRIES defaults to 10000 (`#f'
for unbounded, `0' to disable undo recording). EOL controls I/O-boundary
line-ending handling (`'auto', `'lf', `'crlf', or `'raw'; INV-R4)."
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
  (assert-eol-style 'make-buffer eol #t)
  (let-values (((rope resolved-eol) (ingest-initial-text 'make-buffer initial-text eol)))
    (let ((id (atomic-next-id! %next-buffer-id)))
      (let-values (((frags ext-guard) (make-initial-fragments (rope-byte-length rope))))
        (let* ((snap (%make-buffer-snapshot id 0 rope frags language #f -1))
               (undo-tbl (make-hash-table 64))
               (root-node (%make-undo-node 0 #f '() #f 0 0 rope frags rope frags '() '() 'root)))
          (hashv-set! undo-tbl 0 root-node)
          (%make-buffer id
                        (make-atomic-box (if (string? name) name (format #f "~a" name)))
                        (make-atomic-box resolved-eol)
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
                        (make-atomic-box (cons 0 '()))))))))

(define* (buffer-read-file path
                           #:key (name #f) (language #f)
                           (max-undo-entries %default-max-undo-entries)
                           (max-bytes (* 256 1024 1024))
                           (eol 'auto))
  "Read regular file PATH (string or `<os-path>') up to MAX-BYTES into a new
`<buffer>' applying EOL policy (`'auto', `'lf', `'crlf', or `'raw'; INV-R4).
Returns `(ok <buffer>)' or `(err <kernel-error>)'."
  (assert-exact-int-range 'buffer-read-file "max-bytes"
                          max-bytes 0 %buffer-read-file-hard-max-bytes)
  (when language
    (unless (ts-language? language)
      (raise-assertion-error 'buffer-read-file
                             (format #f "language must be #f or <ts-language>, got ~s" language))))
  (when max-undo-entries
    (unless (exact-nonneg-int? max-undo-entries)
      (raise-assertion-error
       'buffer-read-file
       (format #f "max-undo-entries must be #f or non-negative exact integer, got ~s"
               max-undo-entries))))
  (assert-eol-style 'buffer-read-file eol #t)
  (let ((path-bv
         (cond
          ((os-path? path)
           (let ((bv (%os-path-bytes path)))
             (when (= (bytevector-length bv) 0)
               (raise-assertion-error 'buffer-read-file "path must not be empty"))
             bv))
          ((string? path)
           (assert-nul-free-string 'buffer-read-file "path" path)
           (when (= (string-length path) 0)
             (raise-assertion-error 'buffer-read-file "path must not be empty"))
           (string->utf8 path))
          (else
           (raise-assertion-error 'buffer-read-file
                                  (format #f "expected os-path or string, got ~s" path))))))
    (let ((res (gm-read-regular-file-bounded path-bv max-bytes)))
      (if (bytevector? res)
          (let ((buf-name (or name
                              (os-path->display-string (os-path-basename (->os-path path))))))
            (ok (make-buffer res
                             #:name buf-name
                             #:language language
                             #:max-undo-entries max-undo-entries
                             #:eol eol)))
          (let ((code (- res)))
            (err (make-kernel-error 'buffer-read-file code (gm-errno->string code))))))))

(define (buffer-name buf)
  (assert-buffer 'buffer-name buf)
  (atomic-box-ref (buffer-name-box buf)))

(define (buffer-eol-style buf)
  "Return the per-buffer EOL style (`'lf', `'crlf', or `'raw') for BUF (INV-R4)."
  (assert-buffer 'buffer-eol-style buf)
  (atomic-box-ref (buffer-eol-box buf)))

(define (buffer-set-eol-style! buf eol-style)
  "Set the per-buffer EOL style of BUF to EOL-STYLE (`'lf', `'crlf', or `'raw') (INV-R4)."
  (assert-buffer 'buffer-set-eol-style! buf)
  (assert-eol-style 'buffer-set-eol-style! eol-style #f)
  (with-buffer-lock buf
    (lambda ()
      (atomic-box-set! (buffer-eol-box buf) eol-style)))
  eol-style)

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

(define* (buffer->bytevector target #:key (eol #f))
  "Export TARGET (`<buffer>' or `<buffer-snapshot>') as a bytevector, applying
EOL (`'lf', `'crlf', or `'raw'; defaults to `(buffer-eol-style target)' on a
`<buffer>' and `'lf' on a `<buffer-snapshot>') (INV-R4)."
  (let* ((snap (target->snapshot 'buffer->bytevector target))
         (eff-eol (cond
                   (eol (assert-eol-style 'buffer->bytevector eol #f) eol)
                   ((buffer? target) (buffer-eol-style target))
                   (else 'lf))))
    (rope->bytevector/eol (buffer-snapshot-rope snap) eff-eol)))

(define (buffer-byte-length buf)
  (rope-byte-length (buffer-snapshot-rope (buffer-snapshot buf))))

(define (buffer-line-count buf)
  (rope-line-count (buffer-snapshot-rope (buffer-snapshot buf))))

(define (target->snapshot who target)
  (cond
   ((buffer-snapshot? target) target)
   ((buffer? target) (buffer-snapshot target))
   (else
    (raise-assertion-error
     who
     (format #f "expected <buffer> or <buffer-snapshot>, got ~s" target)))))

(define* (buffer-clip-offset target byte-off #:optional (bias 'left))
  "Clip non-negative BYTE-OFF to a valid UTF-8 boundary in TARGET (`<buffer>' or
`<buffer-snapshot>') in direction BIAS (`'left' floor or `'right' ceil) (H4)."
  (assert-bias 'buffer-clip-offset bias)
  (let ((snap (target->snapshot 'buffer-clip-offset target)))
    (unless (exact-nonneg-int? byte-off)
      (raise-assertion-error
       'buffer-clip-offset
       (format #f "byte-offset must be non-negative exact integer, got ~s" byte-off)))
    (rope-clip-offset (buffer-snapshot-rope snap) byte-off bias)))

(define (buffer-byte->point-utf16 target byte-off)
  "Convert BYTE-OFF to 0-based LSP `(values row col-utf16)' in TARGET (`<buffer>' or
`<buffer-snapshot>') (R4)."
  (let* ((snap (target->snapshot 'buffer-byte->point-utf16 target))
         (rope (buffer-snapshot-rope snap)))
    (assert-exact-int-range 'buffer-byte->point-utf16 "byte-offset" byte-off 0 (rope-byte-length rope))
    (rope-byte->point-utf16 rope byte-off)))

(define* (buffer-point-utf16->byte target row col-utf16 #:optional (bias 'left))
  "Convert 0-based LSP `(ROW, COL-UTF16)' to a valid UTF-8 byte offset in TARGET
(`<buffer>' or `<buffer-snapshot>') clipping in direction BIAS (`'left' or `'right') (R4)."
  (assert-bias 'buffer-point-utf16->byte bias)
  (let ((snap (target->snapshot 'buffer-point-utf16->byte target)))
    (unless (exact-nonneg-int? row)
      (raise-assertion-error 'buffer-point-utf16->byte
                             (format #f "row must be non-negative exact integer, got ~s" row)))
    (unless (exact-nonneg-int? col-utf16)
      (raise-assertion-error 'buffer-point-utf16->byte
                             (format #f "col-utf16 must be non-negative exact integer, got ~s" col-utf16)))
    (rope-point-utf16->byte (buffer-snapshot-rope snap) row col-utf16 bias)))

(define* (buffer-clip-point-utf16 target row col-utf16 #:optional (bias 'left))
  "Clip 0-based LSP `(ROW, COL-UTF16)' to a valid `(values row col-utf16)' in TARGET
(`<buffer>' or `<buffer-snapshot>') in direction BIAS (`'left' or `'right') (R4)."
  (assert-bias 'buffer-clip-point-utf16 bias)
  (let ((snap (target->snapshot 'buffer-clip-point-utf16 target)))
    (unless (exact-nonneg-int? row)
      (raise-assertion-error 'buffer-clip-point-utf16
                             (format #f "row must be non-negative exact integer, got ~s" row)))
    (unless (exact-nonneg-int? col-utf16)
      (raise-assertion-error 'buffer-clip-point-utf16
                             (format #f "col-utf16 must be non-negative exact integer, got ~s" col-utf16)))
    (rope-clip-point-utf16 (buffer-snapshot-rope snap) row col-utf16 bias)))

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

(define* (buffer-anchor-at-point-utf16 target row col-utf16
                                       #:optional (anchor-bias 'right) (clip-bias 'left))
  "Atomically clip 0-based LSP `(ROW, COL-UTF16)' with CLIP-BIAS on one snapshot of
TARGET (`<buffer>' or `<buffer-snapshot>') and return a biased `<anchor>' with
ANCHOR-BIAS at the resulting UTF-8 boundary (R4)."
  (assert-bias 'buffer-anchor-at-point-utf16 anchor-bias)
  (assert-bias 'buffer-anchor-at-point-utf16 clip-bias)
  (let ((snap (target->snapshot 'buffer-anchor-at-point-utf16 target)))
    (unless (exact-nonneg-int? row)
      (raise-assertion-error 'buffer-anchor-at-point-utf16
                             (format #f "row must be non-negative exact integer, got ~s" row)))
    (unless (exact-nonneg-int? col-utf16)
      (raise-assertion-error 'buffer-anchor-at-point-utf16
                             (format #f "col-utf16 must be non-negative exact integer, got ~s" col-utf16)))
    (let ((off (rope-point-utf16->byte (buffer-snapshot-rope snap) row col-utf16 clip-bias)))
      (buffer-anchor-at snap off anchor-bias))))

(define (snapshot-resolve-anchor-point target anchor)
  "Resolve ANCHOR to `(row . col-bytes)' in TARGET."
  (let* ((snap (if (buffer? target) (buffer-snapshot target) target))
         (off (snapshot-resolve-anchor snap anchor)))
    (call-with-values
      (lambda () (rope-byte->point (buffer-snapshot-rope snap) off))
      cons)))

(define (snapshot-resolve-anchor-point-utf16 target anchor)
  "Resolve ANCHOR to 0-based LSP `(row . col-utf16)' in TARGET (`<buffer>' or
`<buffer-snapshot>') (R4)."
  (let* ((snap (target->snapshot 'snapshot-resolve-anchor-point-utf16 target))
         (off (snapshot-resolve-anchor snap anchor)))
    (call-with-values
      (lambda () (rope-byte->point-utf16 (buffer-snapshot-rope snap) off))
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
  (maybe-test-yield!)
  (if wait-cond
      (begin
        (perform-operation (wait-operation wait-cond))
        (maybe-test-yield!))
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
or `<rope>'). Returns `(values new-snapshot delta)'. Short-circuits no-op edits
(`START-BYTE == OLD-END-BYTE' with empty replacement) after bounds/UTF-8 validation,
returning the current snapshot unchanged (`eq?') without bumping version, pushing
undo, or invalidating caches (H2)."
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
                                (if (and (= start-byte old-end-byte) (= ins-len 0))
                                    (values 'noop staged delta)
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
                                        (values 'staged new-staged delta)))))))
                           ;; Standalone edit (no active transaction)
                           (else
                            (let* ((snap (atomic-box-ref (buffer-snap-box buf)))
                                   (rope (buffer-snapshot-rope snap))
                                   (frags (buffer-snapshot-fragments snap))
                                   (ver (buffer-snapshot-version snap))
                                   (ins-len (rope-byte-length rep-rope)))
                              (let-values (((new-rope delta)
                                            (rope-replace/delta rope start-byte old-end-byte rep-rope)))
                                (if (and (= start-byte old-end-byte) (= ins-len 0))
                                    (values 'noop snap delta)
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
                                        (values 'committed new-snap delta)))))))))))))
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
                (maybe-test-yield!)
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

(define* (start-buffer-syntax-fiber! buf #:key (slice-budget-us 500) (debounce-ms 0) (on-parse #f))
  "Spawn a coalesced background syntax-maintainer Fiber for BUF using a single
per-session condition token (zero helper fibers, zero stop/restart ABA). Must be
called inside an active Fibers scheduler. When DEBOUNCE-MS > 0, incremental
edits coalesce until typing pauses for DEBOUNCE-MS milliseconds."
  (assert-buffer 'start-buffer-syntax-fiber! buf)
  (require-fibers-scheduler 'start-buffer-syntax-fiber!)
  (unless (exact-nonneg-int? debounce-ms)
    (raise-assertion-error 'start-buffer-syntax-fiber!
                           (format #f "debounce-ms must be non-negative exact integer, got ~s"
                                   debounce-ms)))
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
                                 (let ((run-parse!
                                        (lambda ()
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
                                            (maybe-test-yield!)
                                            (loop next-tree next-ver)))))
                                   (if (and (> debounce-ms 0) eff-tree)
                                       (let ((ev (perform-operation
                                                  (choice-operation
                                                   (wrap-operation (wait-operation wake-c) (lambda () 'woken))
                                                   (wrap-operation (sleep-operation (/ debounce-ms 1000.0))
                                                                   (lambda () 'ready))))))
                                         (maybe-test-yield!)
                                         (if (or (eq? ev 'woken) (not (atomic-box-ref alive-box)))
                                             (loop eff-tree eff-ver)
                                             (run-parse!)))
                                       (run-parse!)))
                                 (begin
                                   (perform-operation (wait-operation wake-c))
                                   (maybe-test-yield!)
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

;;; ============================================================================
;;; 7. Cross-Structure Rope <-> Fragments Invariant Checker (H1)
;;; ============================================================================

(define (proper-exact-int-list? x)
  (and (pair? x)
       (let lp ((cur x))
         (cond
          ((null? cur) #t)
          ((not (pair? cur)) #f)
          ((not (exact-integer? (car cur))) #f)
          (else (lp (cdr cur)))))))

(define (inv-fail! msg . args)
  (raise-assertion-error 'buffer-check-invariants! (apply format #f msg args)))

(define (run-sub-invariant! thunk)
  (with-exception-handler
    (lambda (ex)
      (if (assertion-failure? ex)
          (raise-exception ex)
          (inv-fail! "~a"
                     (if (exception-with-message? ex)
                         (exception-message ex)
                         ex))))
    thunk
    #:unwind? #t))

(define (check-rope-and-fragments-invariants! rope frags deep?)
  (unless (rope? rope)
    (inv-fail! "expected <rope>, got ~s" rope))
  (run-sub-invariant! (lambda () (rope-check-invariants! rope #:deep? deep?)))
  (unless (and (sumtree? frags)
               (eq? (sumtree-spec frags) %fragments-spec))
    (inv-fail! "expected fragments <sumtree> with %%fragments-spec, got ~s" frags))
  (run-sub-invariant! (lambda () (sumtree-check-invariants! frags)))
  (let ((rope-bytes (rope-byte-length rope))
        (fsum (sumtree-summary frags)))
    (unless (frag-summary? fsum)
      (inv-fail! "invalid <frag-summary>: ~s" fsum))
    (unless (= (frag-summary-visible-bytes fsum) rope-bytes)
      (inv-fail! "visible bytes mismatch: fragments summary has ~a, rope has ~a"
                 (frag-summary-visible-bytes fsum) rope-bytes))
    (if (sumtree-empty? frags)
        (begin
          (unless (= rope-bytes 0)
            (inv-fail! "empty fragments tree paired with non-empty rope (~a bytes)" rope-bytes))
          (when (frag-summary-min-key fsum)
            (inv-fail! "empty fragments summary has non-#f min-key: ~s"
                       (frag-summary-min-key fsum)))
          (when (frag-summary-max-key fsum)
            (inv-fail! "empty fragments summary has non-#f max-key: ~s"
                       (frag-summary-max-key fsum))))
        (let ((first-min #f)
              (prev-max #f)
              (vis-acc 0))
          (sumtree-for-each
           (lambda (f)
             (unless (fragment? f)
               (inv-fail! "non-fragment leaf in fragments tree: ~s" f))
             (let ((base (fragment-base f))
                   (so (fragment-start-off f))
                   (flen (fragment-len f))
                   (vis? (fragment-visible? f))
                   (fmin (fragment-min-key f))
                   (fmax (fragment-max-key f)))
               (unless (proper-exact-int-list? base)
                 (inv-fail! "fragment base must be non-empty exact-integer list, got ~s" base))
               (unless (exact-nonneg-int? so)
                 (inv-fail! "fragment start-off must be non-negative exact integer, got ~s" so))
               (unless (and (exact-integer? flen) (> flen 0))
                 (inv-fail! "fragment len must be positive exact integer, got ~s" flen))
               (unless (boolean? vis?)
                 (inv-fail! "fragment visible? must be boolean, got ~s" vis?))
               (let ((exp-min (frag-byte-key base so 0))
                     (exp-max (frag-byte-key base so (- flen 1))))
                 (unless (equal? fmin exp-min)
                   (inv-fail! "fragment min-key mismatch: got ~s, expected ~s" fmin exp-min))
                 (unless (equal? fmax exp-max)
                   (inv-fail! "fragment max-key mismatch: got ~s, expected ~s" fmax exp-max)))
               (if (= flen 1)
                   (unless (equal? fmin fmax)
                     (inv-fail! "1-byte fragment min-key ~s != max-key ~s" fmin fmax))
                   (unless (key<? fmin fmax)
                     (inv-fail! "fragment min-key ~s not < max-key ~s" fmin fmax)))
               (when prev-max
                 (unless (key<? prev-max fmin)
                   (inv-fail! "fragment keys not strictly increasing: prev-max ~s >= min-key ~s"
                              prev-max fmin)))
               (unless first-min
                 (set! first-min fmin))
               (set! prev-max fmax)
               (when vis?
                 (set! vis-acc (+ vis-acc flen)))))
           frags)
          (unless (= vis-acc rope-bytes)
            (inv-fail! "accumulated visible fragment bytes ~a != rope byte length ~a"
                       vis-acc rope-bytes))
          (unless (equal? (frag-summary-min-key fsum) first-min)
            (inv-fail! "fragments summary min-key ~s != first fragment min-key ~s"
                       (frag-summary-min-key fsum) first-min))
          (unless (equal? (frag-summary-max-key fsum) prev-max)
            (inv-fail! "fragments summary max-key ~s != last fragment max-key ~s"
                       (frag-summary-max-key fsum) prev-max))))))

(define (check-buffer-snapshot-invariants! snap deep?)
  (let ((bid (buffer-snapshot-buffer-id snap))
        (ver (buffer-snapshot-version snap))
        (lang (buffer-snapshot-language snap))
        (syn (buffer-snapshot-syntax-tree snap))
        (sver (buffer-snapshot-syntax-version snap)))
    (unless (and (exact-integer? bid) (> bid 0))
      (inv-fail! "snapshot buffer-id must be positive exact integer, got ~s" bid))
    (unless (exact-nonneg-int? ver)
      (inv-fail! "snapshot version must be non-negative exact integer, got ~s" ver))
    (check-rope-and-fragments-invariants! (buffer-snapshot-rope snap)
                                          (buffer-snapshot-fragments snap)
                                          deep?)
    (unless (or (not lang) (ts-language? lang))
      (inv-fail! "snapshot language must be #f or <ts-language>, got ~s" lang))
    (if (not syn)
        (unless (and (exact-integer? sver) (= sver -1))
          (inv-fail! "snapshot without syntax-tree must have syntax-version -1, got ~s" sver))
        (begin
          (unless (ts-tree? syn)
            (inv-fail! "snapshot syntax-tree must be #f or <ts-tree>, got ~s" syn))
          (unless (ts-tree-alive? syn)
            (inv-fail! "snapshot syntax-tree is freed/dead"))
          (unless (ts-language? lang)
            (inv-fail! "snapshot has syntax-tree without attached <ts-language>"))
          (unless (eq? (ts-tree-language syn) lang)
            (inv-fail! "snapshot syntax-tree language does not match snapshot language"))
          (unless (and (exact-integer? sver) (>= sver 0) (<= sver ver))
            (inv-fail! "snapshot syntax-version ~s out of [0, ~a]" sver ver))))))

(define (check-buffer-undo-invariants! buf deep?)
  (let-values (((pairs root-id cur-id undo-cnt max-entries)
                (with-buffer-lock buf
                  (lambda ()
                    (values (hash-map->list cons (buffer-undo-table buf))
                            (atomic-box-ref (buffer-undo-root-id-box buf))
                            (atomic-box-ref (buffer-current-undo-box buf))
                            (atomic-box-ref (buffer-undo-count-box buf))
                            (buffer-max-undo-entries buf))))))
    (let ((tbl (make-hash-table (max 16 (length pairs))))
          (total (length pairs))
          (visited (make-hash-table (max 16 (length pairs))))
          (checked-pairs (make-hash-table 32)))
      (define (check-pair! r fr)
        (let ((seen-r (hashq-ref checked-pairs fr)))
          (unless (and seen-r (memq r seen-r))
            (check-rope-and-fragments-invariants! r fr deep?)
            (hashq-set! checked-pairs fr (cons r (or seen-r '()))))))
      (for-each
       (lambda (p)
         (let ((k (car p))
               (node (cdr p)))
           (unless (and (exact-nonneg-int? k)
                        (undo-node? node)
                        (= (undo-node-id node) k))
             (inv-fail! "invalid undo-table entry ~s -> ~s" k node))
           (hashv-set! tbl k node)))
       pairs)
      (unless (exact-nonneg-int? undo-cnt)
        (inv-fail! "undo-count must be non-negative exact integer, got ~s" undo-cnt))
      (unless (= total (+ undo-cnt 1))
        (inv-fail! "undo-table size ~a != undo-count + 1 (~a)" total (+ undo-cnt 1)))
      (when max-entries
        (unless (<= undo-cnt max-entries)
          (inv-fail! "undo-count ~a exceeds max-undo-entries ~a" undo-cnt max-entries)))
      (let ((root-node (hashv-ref tbl root-id)))
        (unless root-node
          (inv-fail! "undo root-id ~s missing from undo-table" root-id))
        (when (undo-node-parent-id root-node)
          (inv-fail! "undo root ~a must have parent-id #f, got ~s"
                     root-id (undo-node-parent-id root-node))))
      (let visit! ((nid root-id))
        (when (hashv-ref visited nid)
          (inv-fail! "cycle detected in undo tree at node ~a" nid))
        (hashv-set! visited nid #t)
        (let* ((node (hashv-ref tbl nid))
               (cids (undo-node-children-ids node))
               (act (undo-node-active-child-id node)))
          (unless (or (null? cids) (proper-exact-int-list? cids))
            (inv-fail! "undo node ~a children-ids must be proper list of exact integers, got ~s"
                       nid cids))
          (unless (or (not act) (and (exact-integer? act) (pair? (memv act cids))))
            (inv-fail! "undo node ~a active-child-id ~s not in children-ids ~s"
                       nid act cids))
          (check-pair! (undo-node-rope-before node) (undo-node-fragments-before node))
          (check-pair! (undo-node-rope-after node) (undo-node-fragments-after node))
          (let lp ((rest cids) (seen-cids '()))
            (unless (null? rest)
              (let ((cid (car rest)))
                (when (memv cid seen-cids)
                  (inv-fail! "undo node ~a has duplicate child id ~a" nid cid))
                (let ((child (hashv-ref tbl cid)))
                  (unless child
                    (inv-fail! "undo node ~a references missing child id ~a" nid cid))
                  (unless (eqv? (undo-node-parent-id child) nid)
                    (inv-fail! "undo child ~a parent-id ~s != parent ~a"
                               cid (undo-node-parent-id child) nid))
                  (visit! cid)
                  (lp (cdr rest) (cons cid seen-cids))))))))
      (unless (hashv-ref visited cur-id)
        (inv-fail! "current undo-id ~s not reachable from undo root ~a" cur-id root-id))
      (unless (= (hash-count (const #t) visited) total)
        (inv-fail! "undo-table has orphaned nodes: visited ~a of ~a"
                   (hash-count (const #t) visited) total)))))

(define* (buffer-check-invariants! target #:key (check-undo? #f) (deep? #f))
  "Verify cross-structure invariants between TARGET's `<rope>' and `<fragment>'
SumTree (plus snapshot metadata and, when `#:check-undo? #t' on a `<buffer>',
the full branching undo tree). When `#:deep? #t', also forwards deep chunk
summary/mask/seam verification to `rope-check-invariants!' (H3). TARGET may be
a `<buffer>' or `<buffer-snapshot>'. Lock-free by default (`#:check-undo? #f').
Returns `#t' or raises `&assertion'."
  (let ((snap (cond
               ((buffer-snapshot? target) target)
               ((buffer? target) (buffer-snapshot target))
               (else
                (raise-assertion-error
                 'buffer-check-invariants!
                 (format #f "expected <buffer> or <buffer-snapshot>, got ~s" target))))))
    (check-buffer-snapshot-invariants! snap deep?)
    (when (buffer? target)
      (let ((eol (buffer-eol-style target)))
        (unless (memq eol '(lf crlf raw))
          (inv-fail! "invalid buffer-eol-style ~s" eol))))
    (when (and check-undo? (buffer? target))
      (check-buffer-undo-invariants! target deep?))
    #t))

(define (resolve-buffer-snapshot-arg who target)
  (cond
   ((buffer-snapshot? target) target)
   ((buffer? target) (buffer-snapshot target))
   (else
    (raise-assertion-error
     who
     (format #f "expected <buffer> or <buffer-snapshot>, got ~s" target)))))

(define (buffer-fragment-count target)
  "Return total number of `<fragment>' leaves (visible + tombstone) in TARGET."
  (sumtree-item-count
   (buffer-snapshot-fragments
    (resolve-buffer-snapshot-arg 'buffer-fragment-count target))))

(define (buffer-max-locus-depth target)
  "Return maximum CRDT locus-key tuple length across all `<fragment>' leaves in
TARGET (`0' when empty). Used for O(1)-depth regression testing (T5)."
  (let ((frags (buffer-snapshot-fragments
                (resolve-buffer-snapshot-arg 'buffer-max-locus-depth target))))
    (if (sumtree-empty? frags)
        0
        (sumtree-fold (lambda (f acc)
                        (max acc (length (fragment-min-key f))))
                      0
                      frags))))
