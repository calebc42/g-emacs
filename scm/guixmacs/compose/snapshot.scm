;;; guixmacs --- Pure-Guile Snapshot MVCC Engine & 3-Phase Frame Observers (M2A)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Compose-style Multi-Version Concurrency Control (MVCC) reactive
;;; state and Mosaic-style 3-phase frame read observation ('recompose / 'layout / 'draw):
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers (VM-native make-fluid / with-fluid*)
;;;   - INV-F3: Lock-free guardian orphan-pin recovery (zero locks/yields in GC pump)
;;;   - Hot-reload safe: all records via define-hot-record-type & global singletons via define-once
;;;   - Zero-bignum 128-bit <snapshot-id-set> (4 x uint32 unboxed fixnums + sorted s64vector)
;;;   - Zero-allocation compiled hot-path reads on pinned/global snapshots & <derived-state>

(define-module (guixmacs compose snapshot)
  #:use-module ((srfi srfi-1) #:select (every filter))
  #:use-module (srfi srfi-4)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:autoload (fibers scheduler) (current-scheduler yield-current-task)
  #:export (;; 128-bit Snapshot ID Sets
            <snapshot-id-set>
            snapshot-id-set?
            %empty-snapshot-id-set
            snapshot-id-set-empty?
            snapshot-id-set-has?
            snapshot-id-set-set
            snapshot-id-set-clear
            snapshot-id-set-or
            snapshot-id-set-and-not
            snapshot-id-set-lowest
            snapshot-id-set->list
            ;; Merge & equality policies
            <merge-policy>
            merge-policy?
            make-merge-policy
            merge-policy-name
            merge-policy-equivalent?
            merge-policy-merge
            %referential-equality-policy
            %structural-equality-policy
            %never-equal-policy
            ;; Reactive state objects
            <state-object>
            state-object?
            state-object-id
            make-state
            state-ref
            state-set!
            state-update!
            state-peek
            state-object-policy
            state-record-count
            state-active-record-count
            ;; Snapshots & transactions
            <snapshot>
            snapshot?
            snapshot-id
            snapshot-kind
            snapshot-read-only?
            snapshot-disposed?
            snapshot-invalid-set
            snapshot-write-count
            snapshot-modified
            snapshot-has-pending-changes?
            current-snapshot
            global-snapshot
            take-snapshot
            take-mutable-snapshot
            take-nested-snapshot
            take-nested-mutable-snapshot
            snapshot-dispose!
            <snapshot-apply-failure>
            snapshot-apply-failure?
            snapshot-apply-failure-conflicts
            snapshot-apply!
            &guixmacs-snapshot-conflict
            guixmacs-snapshot-conflict?
            snapshot-conflict-objects
            call-with-snapshot
            call-with-mutable-snapshot
            try-with-mutable-snapshot
            advance-global-snapshot!
            without-read-observation
            observe-reads
            register-apply-observer!
            register-global-write-observer!
            snapshot-send-apply-notifications!
            ;; Derived state
            <derived-state>
            derived-state?
            derived-state-id
            derived-state-of
            derived-state-ref
            derived-state-policy
            derived-state-dependencies
            derived-state-recompute-count
            derived-state-cached?
            derived-state-peek-cached
            derived-state-cached-dependencies
            ;; Phase & 3-phase Mosaic frame observers
            <snapshot-observer>
            snapshot-observer?
            make-snapshot-observer
            snapshot-observer-running?
            snapshot-observer-start!
            snapshot-observer-stop!
            snapshot-observer-observe!
            snapshot-observer-without-observation
            snapshot-observer-clear-scope!
            snapshot-observer-clear!
            <frame-snapshot-observer>
            frame-snapshot-observer?
            make-frame-snapshot-observer
            frame-observer-running?
            frame-observer-start!
            frame-observer-stop!
            frame-observer-observe-recompose!
            frame-observer-observe-layout!
            frame-observer-observe-draw!
            frame-observer-without-observation
            frame-observer-clear-scope!
            frame-observer-clear!
            frame-observer-phase-dirty?
            frame-observer-dirty-phases
            frame-observer-drain-recompose!
            frame-observer-drain-layout!
            frame-observer-drain-draw!
            ;; Invariant checker
            snapshot-check-invariants!))

;;; ============================================================================
;;; 1. Zero-Bignum 128-Bit <snapshot-id-set> (4 x uint32 Fixnums + s64vector)
;;; ============================================================================

(define %u32-mask #xffffffff)
(define %max-snapshot-id #x0fffffffffffffff)

(define-hot-record-type <snapshot-id-set>
  (%make-snapshot-id-set lower w0 w1 w2 w3 below)
  snapshot-id-set?
  (lower sidset-lower)
  (w0    sidset-w0)
  (w1    sidset-w1)
  (w2    sidset-w2)
  (w3    sidset-w3)
  (below sidset-below))

(define-once %empty-snapshot-id-set
  (%make-snapshot-id-set 0 0 0 0 0 #f))

(define (assert-snapshot-id-set who x)
  (unless (snapshot-id-set? x)
    (raise-assertion-error who (format #f "expected <snapshot-id-set>, got ~s" x))))

(define-inlinable (sidset-empty-raw? s)
  (and (= (sidset-w0 s) 0)
       (= (sidset-w1 s) 0)
       (= (sidset-w2 s) 0)
       (= (sidset-w3 s) 0)
       (not (sidset-below s))))

(define (snapshot-id-set-empty? s)
  (assert-snapshot-id-set 'snapshot-id-set-empty? s)
  (sidset-empty-raw? s))

(define (s64vec-bsearch vec target)
  ;; Binary search in strictly ascending s64vector; returns index or -(insertion-point + 1).
  (let loop ((lo 0) (hi (- (s64vector-length vec) 1)))
    (if (> lo hi)
        (- (+ lo 1))
        (let* ((mid (ash (+ lo hi) -1))
               (v (s64vector-ref vec mid)))
          (cond
           ((< v target) (loop (+ mid 1) hi))
           ((> v target) (loop lo (- mid 1)))
           (else mid))))))

(define-inlinable (sidset-has-raw? s id)
  (let ((off (- id (sidset-lower s))))
    (cond
     ((>= off 0)
      (and (< off 128)
           (let ((w (case (ash off -5)
                      ((0) (sidset-w0 s))
                      ((1) (sidset-w1 s))
                      ((2) (sidset-w2 s))
                      (else (sidset-w3 s)))))
             (not (= (logand w (ash 1 (logand off 31))) 0)))))
     (else
      (let ((below (sidset-below s)))
        (and below (>= (s64vec-bsearch below id) 0)))))))

(define (snapshot-id-set-has? s id)
  (assert-snapshot-id-set 'snapshot-id-set-has? s)
  (unless (and (integer? id) (exact? id))
    (raise-assertion-error 'snapshot-id-set-has?
                           (format #f "id must be an exact integer, got ~s" id)))
  (if (or (<= id 0) (> id %max-snapshot-id))
      #f
      (sidset-has-raw? s id)))

(define (s64vec-insert vec id)
  (if (not vec)
      (let ((out (make-s64vector 1)))
        (s64vector-set! out 0 id)
        out)
      (let ((idx (s64vec-bsearch vec id)))
        (if (>= idx 0)
            vec
            (let* ((pos (- (+ idx 1)))
                   (len (s64vector-length vec))
                   (out (make-s64vector (+ len 1))))
              (do ((i 0 (+ i 1))) ((>= i pos))
                (s64vector-set! out i (s64vector-ref vec i)))
              (s64vector-set! out pos id)
              (do ((i pos (+ i 1))) ((>= i len))
                (s64vector-set! out (+ i 1) (s64vector-ref vec i)))
              out)))))

(define (s64vec-remove vec id)
  (if (not vec)
      #f
      (let ((idx (s64vec-bsearch vec id)))
        (if (< idx 0)
            vec
            (let ((len (s64vector-length vec)))
              (if (= len 1)
                  #f
                  (let ((out (make-s64vector (- len 1))))
                    (do ((i 0 (+ i 1))) ((>= i idx))
                      (s64vector-set! out i (s64vector-ref vec i)))
                    (do ((i (+ idx 1) (+ i 1))) ((>= i len))
                      (s64vector-set! out (- i 1) (s64vector-ref vec i)))
                    out)))))))

(define (word-popcount32 w)
  ;; Exact population count of a 32-bit non-negative integer.
  (let loop ((x w) (c 0))
    (if (= x 0)
        c
        (loop (logand x (- x 1)) (+ c 1)))))

(define (append-word-bits! out pos base w)
  (let loop ((x w) (p pos))
    (if (= x 0)
        p
        (let* ((lsb (logand x (- x)))
               (bit (- (integer-length lsb) 1)))
          (s64vector-set! out p (+ base bit))
          (loop (logxor x lsb) (+ p 1))))))

(define (sidset-make-canonical lower w0 w1 w2 w3 below)
  (if (and (= w0 0) (= w1 0) (= w2 0) (= w3 0) (not below))
      %empty-snapshot-id-set
      (%make-snapshot-id-set lower w0 w1 w2 w3 below)))

(define (sidset-set-raw s id)
  (if (sidset-has-raw? s id)
      s
      (if (sidset-empty-raw? s)
          (let* ((new-lower (logand id (lognot 31)))
                 (bit (ash 1 (- id new-lower))))
            (%make-snapshot-id-set new-lower bit 0 0 0 #f))
          (let* ((lower (sidset-lower s))
                 (w0 (sidset-w0 s))
                 (w1 (sidset-w1 s))
                 (w2 (sidset-w2 s))
                 (w3 (sidset-w3 s))
                 (below (sidset-below s))
                 (off (- id lower)))
            (cond
             ((< off 0)
              (%make-snapshot-id-set lower w0 w1 w2 w3 (s64vec-insert below id)))
             ((< off 128)
              (let ((bit (ash 1 (logand off 31))))
                (case (ash off -5)
                  ((0) (%make-snapshot-id-set lower (logior w0 bit) w1 w2 w3 below))
                  ((1) (%make-snapshot-id-set lower w0 (logior w1 bit) w2 w3 below))
                  ((2) (%make-snapshot-id-set lower w0 w1 (logior w2 bit) w3 below))
                  (else (%make-snapshot-id-set lower w0 w1 w2 (logior w3 bit) below)))))
             (else
              ;; Slide window upward so id lands in the upper limb while preserving
              ;; any spilled bits into `below' in strictly ascending order.
              (let* ((target-lower (logand (max 0 (- id 96)) (lognot 31)))
                     (shift-words (ash (- target-lower lower) -5))
                     (spill-count (min 4 shift-words))
                     (c0 (if (> spill-count 0) (word-popcount32 w0) 0))
                     (c1 (if (> spill-count 1) (word-popcount32 w1) 0))
                     (c2 (if (> spill-count 2) (word-popcount32 w2) 0))
                     (c3 (if (> spill-count 3) (word-popcount32 w3) 0))
                     (extra (+ c0 c1 c2 c3))
                     (old-blen (if below (s64vector-length below) 0))
                     (new-below
                      (cond
                       ((= extra 0) below)
                       (else
                        (let ((out (make-s64vector (+ old-blen extra)))
                              (p old-blen))
                          (when below
                            (do ((i 0 (+ i 1))) ((>= i old-blen))
                              (s64vector-set! out i (s64vector-ref below i))))
                          (when (> spill-count 0)
                            (set! p (append-word-bits! out p lower w0)))
                          (when (> spill-count 1)
                            (set! p (append-word-bits! out p (+ lower 32) w1)))
                          (when (> spill-count 2)
                            (set! p (append-word-bits! out p (+ lower 64) w2)))
                          (when (> spill-count 3)
                            (set! p (append-word-bits! out p (+ lower 96) w3)))
                          out))))
                     (word-at (lambda (idx)
                                (case idx
                                  ((0) w0) ((1) w1) ((2) w2) ((3) w3) (else 0))))
                     (nw0 (word-at shift-words))
                     (nw1 (word-at (+ shift-words 1)))
                     (nw2 (word-at (+ shift-words 2)))
                     (nw3 (word-at (+ shift-words 3)))
                     (noff (- id target-lower))
                     (nbit (ash 1 (logand noff 31))))
                (case (ash noff -5)
                  ((0) (%make-snapshot-id-set target-lower (logior nw0 nbit) nw1 nw2 nw3 new-below))
                  ((1) (%make-snapshot-id-set target-lower nw0 (logior nw1 nbit) nw2 nw3 new-below))
                  ((2) (%make-snapshot-id-set target-lower nw0 nw1 (logior nw2 nbit) nw3 new-below))
                  (else (%make-snapshot-id-set target-lower nw0 nw1 nw2 (logior nw3 nbit) new-below))))))))))

(define (snapshot-id-set-set s id)
  (assert-snapshot-id-set 'snapshot-id-set-set s)
  (unless (and (exact-pos-int? id) (<= id %max-snapshot-id))
    (raise-assertion-error 'snapshot-id-set-set
                           (format #f "id must be an exact integer in [1, ~a], got ~s"
                                   %max-snapshot-id id)))
  (sidset-set-raw s id))

(define (sidset-clear-raw s id)
  (if (not (sidset-has-raw? s id))
      s
      (let* ((lower (sidset-lower s))
             (w0 (sidset-w0 s))
             (w1 (sidset-w1 s))
             (w2 (sidset-w2 s))
             (w3 (sidset-w3 s))
             (below (sidset-below s))
             (off (- id lower)))
        (if (< off 0)
            (sidset-make-canonical lower w0 w1 w2 w3 (s64vec-remove below id))
            (let ((mask (logand %u32-mask (lognot (ash 1 (logand off 31))))))
              (case (ash off -5)
                ((0) (sidset-make-canonical lower (logand w0 mask) w1 w2 w3 below))
                ((1) (sidset-make-canonical lower w0 (logand w1 mask) w2 w3 below))
                ((2) (sidset-make-canonical lower w0 w1 (logand w2 mask) w3 below))
                (else (sidset-make-canonical lower w0 w1 w2 (logand w3 mask) below))))))))

(define (snapshot-id-set-clear s id)
  (assert-snapshot-id-set 'snapshot-id-set-clear s)
  (unless (and (integer? id) (exact? id))
    (raise-assertion-error 'snapshot-id-set-clear
                           (format #f "id must be an exact integer, got ~s" id)))
  (if (or (<= id 0) (> id %max-snapshot-id))
      s
      (sidset-clear-raw s id)))

(define (sidset-lowest-raw s)
  (let ((below (sidset-below s)))
    (if below
        (s64vector-ref below 0)
        (let ((lower (sidset-lower s))
              (w0 (sidset-w0 s)))
          (if (not (= w0 0))
              (+ lower (- (integer-length (logand w0 (- w0))) 1))
              (let ((w1 (sidset-w1 s)))
                (if (not (= w1 0))
                    (+ lower 32 (- (integer-length (logand w1 (- w1))) 1))
                    (let ((w2 (sidset-w2 s)))
                      (if (not (= w2 0))
                          (+ lower 64 (- (integer-length (logand w2 (- w2))) 1))
                          (let ((w3 (sidset-w3 s)))
                            (if (not (= w3 0))
                                (+ lower 96 (- (integer-length (logand w3 (- w3))) 1))
                                #f)))))))))))

(define (snapshot-id-set-lowest s)
  (assert-snapshot-id-set 'snapshot-id-set-lowest s)
  (sidset-lowest-raw s))

(define (word-bits->list-rev base w acc)
  (let loop ((x w) (res acc))
    (if (= x 0)
        res
        (let* ((lsb (logand x (- x)))
               (bit (- (integer-length lsb) 1)))
          (loop (logxor x lsb) (cons (+ base bit) res))))))

(define (sidset->list-raw s)
  (let ((acc '())
        (below (sidset-below s))
        (lower (sidset-lower s)))
    (when below
      (let ((len (s64vector-length below)))
        (do ((i 0 (+ i 1))) ((>= i len))
          (set! acc (cons (s64vector-ref below i) acc)))))
    (set! acc (word-bits->list-rev lower (sidset-w0 s) acc))
    (set! acc (word-bits->list-rev (+ lower 32) (sidset-w1 s) acc))
    (set! acc (word-bits->list-rev (+ lower 64) (sidset-w2 s) acc))
    (set! acc (word-bits->list-rev (+ lower 96) (sidset-w3 s) acc))
    (reverse acc)))

(define (snapshot-id-set->list s)
  (assert-snapshot-id-set 'snapshot-id-set->list s)
  (sidset->list-raw s))

(define (sidset-or-raw a b)
  (cond
   ((sidset-empty-raw? a) b)
   ((sidset-empty-raw? b) a)
   ((eq? a b) a)
   ((and (= (sidset-lower a) (sidset-lower b))
         (not (sidset-below a))
         (not (sidset-below b)))
    (%make-snapshot-id-set (sidset-lower a)
                           (logior (sidset-w0 a) (sidset-w0 b))
                           (logior (sidset-w1 a) (sidset-w1 b))
                           (logior (sidset-w2 a) (sidset-w2 b))
                           (logior (sidset-w3 a) (sidset-w3 b))
                           #f))
   (else
    (let loop ((ids (sidset->list-raw b)) (acc a))
      (if (null? ids)
          acc
          (loop (cdr ids) (sidset-set-raw acc (car ids))))))))

(define (snapshot-id-set-or a b)
  (assert-snapshot-id-set 'snapshot-id-set-or a)
  (assert-snapshot-id-set 'snapshot-id-set-or b)
  (sidset-or-raw a b))

(define (sidset-and-not-raw a b)
  (cond
   ((sidset-empty-raw? a) %empty-snapshot-id-set)
   ((sidset-empty-raw? b) a)
   ((eq? a b) %empty-snapshot-id-set)
   ((and (= (sidset-lower a) (sidset-lower b))
         (not (sidset-below a))
         (not (sidset-below b)))
    (sidset-make-canonical
     (sidset-lower a)
     (logand (sidset-w0 a) (logand %u32-mask (lognot (sidset-w0 b))))
     (logand (sidset-w1 a) (logand %u32-mask (lognot (sidset-w1 b))))
     (logand (sidset-w2 a) (logand %u32-mask (lognot (sidset-w2 b))))
     (logand (sidset-w3 a) (logand %u32-mask (lognot (sidset-w3 b))))
     #f))
   (else
    (let loop ((ids (sidset->list-raw b)) (acc a))
      (if (or (null? ids) (sidset-empty-raw? acc))
          acc
          (loop (cdr ids) (sidset-clear-raw acc (car ids))))))))

(define (snapshot-id-set-and-not a b)
  (assert-snapshot-id-set 'snapshot-id-set-and-not a)
  (assert-snapshot-id-set 'snapshot-id-set-and-not b)
  (sidset-and-not-raw a b))

;;; ============================================================================
;;; 2. Merge & Equality Policies
;;; ============================================================================

(define-hot-record-type <merge-policy>
  (%make-merge-policy name equivalent-fn merge-fn)
  merge-policy?
  (name          merge-policy-name)
  (equivalent-fn merge-policy-equivalent?)
  (merge-fn      merge-policy-merge))

(define* (make-merge-policy name equivalent? #:optional (merge #f))
  (unless (symbol? name)
    (raise-assertion-error 'make-merge-policy
                           (format #f "name must be a symbol, got ~s" name)))
  (unless (procedure? equivalent?)
    (raise-assertion-error 'make-merge-policy
                           (format #f "equivalent? must be a procedure, got ~s" equivalent?)))
  (when (and merge (not (procedure? merge)))
    (raise-assertion-error 'make-merge-policy
                           (format #f "merge must be #f or a procedure, got ~s" merge)))
  (%make-merge-policy name equivalent? merge))

(define-once %referential-equality-policy
  (%make-merge-policy
   'referential-equality
   eq?
   (lambda (_prev current applied)
     (if (eq? current applied) (ok current) #f))))

(define-once %structural-equality-policy
  (%make-merge-policy
   'structural-equality
   equal?
   (lambda (_prev current applied)
     (if (equal? current applied) (ok current) #f))))

(define-once %never-equal-policy
  (%make-merge-policy
   'never-equal
   (lambda (_a _b) #f)
   (lambda (_prev _current _applied) #f)))

(define-inlinable (builtin-safe-policy? policy)
  (or (eq? policy %referential-equality-policy)
      (eq? policy %structural-equality-policy)
      (eq? policy %never-equal-policy)))

(define (policy-try-merge policy prev current applied)
  (let ((mf (merge-policy-merge policy)))
    (if mf
        (let ((res (mf prev current applied)))
          (cond
           ((ok? res) res)
           ((or (not res) (err? res)) #f)
           (else
            (raise-assertion-error
             'snapshot-apply!
             (format #f "merge policy ~a must return (ok val), #f, or (err ...), got ~s"
                     (merge-policy-name policy) res)))))
        (if ((merge-policy-equivalent? policy) current applied)
            (ok current)
            #f))))

;;; ============================================================================
;;; 3. Core MVCC Records, Zero-Alloc Fast Lock, & Global Runtime State
;;; ============================================================================

(define %preexisting-snapshot-id 1)
(define %max-stamp #x0fffffffffffffff)

(define-inlinable (next-record-stamp stamp)
  (if (>= stamp %max-stamp) 1 (+ stamp 1)))

(define-hot-record-type <state-record>
  (%make-state-record snapshot-id stamp value next)
  state-record?
  (snapshot-id state-record-snapshot-id set-state-record-snapshot-id!)
  (stamp       state-record-stamp       set-state-record-stamp!)
  (value       state-record-value       set-state-record-value!)
  (next        state-record-next        set-state-record-next!))

(define-hot-record-type <state-object>
  (%make-state-object id policy first-record)
  state-object?
  (id           state-object-id)
  (policy       state-object-policy)
  (first-record state-object-first-record set-state-object-first-record!))

(define-hot-record-type <derived-cache>
  (%make-derived-cache valid-sid valid-wc result deps-vec)
  derived-cache?
  (valid-sid derived-cache-valid-sid set-derived-cache-valid-sid!)
  (valid-wc  derived-cache-valid-wc  set-derived-cache-valid-wc!)
  (result    derived-cache-result    set-derived-cache-result!)
  (deps-vec  derived-cache-deps-vec  set-derived-cache-deps-vec!))

(define-hot-record-type <derived-state>
  (%make-derived-state id compute policy recompute-count-box first-record)
  derived-state?
  (id                  derived-state-id)
  (compute             derived-state-compute)
  (policy              derived-state-policy)
  (recompute-count-box derived-state-recompute-count-box)
  (first-record        derived-state-first-record set-derived-state-first-record!))

(define-hot-record-type <snapshot-pin>
  (%make-snapshot-pin token)
  snapshot-pin?
  (token snapshot-pin-token))

(define-hot-record-type <snapshot-lifecycle>
  (%make-snapshot-lifecycle token pin-id read-only? parent-lc invalid-box
                            pending-count self-released?
                            pending-ids-box scrub-ids-box modified-box deferred-scrubs-box
                            derived-box deferred-derived-scrubs-box)
  snapshot-lifecycle?
  (token                       lc-token)
  (pin-id                      lc-pin-id)
  (read-only?                  lc-read-only?)
  (parent-lc                   lc-parent-lc)
  (invalid-box                 lc-invalid-box)
  (pending-count               lc-pending-count  set-lc-pending-count!)
  (self-released?              lc-self-released? set-lc-self-released?!)
  (pending-ids-box             lc-pending-ids-box)
  (scrub-ids-box               lc-scrub-ids-box)
  (modified-box                lc-modified-box)
  (deferred-scrubs-box         lc-deferred-scrubs-box)
  (derived-box                 lc-derived-box)
  (deferred-derived-scrubs-box lc-deferred-derived-scrubs-box))

(define-hot-record-type <snapshot>
  (%make-snapshot id kind read-only? disposed? applied?
                  invalid-box parent previous-ids
                  modified-list modified-ht write-count
                  read-observer write-observer pin lifecycle)
  snapshot?
  (id             snapshot-id             set-snapshot-id!)
  (kind           snapshot-kind)
  (read-only?     snapshot-read-only?)
  (disposed?      snapshot-disposed?      set-snapshot-disposed?!)
  (applied?       snapshot-applied?       set-snapshot-applied?!)
  (invalid-box    snapshot-invalid-box)
  (parent         snapshot-parent)
  (previous-ids   snapshot-previous-ids   set-snapshot-previous-ids!)
  (modified-list  snapshot-modified-list  set-snapshot-modified-list!)
  (modified-ht    snapshot-modified-ht    set-snapshot-modified-ht!)
  (write-count    snapshot-write-count    set-snapshot-write-count!)
  (read-observer  snapshot-read-observer)
  (write-observer snapshot-write-observer)
  (pin            snapshot-pin            set-snapshot-pin!)
  (lifecycle      snapshot-lifecycle))

(define-inlinable (snapshot-invalid-set snap)
  (atomic-box-ref (snapshot-invalid-box snap)))

(define-inlinable (set-snapshot-invalid-set! snap inv)
  (atomic-box-set! (snapshot-invalid-box snap) inv))

(define-hot-record-type <snapshot-apply-failure>
  (%make-snapshot-apply-failure conflicts)
  snapshot-apply-failure?
  (conflicts snapshot-apply-failure-conflicts))

(define-once &guixmacs-snapshot-conflict
  (make-exception-type '&guixmacs-snapshot-conflict &error '(conflicts)))

(define %make-snapshot-conflict-ex
  (record-constructor &guixmacs-snapshot-conflict))

(define guixmacs-snapshot-conflict?
  (exception-predicate &guixmacs-snapshot-conflict))

(define snapshot-conflict-objects
  (exception-accessor &guixmacs-snapshot-conflict
                      (record-accessor &guixmacs-snapshot-conflict 'conflicts)))

(define (raise-snapshot-conflict conflicts)
  (raise-exception
   (make-exception
    (%make-snapshot-conflict-ex conflicts)
    (make-exception-with-message
     (format #f "snapshot-apply!: write conflict on ~a state object(s)"
             (length conflicts))))))

(define-once %unset-sentinel (list 'gm-derived-unset))
(define-once %disposed-read-sentinel (list 'gm-disposed-read))
(define-once %unreadable-rec-sentinel (list 'gm-unreadable-rec))
(define-once %cache-miss-sentinel (list 'gm-derived-cache-miss))
(define-once %need-custom-merges-sentinel (list 'gm-need-custom-merges))
(define-once %snapshot-lock (make-nonblocking-lock))
(define-once %next-object-id-box (make-atomic-box 0))
(define-once %next-pin-token-box (make-atomic-box 0))
(define-once %next-observer-id-box (make-atomic-box 0))
(define-once %orphan-pin-tokens-box (make-atomic-box '()))
(define-once %apply-observers-box (make-atomic-box '()))
(define-once %global-write-observers-box (make-atomic-box '()))
(define-once %snapshot-pin-guardian (make-guardian))
(define-once %snapshot-pin-pump-armed-box (make-atomic-box #f))

;; Fibers-isolated VM-native fluids (INV-F1: zero dynamic-wind barriers, 0-alloc fluid-ref).
(define-once %current-snapshot-fluid (make-fluid #f))
(define-once %current-read-observer-fluid (make-fluid #f))
(define-once %suppress-snapshot-read-observer-fluid (make-fluid #f))
(define-once %derived-eval-stack-fluid (make-fluid '()))
(define-once %raw-read-observers-fluid (make-fluid '()))
(define-once %observer-sessions-fluid (make-fluid '()))
(define-once %in-flight-sessions-fluid (make-fluid '()))

(define-hot-record-type <observer-session>
  (%make-observer-session obs phase scope record-fn seen-states seen-deriveds
                          states-rev deriveds-rev)
  observer-session?
  (obs           osess-obs)
  (phase         osess-phase)
  (scope         osess-scope)
  (record-fn     osess-record-fn     set-osess-record-fn!)
  (seen-states   osess-seen-states)
  (seen-deriveds osess-seen-deriveds)
  (states-rev    osess-states-rev    set-osess-states-rev!)
  (deriveds-rev  osess-deriveds-rev  set-osess-deriveds-rev!))

;; Global MVCC runtime vector preserved across hot-reload via define-once:
;;   slot 0: next-snapshot-id (starts at 3)
;;   slot 1: open-snapshots (<snapshot-id-set>, initially {2})
;;   slot 2: pin-table (alist of (token pin-id . lifecycle))
;;   slot 3: lowest-pinned-id (cached exact integer, initially 2)
;;   slot 4: global-snapshot (<snapshot> with id=2, kind='global)
(define-once %mvcc-rt
  (let ((g (%make-snapshot 2 'global #f #f #f
                           (make-atomic-box %empty-snapshot-id-set)
                           #f '() '() (make-hash-table 16) 0
                           #f #f #f #f)))
    (vector 3
            (sidset-set-raw %empty-snapshot-id-set 2)
            '()
            2
            g)))

(define-inlinable (rt-next-id)           (vector-ref %mvcc-rt 0))
(define-inlinable (rt-set-next-id! v)    (vector-set! %mvcc-rt 0 v))
(define-inlinable (rt-open-set)          (vector-ref %mvcc-rt 1))
(define-inlinable (rt-set-open-set! v)   (vector-set! %mvcc-rt 1 v))
(define-inlinable (rt-pin-table)         (vector-ref %mvcc-rt 2))
(define-inlinable (rt-set-pin-table! v)  (vector-set! %mvcc-rt 2 v))
(define-inlinable (rt-lowest-pin)        (vector-ref %mvcc-rt 3))
(define-inlinable (rt-set-lowest-pin! v) (vector-set! %mvcc-rt 3 v))
(define-inlinable (rt-global-snap)       (vector-ref %mvcc-rt 4))

;; Lock-free orphan pin collector (INV-F3: zero locks, zero yields in after-GC callback).
(define (push-orphan-pin-token! tok)
  (let loop ()
    (let ((cur (atomic-box-ref %orphan-pin-tokens-box)))
      (unless (eq? (atomic-box-compare-and-swap! %orphan-pin-tokens-box cur (cons tok cur)) cur)
        (loop)))))

(define (ensure-pin-pump-registered!)
  (when (eq? (atomic-box-compare-and-swap! %snapshot-pin-pump-armed-box #f #t) #f)
    (register-after-gc-callback!
     (make-guardian-pump
      %snapshot-pin-guardian
      (lambda (pin)
        (when (snapshot-pin? pin)
          (push-orphan-pin-token! (snapshot-pin-token pin))))))))

(ensure-pin-pump-registered!)

;; Zero-allocation spin/yield lock for strictly non-throwing pointer walks.
(define (fast-lock-contend! spins)
  (cond
   ((current-scheduler)
    (yield-current-task)
    (maybe-test-yield!))
   ((>= spins 16) (usleep 50))))

(define-syntax-rule (with-fast-lock lock body ...)
  (let ((dbox (%eval-cancel-defer-box)))
    (let acquire ((spins 0))
      (when dbox
        (atomic-box-set! dbox (+ (atomic-box-ref dbox) 1)))
      (if (eq? (atomic-box-compare-and-swap! lock #f #t) #f)
          (let ((res (begin body ...)))
            (atomic-box-set! lock #f)
            (when dbox
              (let ((rem (- (atomic-box-ref dbox) 1)))
                (atomic-box-set! dbox rem)
                (when (= rem 0)
                  (let ((chk (%eval-abort-check)))
                    (when chk (chk))))))
            res)
          (begin
            (when dbox
              (let ((rem (- (atomic-box-ref dbox) 1)))
                (atomic-box-set! dbox rem)
                (when (= rem 0)
                  (let ((chk (%eval-abort-check)))
                    (when chk (chk))))))
            (fast-lock-contend! spins)
            (acquire (+ spins 1)))))))

(define (recompute-lowest-pin-locked!)
  (let* ((open-lo (or (sidset-lowest-raw (rt-open-set)) (rt-next-id)))
         (min-p (let loop ((xs (rt-pin-table)) (m open-lo))
                  (if (null? xs)
                      m
                      (let ((v (cadr (car xs))))
                        (loop (cdr xs) (if (< v m) v m)))))))
    (rt-set-lowest-pin! min-p)
    min-p))

(define (sync-global-invalid-locked!)
  (let ((g (rt-global-snap)))
    (set-snapshot-invalid-set! g (sidset-clear-raw (rt-open-set) (snapshot-id g)))))

(define (lookup-pin-lifecycle-locked tok)
  (let loop ((xs (rt-pin-table)))
    (cond
     ((null? xs) #f)
     ((= (caar xs) tok) (cddr (car xs)))
     (else (loop (cdr xs))))))

(define (remove-pin-token-locked! tok)
  (let ((tbl (rt-pin-table)))
    (let loop ((xs tbl) (acc '()) (found? #f))
      (cond
       ((null? xs)
        (when found?
          (rt-set-pin-table! (reverse acc))))
       ((= (caar xs) tok)
        (loop (cdr xs) acc #t))
       (else
        (loop (cdr xs) (cons (car xs) acc) found?))))))

(define (clear-ids-from-sidset s ids)
  (let loop ((xs ids) (acc s))
    (if (null? xs)
        acc
        (loop (cdr xs) (sidset-clear-raw acc (car xs))))))

(define (decrement-lifecycle-locked! lc)
  (let ((rem (- (lc-pending-count lc) 1)))
    (set-lc-pending-count! lc rem)
    (when (<= rem 0)
        (let ((scrub-ids (atomic-box-swap! (lc-scrub-ids-box lc) '()))
              (mods (atomic-box-swap! (lc-modified-box lc) '()))
              (deferred (atomic-box-swap! (lc-deferred-scrubs-box lc) '()))
              (deriveds (atomic-box-swap! (lc-derived-box lc) '()))
              (def-deriveds (atomic-box-swap! (lc-deferred-derived-scrubs-box lc) '()))
              (pending-ids (atomic-box-swap! (lc-pending-ids-box lc) '())))
          (when (and (pair? scrub-ids) (pair? mods))
            (for-each (lambda (obj)
                        (scrub-records-for-ids-locked! (state-object-first-record obj) scrub-ids))
                      mods))
          (when (and (pair? scrub-ids) (pair? deriveds))
            (for-each (lambda (d)
                        (scrub-records-for-ids-locked! (derived-state-first-record d) scrub-ids))
                      deriveds))
          (when (pair? deferred)
            (for-each (lambda (pair)
                        (scrub-records-for-ids-locked! (state-object-first-record (car pair))
                                                       (cdr pair)))
                      deferred))
          (when (pair? def-deriveds)
            (for-each (lambda (pair)
                        (scrub-records-for-ids-locked! (derived-state-first-record (car pair))
                                                       (cdr pair)))
                      def-deriveds))
          (when (pair? pending-ids)
            (rt-set-open-set! (clear-ids-from-sidset (rt-open-set) pending-ids))
            (sync-global-invalid-locked!)
            (let* ((plc (lc-parent-lc lc))
                   (p-inv-box (and plc (lc-invalid-box plc))))
              (when p-inv-box
                (atomic-box-set! p-inv-box
                                 (clear-ids-from-sidset (atomic-box-ref p-inv-box) pending-ids)))))
          (remove-pin-token-locked! (lc-token lc))
          (let ((lo (recompute-lowest-pin-locked!)))
            (when (pair? deferred)
              (for-each (lambda (pair)
                          (compact-obscured-records-locked! (state-object-first-record (car pair)) lo))
                        deferred))
            (when (pair? def-deriveds)
              (for-each (lambda (pair)
                          (compact-obscured-records-locked! (derived-state-first-record (car pair)) lo))
                        def-deriveds))))
        (let ((plc (lc-parent-lc lc)))
          (when plc
            (decrement-lifecycle-locked! plc))))))

(define (release-self-lifecycle-locked! lc)
  (when (and lc (not (lc-self-released? lc)))
    (set-lc-self-released?! lc #t)
    (decrement-lifecycle-locked! lc)))

(define (drain-orphan-pins-locked!)
  (let ((orphans (atomic-box-swap! %orphan-pin-tokens-box '())))
    (unless (null? orphans)
      (for-each
       (lambda (tok)
         (let ((lc (lookup-pin-lifecycle-locked tok)))
           (if lc
               (release-self-lifecycle-locked! lc)
               (remove-pin-token-locked! tok))))
       orphans)
      (recompute-lowest-pin-locked!))))

(define (register-pin-locked! pin-id sid read-only? parent-lc invalid-box)
  (let* ((tok (atomic-next-id! %next-pin-token-box))
         (pin (%make-snapshot-pin tok))
         (init-ids (if read-only? '() (list sid)))
         (lc (%make-snapshot-lifecycle tok pin-id read-only? parent-lc invalid-box
                                       1 #f
                                       (make-atomic-box init-ids)
                                       (make-atomic-box init-ids)
                                       (make-atomic-box '())
                                       (make-atomic-box '())
                                       (make-atomic-box '())
                                       (make-atomic-box '()))))
    (when parent-lc
      (set-lc-pending-count! parent-lc (+ (lc-pending-count parent-lc) 1)))
    (rt-set-pin-table! (cons (cons tok (cons pin-id lc)) (rt-pin-table)))
    (when (< pin-id (rt-lowest-pin))
      (rt-set-lowest-pin! pin-id))
    (%snapshot-pin-guardian pin)
    (values pin lc)))

(define (alloc-snapshot-id-locked!)
  (let ((id (rt-next-id)))
    (when (> id %max-snapshot-id)
      (raise-assertion-error 'alloc-snapshot-id! "snapshot ID space exhausted"))
    (rt-set-next-id! (+ id 1))
    id))

;;; ============================================================================
;;; 4. MVCC Record Selection, CoW Pooling & Compaction
;;; ============================================================================

(define-inlinable (valid-record-id? rec-id sid invalid)
  (and (> rec-id 0)
       (<= rec-id sid)
       (not (sidset-has-raw? invalid rec-id))))

(define (readable-record-scan head sid invalid)
  ;; Pure zero-allocation walk picking valid record with maximum snapshot-id.
  (let loop ((cur head) (best #f) (best-id 0))
    (if (not cur)
        best
        (let ((rid (state-record-snapshot-id cur)))
          (if (and (> rid best-id)
                   (valid-record-id? rid sid invalid))
              (loop (state-record-next cur) cur rid)
              (loop (state-record-next cur) best best-id))))))

(define (readable-record-for-snapshot head snap)
  (with-fast-lock %snapshot-lock
    (readable-record-scan head (snapshot-id snap) (snapshot-invalid-set snap))))

(define (find-reusable-record-locked head lowest-pinned)
  ;; Find either a free slot (snapshot-id == 0) or an obscured slot (< lowest-pinned)
  ;; while strictly keeping the newest record < lowest-pinned as the baseline value.
  (let loop ((cur head) (obscured #f) (obscured-id 0))
    (if (not cur)
        #f
        (let ((rid (state-record-snapshot-id cur)))
          (cond
           ((= rid 0) cur)
           ((< rid lowest-pinned)
            (if (not obscured)
                (loop (state-record-next cur) cur rid)
                ;; Two records < lowest-pinned: recycle the strictly older one.
                (if (< rid obscured-id)
                    cur
                    obscured)))
           (else
            (loop (state-record-next cur) obscured obscured-id)))))))

(define (compact-obscured-records-locked! head lowest-pinned)
  ;; Scrub all records < lowest-pinned strictly older than the newest record < lowest-pinned
  ;; so dead payload references (e.g. old ropes/buffers) are never retained by pool nodes.
  (let ((newest-below #f)
        (newest-id 0))
    (let find-newest ((cur head))
      (when cur
        (let ((rid (state-record-snapshot-id cur)))
          (when (and (> rid 0) (< rid lowest-pinned) (> rid newest-id))
            (set! newest-below cur)
            (set! newest-id rid)))
        (find-newest (state-record-next cur))))
    (when newest-below
      (let scrub ((cur head))
        (when cur
          (let ((rid (state-record-snapshot-id cur)))
            (when (and (> rid 0)
                       (< rid lowest-pinned)
                       (not (eq? cur newest-below)))
              (set-state-record-snapshot-id! cur 0)
              (set-state-record-value! cur #f)))
          (scrub (state-record-next cur)))))))

(define (scrub-records-for-ids-locked! head ids)
  (let loop ((cur head))
    (when cur
      (when (memv (state-record-snapshot-id cur) ids)
        (set-state-record-snapshot-id! cur 0)
        (set-state-record-value! cur #f))
      (loop (state-record-next cur)))))

(define (writable-record-alloc-locked! obj-head-get obj-head-set! sid new-val)
  (let* ((head (obj-head-get))
         (reuse (find-reusable-record-locked head (rt-lowest-pin))))
    (if reuse
        (begin
          (set-state-record-snapshot-id! reuse 0)
          (set-state-record-value! reuse new-val)
          (set-state-record-stamp! reuse (next-record-stamp (state-record-stamp reuse)))
          (set-state-record-snapshot-id! reuse sid)
          reuse)
        (let ((fresh (%make-state-record sid 1 new-val head)))
          (obj-head-set! fresh)
          fresh))))

(define (snapshot-record-modified-locked! snap obj)
  (let ((ht (snapshot-modified-ht snap)))
    (unless (hashq-ref ht obj)
      (hashq-set! ht obj #t)
      (let ((next (cons obj (snapshot-modified-list snap)))
            (lc (snapshot-lifecycle snap)))
        (set-snapshot-modified-list! snap next)
        (when lc
          (atomic-box-set! (lc-modified-box lc) next))))))

(define (snapshot-uncommitted? snap)
  (let loop ((s snap))
    (and s
         (or (eq? (snapshot-kind s) 'mutable)
             (eq? (snapshot-kind s) 'nested-mutable)
             (loop (snapshot-parent s))))))

(define (nearest-mutable-ancestor snap)
  (let loop ((s snap))
    (cond
     ((not s) #f)
     ((or (eq? (snapshot-kind s) 'mutable)
          (eq? (snapshot-kind s) 'nested-mutable))
      s)
     (else (loop (snapshot-parent s))))))

(define (snapshot-record-derived-locked! snap d)
  (let* ((owner (nearest-mutable-ancestor snap))
         (lc (and owner (snapshot-lifecycle owner))))
    (when lc
      (let ((cur (atomic-box-ref (lc-derived-box lc))))
        (unless (memq d cur)
          (atomic-box-set! (lc-derived-box lc) (cons d cur)))))))

(define (snapshot-all-write-ids snap)
  (cons (snapshot-id snap) (snapshot-previous-ids snap)))

(define (snapshot-base-invalid-set snap)
  ;; Invalid set excluding all writes made by SNAP itself.
  (let loop ((ids (snapshot-all-write-ids snap))
             (inv (snapshot-invalid-set snap)))
    (if (null? ids)
        inv
        (loop (cdr ids) (sidset-set-raw inv (car ids))))))

(define (find-newest-record-in-ids head ids)
  (let loop ((cur head) (best #f) (best-id 0))
    (if (not cur)
        best
        (let ((rid (state-record-snapshot-id cur)))
          (if (and (> rid best-id) (memv rid ids))
              (loop (state-record-next cur) cur rid)
              (loop (state-record-next cur) best best-id))))))

;;; ============================================================================
;;; 5. Observers & Snapshot Context Accessors
;;; ============================================================================

(define (global-snapshot)
  (rt-global-snap))

(define (current-snapshot)
  (or (fluid-ref %current-snapshot-fluid)
      (rt-global-snap)))

(define (assert-snapshot who x)
  (unless (snapshot? x)
    (raise-assertion-error who (format #f "expected <snapshot>, got ~s" x))))

(define (assert-live-snapshot-locked who s)
  (when (snapshot-disposed? s)
    (raise-assertion-error who "snapshot has already been disposed")))

(define (assert-live-snapshot who s)
  (assert-snapshot who s)
  (when (with-fast-lock %snapshot-lock (snapshot-disposed? s))
    (raise-assertion-error who "snapshot has already been disposed")))

(define (snapshot-modified snap)
  (assert-snapshot 'snapshot-modified snap)
  (with-nonblocking-lock %snapshot-lock
    (lambda () (reverse (snapshot-modified-list snap)))))

(define (snapshot-has-pending-changes? snap)
  (assert-snapshot 'snapshot-has-pending-changes? snap)
  (with-fast-lock %snapshot-lock
    (pair? (snapshot-modified-list snap))))

(define (compose-observers inner outer)
  (cond
   ((not inner) outer)
   ((not outer) inner)
   (else (lambda (obj) (inner obj) (outer obj)))))

(define (notify-read-observer! obj)
  (let ((obs (fluid-ref %current-read-observer-fluid)))
    (when obs (obs obj)))
  (let ((snap (fluid-ref %current-snapshot-fluid)))
    (when (and snap (not (fluid-ref %suppress-snapshot-read-observer-fluid)))
      (let ((sobs (snapshot-read-observer snap)))
        (when sobs (sobs obj))))))

(define (without-read-observation thunk)
  (unless (procedure? thunk)
    (raise-assertion-error 'without-read-observation
                           (format #f "expected procedure, got ~s" thunk)))
  (with-fluid* %suppress-snapshot-read-observer-fluid #t
    (lambda ()
      (with-fluid* %current-read-observer-fluid #f
        (lambda ()
          (with-fluid* %raw-read-observers-fluid '()
            (lambda ()
              (with-fluid* %observer-sessions-fluid '()
                (lambda ()
                  (with-fluid* %in-flight-sessions-fluid '()
                    thunk))))))))))

(define (build-read-observer-dispatcher raw-list sess-list)
  (cond
   ((and (null? raw-list) (null? sess-list))
    #f)
   ((and (null? raw-list) (null? (cdr sess-list)))
    (osess-record-fn (car sess-list)))
   ((and (null? sess-list) (null? (cdr raw-list)))
    (car raw-list))
   (else
    (lambda (obj)
      (let lp-s ((ss sess-list))
        (unless (null? ss)
          ((osess-record-fn (car ss)) obj)
          (lp-s (cdr ss))))
      (let lp-r ((rs raw-list))
        (unless (null? rs)
          ((car rs) obj)
          (lp-r (cdr rs))))))))

(define (observe-reads read-observer thunk)
  (unless (procedure? read-observer)
    (raise-assertion-error 'observe-reads
                           (format #f "read-observer must be a procedure, got ~s" read-observer)))
  (unless (procedure? thunk)
    (raise-assertion-error 'observe-reads
                           (format #f "thunk must be a procedure, got ~s" thunk)))
  (let* ((next-raw (cons read-observer (fluid-ref %raw-read-observers-fluid)))
         (next-sess (fluid-ref %observer-sessions-fluid))
         (next-inflight (fluid-ref %in-flight-sessions-fluid))
         (dispatch (build-read-observer-dispatcher next-raw next-sess)))
    (with-fluid* %raw-read-observers-fluid next-raw
      (lambda ()
        (with-fluid* %observer-sessions-fluid next-sess
          (lambda ()
            (with-fluid* %in-flight-sessions-fluid next-inflight
              (lambda ()
                (with-fluid* %current-read-observer-fluid dispatch thunk)))))))))

(define (register-observer-in-box! box proc)
  (let ((id (atomic-next-id! %next-observer-id-box)))
    (let push ()
      (let ((cur (atomic-box-ref box)))
        (unless (eq? (atomic-box-compare-and-swap! box cur (cons (cons id proc) cur)) cur)
          (push))))
    (lambda ()
      (let rm ()
        (let* ((cur (atomic-box-ref box))
               (next (filter (lambda (p) (not (= (car p) id))) cur)))
          (unless (eq? (atomic-box-compare-and-swap! box cur next) cur)
            (rm))))
      #t)))

(define (register-apply-observer! proc)
  (unless (procedure? proc)
    (raise-assertion-error 'register-apply-observer!
                           (format #f "expected procedure, got ~s" proc)))
  (register-observer-in-box! %apply-observers-box proc))

(define (register-global-write-observer! proc)
  (unless (procedure? proc)
    (raise-assertion-error 'register-global-write-observer!
                           (format #f "expected procedure, got ~s" proc)))
  (register-observer-in-box! %global-write-observers-box proc))

(define (call-with-committed-global-context thunk)
  (with-fluid* %current-snapshot-fluid #f
    (lambda ()
      (with-fluid* %suppress-snapshot-read-observer-fluid #f
        (lambda ()
          (with-fluid* %current-read-observer-fluid #f
            (lambda ()
              (with-fluid* %raw-read-observers-fluid '()
                (lambda ()
                  (with-fluid* %observer-sessions-fluid '()
                    (lambda ()
                      (with-fluid* %in-flight-sessions-fluid '()
                        (lambda ()
                          (with-fluid* %derived-eval-stack-fluid '()
                            thunk))))))))))))))

(define (dispatch-apply-observers! modified snap)
  (when (pair? modified)
    (let ((obs-list (atomic-box-ref %apply-observers-box)))
      (when (pair? obs-list)
        (call-with-committed-global-context
         (lambda ()
           (for-each (lambda (entry) ((cdr entry) modified snap))
                     (reverse obs-list))))))))

(define (dispatch-global-write-observers! obj)
  (let ((obs-list (atomic-box-ref %global-write-observers-box)))
    (when (pair? obs-list)
      (call-with-committed-global-context
       (lambda ()
         (for-each (lambda (entry) ((cdr entry) obj))
                   (reverse obs-list)))))))

;;; ============================================================================
;;; 6. <state-object> API
;;; ============================================================================

(define* (make-state initial #:key (policy %referential-equality-policy))
  (unless (merge-policy? policy)
    (raise-assertion-error 'make-state
                           (format #f "expected <merge-policy>, got ~s" policy)))
  (let* ((snap (current-snapshot))
         (kind (snapshot-kind snap))
         (id (atomic-next-id! %next-object-id-box)))
    (cond
     ((or (eq? kind 'mutable) (eq? kind 'nested-mutable))
      (with-nonblocking-lock %snapshot-lock
        (lambda ()
          (drain-orphan-pins-locked!)
          (when (snapshot-disposed? snap)
            (raise-assertion-error 'make-state "cannot create state inside a disposed snapshot"))
          (when (snapshot-applied? snap)
            (raise-assertion-error 'make-state
                                   "cannot create state inside an already-applied snapshot"))
          (let ((obj (%make-state-object
                      id policy (%make-state-record (snapshot-id snap) 1 initial #f))))
            (snapshot-record-modified-locked! snap obj)
            (set-snapshot-write-count! snap (+ (snapshot-write-count snap) 1))
            obj))))
     ((eq? kind 'global)
      (%make-state-object id policy (%make-state-record %preexisting-snapshot-id 1 initial #f)))
     (else
      (when (with-fast-lock %snapshot-lock (snapshot-disposed? snap))
        (raise-assertion-error 'make-state "cannot create state inside a disposed snapshot"))
      (%make-state-object id policy (%make-state-record %preexisting-snapshot-id 1 initial #f))))))

(define (state-object-read-raw obj notify?)
  (let* ((snap (or (fluid-ref %current-snapshot-fluid) (rt-global-snap)))
         (val (with-fast-lock %snapshot-lock
                (if (snapshot-disposed? snap)
                    %disposed-read-sentinel
                    (let ((rec (readable-record-scan (state-object-first-record obj)
                                                     (snapshot-id snap)
                                                     (snapshot-invalid-set snap))))
                      (if rec
                          (state-record-value rec)
                          %unreadable-rec-sentinel))))))
    (cond
     ((eq? val %disposed-read-sentinel)
      (raise-assertion-error 'state-ref "cannot read state in a disposed snapshot"))
     ((eq? val %unreadable-rec-sentinel)
      (raise-assertion-error
       'state-ref
       "reading a state object created after snapshot was taken or in an uncommitted snapshot"))
     (else
      (when notify?
        (notify-read-observer! obj))
      val))))

(define (state-ref obj)
  (cond
   ((state-object? obj) (state-object-read-raw obj #t))
   ((derived-state? obj) (derived-state-read-raw obj #t))
   (else
    (raise-assertion-error 'state-ref
                           (format #f "expected <state-object> or <derived-state>, got ~s" obj)))))

(define (state-peek obj)
  (cond
   ((state-object? obj) (state-object-read-raw obj #f))
   ((derived-state? obj) (derived-state-read-raw obj #f))
   (else
    (raise-assertion-error 'state-peek
                           (format #f "expected <state-object> or <derived-state>, got ~s" obj)))))

(define (state-set! obj new-val)
  (unless (state-object? obj)
    (raise-assertion-error 'state-set!
                           (format #f "expected <state-object>, got ~s" obj)))
  (let ((snap (current-snapshot)))
    (when (snapshot-read-only? snap)
      (raise-assertion-error 'state-set! "cannot modify state in a read-only snapshot"))
    (let* ((policy (state-object-policy obj))
           (equiv? (merge-policy-equivalent? policy))
           (wrote?
            (if (builtin-safe-policy? policy)
                (with-nonblocking-lock %snapshot-lock
                  (lambda ()
                    (drain-orphan-pins-locked!)
                    (when (snapshot-disposed? snap)
                      (raise-assertion-error 'state-set! "cannot modify state in a disposed snapshot"))
                    (when (snapshot-applied? snap)
                      (raise-assertion-error 'state-set!
                                             "cannot modify state in an already-applied snapshot"))
                    (let* ((sid (snapshot-id snap))
                           (inv (snapshot-invalid-set snap))
                           (head (state-object-first-record obj))
                           (cur (readable-record-scan head sid inv)))
                      (unless cur
                        (raise-assertion-error
                         'state-set!
                         "modifying a state object created after snapshot was taken or in an uncommitted snapshot"))
                      (if (equiv? (state-record-value cur) new-val)
                          #f
                          (begin
                            (if (= (state-record-snapshot-id cur) sid)
                                (begin
                                  (set-state-record-value! cur new-val)
                                  (set-state-record-stamp!
                                   cur (next-record-stamp (state-record-stamp cur))))
                                (writable-record-alloc-locked!
                                 (lambda () (state-object-first-record obj))
                                 (lambda (r) (set-state-object-first-record! obj r))
                                 sid new-val))
                            (snapshot-record-modified-locked! snap obj)
                            (set-snapshot-write-count! snap (+ (snapshot-write-count snap) 1))
                            #t)))))
                ;; Custom <merge-policy>: evaluate equivalent? outside %snapshot-lock
                ;; under without-read-observation with optimistic (record, stamp) validation.
                (let retry ()
                  (let* ((snap-rec
                          (with-nonblocking-lock %snapshot-lock
                            (lambda ()
                              (drain-orphan-pins-locked!)
                              (when (snapshot-disposed? snap)
                                (raise-assertion-error 'state-set! "cannot modify state in a disposed snapshot"))
                              (when (snapshot-applied? snap)
                                (raise-assertion-error 'state-set!
                                                       "cannot modify state in an already-applied snapshot"))
                              (let* ((sid (snapshot-id snap))
                                     (inv (snapshot-invalid-set snap))
                                     (cur (readable-record-scan (state-object-first-record obj) sid inv)))
                                (unless cur
                                  (raise-assertion-error
                                   'state-set!
                                   "modifying a state object created after snapshot was taken or in an uncommitted snapshot"))
                                (vector cur (state-record-stamp cur) (state-record-value cur))))))
                         (cur0 (vector-ref snap-rec 0))
                         (stamp0 (vector-ref snap-rec 1))
                         (val0 (vector-ref snap-rec 2))
                         (same? (without-read-observation (lambda () (equiv? val0 new-val))))
                         (commit-res
                          (with-nonblocking-lock %snapshot-lock
                            (lambda ()
                              (drain-orphan-pins-locked!)
                              (when (snapshot-disposed? snap)
                                (raise-assertion-error 'state-set! "cannot modify state in a disposed snapshot"))
                              (when (snapshot-applied? snap)
                                (raise-assertion-error 'state-set!
                                                       "cannot modify state in an already-applied snapshot"))
                              (let* ((sid (snapshot-id snap))
                                     (inv (snapshot-invalid-set snap))
                                     (cur2 (readable-record-scan (state-object-first-record obj) sid inv)))
                                (cond
                                 ((not (and cur2
                                            (eq? cur2 cur0)
                                            (= (state-record-stamp cur2) stamp0)))
                                  'retry)
                                 (same? #f)
                                 (else
                                  (if (= (state-record-snapshot-id cur2) sid)
                                      (begin
                                        (set-state-record-value! cur2 new-val)
                                        (set-state-record-stamp!
                                         cur2 (next-record-stamp (state-record-stamp cur2))))
                                      (writable-record-alloc-locked!
                                       (lambda () (state-object-first-record obj))
                                       (lambda (r) (set-state-object-first-record! obj r))
                                       sid new-val))
                                  (snapshot-record-modified-locked! snap obj)
                                  (set-snapshot-write-count! snap (+ (snapshot-write-count snap) 1))
                                  #t)))))))
                    (if (eq? commit-res 'retry)
                        (retry)
                        commit-res))))))
      (when wrote?
        (let ((wobs (snapshot-write-observer snap)))
          (when wobs (wobs obj)))
        (when (eq? (snapshot-kind snap) 'global)
          (dispatch-global-write-observers! obj))
        (maybe-test-yield!))
      new-val)))

(define (state-update! obj proc)
  (unless (state-object? obj)
    (raise-assertion-error 'state-update!
                           (format #f "expected <state-object>, got ~s" obj)))
  (unless (procedure? proc)
    (raise-assertion-error 'state-update!
                           (format #f "expected procedure, got ~s" proc)))
  (state-set! obj (proc (state-ref obj))))

(define (state-record-count obj)
  (let ((head (cond
               ((state-object? obj) (state-object-first-record obj))
               ((derived-state? obj) (derived-state-first-record obj))
               (else
                (raise-assertion-error
                 'state-record-count
                 (format #f "expected <state-object> or <derived-state>, got ~s" obj))))))
    (with-fast-lock %snapshot-lock
      (let loop ((cur head) (n 0))
        (if (not cur) n (loop (state-record-next cur) (+ n 1)))))))

(define (state-active-record-count obj)
  (let ((head (cond
               ((state-object? obj) (state-object-first-record obj))
               ((derived-state? obj) (derived-state-first-record obj))
               (else
                (raise-assertion-error
                 'state-active-record-count
                 (format #f "expected <state-object> or <derived-state>, got ~s" obj))))))
    (with-fast-lock %snapshot-lock
      (let loop ((cur head) (n 0))
        (if (not cur)
            n
            (loop (state-record-next cur)
                  (if (> (state-record-snapshot-id cur) 0) (+ n 1) n)))))))

;;; ============================================================================
;;; 7. Snapshot Lifecycle, Global Advance, Nesting & Conflict Resolution
;;; ============================================================================

(define (advance-global-snapshot-locked!)
  ;; Commits global snapshot's current write ID and rotates global to a fresh ID.
  ;; Returns (values committed-gid modified-list).
  (drain-orphan-pins-locked!)
  (let* ((g (rt-global-snap))
         (old-gid (snapshot-id g))
         (old-mod (reverse (snapshot-modified-list g)))
         (new-gid (alloc-snapshot-id-locked!))
         (open-without-old (sidset-clear-raw (rt-open-set) old-gid))
         (open-with-new (sidset-set-raw open-without-old new-gid)))
    (rt-set-open-set! open-with-new)
    (set-snapshot-id! g new-gid)
    (set-snapshot-modified-list! g '())
    (set-snapshot-modified-ht! g (make-hash-table 16))
    (sync-global-invalid-locked!)
    (let ((lo (recompute-lowest-pin-locked!)))
      (for-each (lambda (obj)
                  (compact-obscured-records-locked! (state-object-first-record obj) lo))
                old-mod))
    (values old-gid old-mod)))

(define (advance-global-snapshot!)
  (call-with-values
    (lambda ()
      (with-nonblocking-lock %snapshot-lock
        advance-global-snapshot-locked!))
    (lambda (_old-gid old-mod)
      (dispatch-apply-observers! old-mod (rt-global-snap))
      (maybe-test-yield!)
      (snapshot-id (rt-global-snap)))))

(define (snapshot-send-apply-notifications!)
  (let ((pending? (snapshot-has-pending-changes? (rt-global-snap))))
    (when pending?
      (advance-global-snapshot!))
    pending?))

(define (effective-parent-read-observer parent)
  (if (and (fluid-ref %suppress-snapshot-read-observer-fluid)
           (eq? parent (fluid-ref %current-snapshot-fluid)))
      #f
      (snapshot-read-observer parent)))

(define (call-in-snapshot-fluid snap thunk)
  (if (eq? snap (fluid-ref %current-snapshot-fluid))
      (with-fluid* %current-snapshot-fluid snap thunk)
      (with-fluid* %suppress-snapshot-read-observer-fluid #f
        (lambda ()
          (with-fluid* %current-snapshot-fluid snap thunk)))))

(define (take-snapshot-internal read-observer out-box)
  (when (snapshot-has-pending-changes? (rt-global-snap))
    (advance-global-snapshot!))
  (call-with-values
    (lambda ()
      (with-nonblocking-lock %snapshot-lock
        (lambda ()
          (call-with-values advance-global-snapshot-locked!
            (lambda (committed-gid old-mod)
              ;; Committed global writes up to committed-gid are visible; all other
              ;; currently open snapshots (including the new global ID) are invalid.
              (let* ((inv (sidset-clear-raw (rt-open-set) committed-gid))
                     (pin-id (let ((lo (sidset-lowest-raw inv)))
                               (if (and lo (< lo committed-gid)) lo committed-gid))))
                (call-with-values (lambda () (register-pin-locked! pin-id committed-gid #t #f #f))
                  (lambda (pin lc)
                    (let ((snap (%make-snapshot committed-gid 'read-only #t #f #f
                                                (make-atomic-box inv) #f '() '() #f 0
                                                read-observer #f pin lc)))
                      (when out-box
                        (atomic-box-set! out-box snap))
                      (values snap old-mod))))))))))
    (lambda (snap old-mod)
      (if out-box
          (begin
            (dispatch-apply-observers! old-mod (rt-global-snap))
            (maybe-test-yield!)
            snap)
          (if (or (pair? old-mod) (%test-yield-hook))
              (let ((ok-ret? #f))
                (call-with-eval-cleanup
                  (lambda () (unless ok-ret? (snapshot-dispose! snap)))
                  (lambda ()
                    (dispatch-apply-observers! old-mod (rt-global-snap))
                    (maybe-test-yield!)
                    (set! ok-ret? #t)))
                snap)
              snap)))))

(define* (take-snapshot #:key (read-observer #f))
  (when (and read-observer (not (procedure? read-observer)))
    (raise-assertion-error 'take-snapshot
                           (format #f "read-observer must be #f or procedure, got ~s" read-observer)))
  (take-snapshot-internal read-observer #f))

(define (take-mutable-snapshot-internal read-observer write-observer out-box)
  (when (snapshot-has-pending-changes? (rt-global-snap))
    (advance-global-snapshot!))
  (call-with-values
    (lambda ()
      (with-nonblocking-lock %snapshot-lock
        (lambda ()
          (call-with-values advance-global-snapshot-locked!
            (lambda (_committed-gid old-mod)
              (let* ((inv (rt-open-set))
                     (mid (alloc-snapshot-id-locked!))
                     (next-open (sidset-set-raw inv mid))
                     (pin-id (let ((lo (sidset-lowest-raw inv)))
                               (if (and lo (< lo mid)) lo mid))))
                (let ((inv-box (make-atomic-box inv)))
                  (call-with-values (lambda () (register-pin-locked! pin-id mid #f #f inv-box))
                    (lambda (pin lc)
                      (let ((snap (%make-snapshot mid 'mutable #f #f #f
                                                  inv-box #f '() '() (make-hash-table 16) 0
                                                  read-observer write-observer pin lc)))
                        (rt-set-open-set! next-open)
                        (sync-global-invalid-locked!)
                        (recompute-lowest-pin-locked!)
                        (when out-box
                          (atomic-box-set! out-box snap))
                        (values snap old-mod)))))))))))
    (lambda (snap old-mod)
      (if out-box
          (begin
            (dispatch-apply-observers! old-mod (rt-global-snap))
            (maybe-test-yield!)
            snap)
          (if (or (pair? old-mod) (%test-yield-hook))
              (let ((ok-ret? #f))
                (call-with-eval-cleanup
                  (lambda () (unless ok-ret? (snapshot-dispose! snap)))
                  (lambda ()
                    (dispatch-apply-observers! old-mod (rt-global-snap))
                    (maybe-test-yield!)
                    (set! ok-ret? #t)))
                snap)
              snap)))))

(define* (take-mutable-snapshot #:key (read-observer #f) (write-observer #f))
  (when (and read-observer (not (procedure? read-observer)))
    (raise-assertion-error 'take-mutable-snapshot
                           (format #f "read-observer must be #f or procedure, got ~s" read-observer)))
  (when (and write-observer (not (procedure? write-observer)))
    (raise-assertion-error 'take-mutable-snapshot
                           (format #f "write-observer must be #f or procedure, got ~s" write-observer)))
  (take-mutable-snapshot-internal read-observer write-observer #f))

(define (rotate-mutable-parent-locked! parent)
  ;; Freezes parent's existing writes at old-pid (recorded in parent.previous-ids)
  ;; and assigns parent a fresh open write ID so nested snapshots remain isolated
  ;; from subsequent parent writes. Any IDs strictly between old-pid and new-pid
  ;; were allocated after parent opened (committed or open in sibling snapshots)
  ;; and must be added to parent.invalid so rotating parent.id upward never exposes them.
  (let* ((old-pid (snapshot-id parent))
         (new-pid (alloc-snapshot-id-locked!))
         (next-inv (let loop ((k (+ old-pid 1)) (inv (snapshot-invalid-set parent)))
                     (if (>= k new-pid)
                         inv
                         (loop (+ k 1) (sidset-set-raw inv k))))))
    (set-snapshot-previous-ids! parent (cons old-pid (snapshot-previous-ids parent)))
    (set-snapshot-id! parent new-pid)
    (set-snapshot-invalid-set! parent next-inv)
    (let ((plc (snapshot-lifecycle parent)))
      (when plc
        (let ((all-ids (snapshot-all-write-ids parent)))
          (atomic-box-set! (lc-pending-ids-box plc) all-ids)
          (atomic-box-set! (lc-scrub-ids-box plc) all-ids))))
    (rt-set-open-set! (sidset-set-raw (rt-open-set) new-pid))
    (sync-global-invalid-locked!)
    (recompute-lowest-pin-locked!)
    (values old-pid new-pid)))

(define* (take-nested-snapshot #:optional (parent (current-snapshot)) #:key (read-observer #f))
  (assert-live-snapshot 'take-nested-snapshot parent)
  (when (and read-observer (not (procedure? read-observer)))
    (raise-assertion-error 'take-nested-snapshot
                           (format #f "read-observer must be #f or procedure, got ~s" read-observer)))
  (let ((kind (snapshot-kind parent)))
    (cond
     ((eq? kind 'global)
      (take-snapshot #:read-observer read-observer))
     ((snapshot-read-only? parent)
      (with-nonblocking-lock %snapshot-lock
        (lambda ()
          (drain-orphan-pins-locked!)
          (assert-live-snapshot-locked 'take-nested-snapshot parent)
          (let* ((pid (snapshot-id parent))
                 (inv (snapshot-invalid-set parent))
                 (pin-id (let ((lo (sidset-lowest-raw inv)))
                           (if (and lo (< lo pid)) lo pid)))
                 (robs (compose-observers read-observer (effective-parent-read-observer parent))))
            (call-with-values
              (lambda () (register-pin-locked! pin-id pid #t (snapshot-lifecycle parent) #f))
              (lambda (pin lc)
                (%make-snapshot pid 'nested-read-only #t #f #f
                                (make-atomic-box inv) parent '() '() #f 0
                                robs #f pin lc)))))))
     (else
      (with-nonblocking-lock %snapshot-lock
        (lambda ()
          (drain-orphan-pins-locked!)
          (assert-live-snapshot-locked 'take-nested-snapshot parent)
          (when (snapshot-applied? parent)
            (raise-assertion-error 'take-nested-snapshot
                                   "cannot take nested snapshot of an already-applied snapshot"))
          (call-with-values (lambda () (rotate-mutable-parent-locked! parent))
            (lambda (old-pid new-pid)
              ;; Child sees parent's writes up to old-pid, NOT new-pid.
              (let* ((inv (sidset-set-raw (snapshot-invalid-set parent) new-pid))
                     (pin-id (let ((lo (sidset-lowest-raw inv)))
                               (if (and lo (< lo old-pid)) lo old-pid)))
                     (robs (compose-observers read-observer (effective-parent-read-observer parent))))
                (call-with-values
                  (lambda () (register-pin-locked! pin-id old-pid #t (snapshot-lifecycle parent) #f))
                  (lambda (pin lc)
                    (%make-snapshot old-pid 'nested-read-only #t #f #f
                                    (make-atomic-box inv) parent '() '() #f 0
                                    robs #f pin lc))))))))))))

(define (take-nested-mutable-snapshot-internal parent read-observer write-observer out-box)
  (if (eq? (snapshot-kind parent) 'global)
      (take-mutable-snapshot-internal read-observer write-observer out-box)
      (with-nonblocking-lock %snapshot-lock
        (lambda ()
          (drain-orphan-pins-locked!)
          (assert-live-snapshot-locked 'take-nested-mutable-snapshot parent)
          (when (snapshot-applied? parent)
            (raise-assertion-error 'take-nested-mutable-snapshot
                                   "cannot take nested mutable snapshot of an already-applied snapshot"))
          (call-with-values (lambda () (rotate-mutable-parent-locked! parent))
            (lambda (_old-pid new-pid)
              (let* ((nid (alloc-snapshot-id-locked!))
                     ;; Nested sees everything parent saw up to old-pid, excludes parent's
                     ;; future new-pid and all currently invalid IDs in parent.
                     (n-inv (sidset-set-raw (snapshot-invalid-set parent) new-pid))
                     (pin-id (let ((lo (sidset-lowest-raw n-inv)))
                               (if (and lo (< lo nid)) lo nid)))
                     (robs (compose-observers read-observer (effective-parent-read-observer parent)))
                     (wobs (compose-observers write-observer (snapshot-write-observer parent))))
                (let ((inv-box (make-atomic-box n-inv)))
                  (call-with-values
                    (lambda () (register-pin-locked! pin-id nid #f (snapshot-lifecycle parent) inv-box))
                    (lambda (pin lc)
                      (let ((snap (%make-snapshot nid 'nested-mutable #f #f #f
                                                  inv-box parent '() '() (make-hash-table 16) 0
                                                  robs wobs pin lc)))
                        (rt-set-open-set! (sidset-set-raw (rt-open-set) nid))
                        (set-snapshot-invalid-set! parent (sidset-set-raw (snapshot-invalid-set parent) nid))
                        (sync-global-invalid-locked!)
                        (recompute-lowest-pin-locked!)
                        (when out-box
                          (atomic-box-set! out-box snap))
                        snap)))))))))))

(define* (take-nested-mutable-snapshot #:optional (parent (current-snapshot))
                                       #:key (read-observer #f) (write-observer #f))
  (assert-live-snapshot 'take-nested-mutable-snapshot parent)
  (when (snapshot-read-only? parent)
    (raise-assertion-error 'take-nested-mutable-snapshot
                           "cannot take nested mutable snapshot from a read-only snapshot"))
  (when (and read-observer (not (procedure? read-observer)))
    (raise-assertion-error 'take-nested-mutable-snapshot
                           (format #f "read-observer must be #f or procedure, got ~s" read-observer)))
  (when (and write-observer (not (procedure? write-observer)))
    (raise-assertion-error 'take-nested-mutable-snapshot
                           (format #f "write-observer must be #f or procedure, got ~s" write-observer)))
  (take-nested-mutable-snapshot-internal parent read-observer write-observer #f))

(define (release-snapshot-open-ids-locked! snap)
  (let loop ((ids (snapshot-all-write-ids snap)) (open (rt-open-set)))
    (if (null? ids)
        (begin
          (rt-set-open-set! open)
          (sync-global-invalid-locked!))
        (loop (cdr ids) (sidset-clear-raw open (car ids))))))

(define (snapshot-dispose! snap)
  (assert-snapshot 'snapshot-dispose! snap)
  (when (eq? (snapshot-kind snap) 'global)
    (raise-assertion-error 'snapshot-dispose! "cannot dispose the global snapshot"))
  (with-nonblocking-lock %snapshot-lock
    (lambda ()
      (drain-orphan-pins-locked!)
      (unless (snapshot-disposed? snap)
        (set-snapshot-disposed?! snap #t)
        (set-snapshot-modified-list! snap '())
        (when (snapshot-modified-ht snap)
          (hash-clear! (snapshot-modified-ht snap)))
        (set-snapshot-pin! snap #f)
        (release-self-lifecycle-locked! (snapshot-lifecycle snap)))))
  #t)

(define (lookup-cached-merge merge-cache obj base-rec cur-rec applied-rec)
  (let ((entry (assq obj merge-cache)))
    (and entry
         (let ((v (cdr entry)))
           (and (eq? (vector-ref v 0) base-rec)
                (= (vector-ref v 1) (state-record-stamp base-rec))
                (eq? (vector-ref v 2) cur-rec)
                (= (vector-ref v 3) (state-record-stamp cur-rec))
                (eq? (vector-ref v 4) applied-rec)
                (= (vector-ref v 5) (state-record-stamp applied-rec))
                (cons #t (vector-ref v 6)))))))

(define (evaluate-custom-merges context-snap reqs prev-cache)
  (with-fluid* %current-snapshot-fluid context-snap
    (lambda ()
      (without-read-observation
       (lambda ()
         (let loop ((xs reqs) (acc prev-cache))
           (if (null? xs)
               acc
               (let* ((v (car xs))
                      (obj (vector-ref v 0))
                      (policy (vector-ref v 1))
                      (base-rec (vector-ref v 2))
                      (base-stamp (vector-ref v 3))
                      (base-val (vector-ref v 4))
                      (cur-rec (vector-ref v 5))
                      (cur-stamp (vector-ref v 6))
                      (cur-val (vector-ref v 7))
                      (app-rec (vector-ref v 8))
                      (app-stamp (vector-ref v 9))
                      (app-val (vector-ref v 10))
                      (res (if (eq? base-rec cur-rec)
                               (if ((merge-policy-equivalent? policy) base-val app-val)
                                   'noop-equiv
                                   'changed)
                               (policy-try-merge policy base-val cur-val app-val)))
                      (cleaned (filter (lambda (p) (not (eq? (car p) obj))) acc))
                      (entry (cons obj (vector base-rec base-stamp
                                               cur-rec cur-stamp
                                               app-rec app-stamp
                                               res))))
                 (loop (cdr xs) (cons entry cleaned))))))))))

(define (apply-nested-mutable-locked! snap merge-cache)
  (let ((parent (snapshot-parent snap))
        (modified (reverse (snapshot-modified-list snap))))
    (cond
     ((or (not parent) (snapshot-disposed? parent) (snapshot-applied? parent))
      (err (%make-snapshot-apply-failure modified)))
     (else
      (let* ((nested-ids (snapshot-all-write-ids snap))
             (base-inv (snapshot-base-invalid-set snap))
             (nsid (snapshot-id snap))
             (psid (snapshot-id parent))
             (pinv (snapshot-invalid-set parent))
             (conflicts '())
             (need-custom '())
             (noop-objs '())
             (plans '()))
        ;; Phase 1: check conflicts for every modified state object against parent.
        (for-each
         (lambda (obj)
           (let* ((head (state-object-first-record obj))
                  (applied-rec (find-newest-record-in-ids head nested-ids)))
             (when applied-rec
               (let ((base-rec (readable-record-scan head nsid base-inv))
                     (cur-rec (readable-record-scan head psid pinv)))
                 (cond
                  ((and (not base-rec) (not cur-rec))
                   (set! plans (cons (list obj applied-rec (state-record-value applied-rec) #f) plans)))
                  ((and base-rec (eq? base-rec cur-rec))
                   (let ((policy (state-object-policy obj)))
                     (cond
                      ((builtin-safe-policy? policy)
                       (if ((merge-policy-equivalent? policy)
                            (state-record-value base-rec)
                            (state-record-value applied-rec))
                           (set! noop-objs (cons obj noop-objs))
                           (set! plans (cons (list obj applied-rec (state-record-value applied-rec) #f) plans))))
                      (else
                       (let ((hit (lookup-cached-merge merge-cache obj base-rec cur-rec applied-rec)))
                         (cond
                          ((and hit (eq? (cdr hit) 'noop-equiv))
                           (set! noop-objs (cons obj noop-objs)))
                          ((and hit (eq? (cdr hit) 'changed))
                           (set! plans (cons (list obj applied-rec (state-record-value applied-rec) #f) plans)))
                          (else
                           (set! need-custom
                                 (cons (vector obj policy
                                               base-rec (state-record-stamp base-rec) (state-record-value base-rec)
                                               cur-rec (state-record-stamp cur-rec) (state-record-value cur-rec)
                                               applied-rec (state-record-stamp applied-rec) (state-record-value applied-rec))
                                       need-custom)))))))))
                  ((and base-rec cur-rec)
                   (let ((policy (state-object-policy obj)))
                     (cond
                      ((builtin-safe-policy? policy)
                       (let ((merged (policy-try-merge policy
                                                       (state-record-value base-rec)
                                                       (state-record-value cur-rec)
                                                       (state-record-value applied-rec))))
                         (if merged
                             (set! plans (cons (list obj applied-rec (ok-value merged) #t) plans))
                             (set! conflicts (cons obj conflicts)))))
                      (else
                       (let ((hit (lookup-cached-merge merge-cache obj base-rec cur-rec applied-rec)))
                         (if hit
                             (if (cdr hit)
                                 (set! plans (cons (list obj applied-rec (ok-value (cdr hit)) #t) plans))
                                 (set! conflicts (cons obj conflicts)))
                             (set! need-custom
                                   (cons (vector obj policy
                                                 base-rec (state-record-stamp base-rec) (state-record-value base-rec)
                                                 cur-rec (state-record-stamp cur-rec) (state-record-value cur-rec)
                                                 applied-rec (state-record-stamp applied-rec) (state-record-value applied-rec))
                                         need-custom))))))))
                  (else
                   (set! conflicts (cons obj conflicts))))))))
         modified)
        (cond
         ((pair? need-custom)
          (cons %need-custom-merges-sentinel (reverse need-custom)))
         ((pair? conflicts)
          (err (%make-snapshot-apply-failure (reverse conflicts))))
         (else
          ;; Phase 2: commit atomically into parent at psid.
          (let* ((lc (snapshot-lifecycle snap))
                 (can-scrub? (or (not lc) (<= (lc-pending-count lc) 1)))
                 (deriveds (if lc (atomic-box-swap! (lc-derived-box lc) '()) '()))
                 (ordered-plans (reverse plans))
                 (committed-mod (map car ordered-plans)))
            (for-each
             (lambda (plan)
               (let* ((obj (car plan))
                      (val (caddr plan))
                      (head (state-object-first-record obj))
                      (parent-rec (readable-record-scan head psid pinv)))
                 (when can-scrub?
                   (scrub-records-for-ids-locked! head nested-ids))
                 (if (and parent-rec (= (state-record-snapshot-id parent-rec) psid))
                     (begin
                       (set-state-record-value! parent-rec val)
                       (set-state-record-stamp!
                        parent-rec (next-record-stamp (state-record-stamp parent-rec))))
                     (writable-record-alloc-locked!
                      (lambda () (state-object-first-record obj))
                      (lambda (r) (set-state-object-first-record! obj r))
                      psid val))
                 (snapshot-record-modified-locked! parent obj)))
             ordered-plans)
            (when (and can-scrub? (pair? noop-objs))
              (for-each
               (lambda (obj)
                 (scrub-records-for-ids-locked! (state-object-first-record obj) nested-ids))
               noop-objs))
            (when (pair? deriveds)
              (if can-scrub?
                  (for-each (lambda (d)
                              (scrub-records-for-ids-locked! (derived-state-first-record d) nested-ids))
                            deriveds)
                  (when lc
                    (atomic-box-set! (lc-deferred-derived-scrubs-box lc)
                                     (map (lambda (d) (cons d nested-ids)) deriveds)))))
            (when (pair? ordered-plans)
              (set-snapshot-write-count! parent (+ (snapshot-write-count parent) 1)))
            (set-snapshot-applied?! snap #t)
            (if lc
                (begin
                  (when can-scrub?
                    (atomic-box-set! (lc-scrub-ids-box lc) '())
                    (atomic-box-set! (lc-modified-box lc) '()))
                  (release-self-lifecycle-locked! lc))
                (begin
                  (release-snapshot-open-ids-locked! snap)
                  (set-snapshot-invalid-set!
                   parent (clear-ids-from-sidset (snapshot-invalid-set parent) nested-ids))))
            (ok committed-mod)))))))))

(define (apply-top-mutable-locked! snap merge-cache)
  ;; Returns (values result-ok-or-err-or-retry applied-modified-list global-old-mod-list).
  (let* ((modified (reverse (snapshot-modified-list snap)))
         (my-ids (snapshot-all-write-ids snap))
         (my-sid (snapshot-id snap))
         (base-inv (snapshot-base-invalid-set snap))
         (g (rt-global-snap))
         (gsid (snapshot-id g))
         (ginv (snapshot-invalid-set g))
         (conflicts '())
         (need-custom '())
         (noop-objs '())
         (plans '()))
    ;; Phase 1: optimistic conflict check against current global state.
    (for-each
     (lambda (obj)
       (let* ((head (state-object-first-record obj))
              (applied-rec (find-newest-record-in-ids head my-ids)))
         (when applied-rec
           (let ((base-rec (readable-record-scan head my-sid base-inv))
                 (cur-rec (readable-record-scan head gsid ginv)))
             (cond
              ((and (not base-rec) (not cur-rec))
               (set! plans (cons (list obj applied-rec #f #f) plans)))
              ((and base-rec (eq? base-rec cur-rec))
               (let ((policy (state-object-policy obj)))
                 (cond
                  ((builtin-safe-policy? policy)
                   (if ((merge-policy-equivalent? policy)
                        (state-record-value base-rec)
                        (state-record-value applied-rec))
                       (set! noop-objs (cons (list obj applied-rec base-rec) noop-objs))
                       (set! plans (cons (list obj applied-rec #f #f) plans))))
                  (else
                   (let ((hit (lookup-cached-merge merge-cache obj base-rec cur-rec applied-rec)))
                     (cond
                      ((and hit (eq? (cdr hit) 'noop-equiv))
                       (set! noop-objs (cons (list obj applied-rec base-rec) noop-objs)))
                      ((and hit (eq? (cdr hit) 'changed))
                       (set! plans (cons (list obj applied-rec #f #f) plans)))
                      (else
                       (set! need-custom
                             (cons (vector obj policy
                                           base-rec (state-record-stamp base-rec) (state-record-value base-rec)
                                           cur-rec (state-record-stamp cur-rec) (state-record-value cur-rec)
                                           applied-rec (state-record-stamp applied-rec) (state-record-value applied-rec))
                                   need-custom)))))))))
              ((and base-rec cur-rec)
               (let ((policy (state-object-policy obj)))
                 (cond
                  ((builtin-safe-policy? policy)
                   (let ((merged (policy-try-merge policy
                                                   (state-record-value base-rec)
                                                   (state-record-value cur-rec)
                                                   (state-record-value applied-rec))))
                     (if merged
                         (set! plans (cons (list obj applied-rec (ok-value merged) #t) plans))
                         (set! conflicts (cons obj conflicts)))))
                  (else
                   (let ((hit (lookup-cached-merge merge-cache obj base-rec cur-rec applied-rec)))
                     (if hit
                         (if (cdr hit)
                             (set! plans (cons (list obj applied-rec (ok-value (cdr hit)) #t) plans))
                             (set! conflicts (cons obj conflicts)))
                         (set! need-custom
                               (cons (vector obj policy
                                             base-rec (state-record-stamp base-rec) (state-record-value base-rec)
                                             cur-rec (state-record-stamp cur-rec) (state-record-value cur-rec)
                                             applied-rec (state-record-stamp applied-rec) (state-record-value applied-rec))
                                     need-custom))))))))
              (else
               (set! conflicts (cons obj conflicts))))))))
     modified)
    (cond
     ((pair? need-custom)
      (values (cons %need-custom-merges-sentinel (reverse need-custom)) '() '()))
     ((pair? conflicts)
      (values (err (%make-snapshot-apply-failure (reverse conflicts))) '() '()))
     (else
      ;; Phase 2: commit atomically to global visibility.
      ;; For merged records (where cur-rec.id might exceed my-sid), write at a fresh
      ;; commit-id > all existing open snapshots so it beats cur-rec for global/future
      ;; snapshots while staying invisible to all currently open snapshots.
      (let* ((merge-cid #f)
             (lc (snapshot-lifecycle snap))
             (can-scrub? (or (not lc) (<= (lc-pending-count lc) 1)))
             (deriveds (if lc (atomic-box-swap! (lc-derived-box lc) '()) '()))
             (deferred-scrubs '())
             (deferred-derived-scrubs '())
             (ordered-plans (reverse plans))
             (committed-mod (map car ordered-plans)))
        (for-each
         (lambda (plan)
           (let* ((obj (car plan))
                  (applied-rec (cadr plan))
                  (merged-val (caddr plan))
                  (merged? (cadddr plan))
                  (head (state-object-first-record obj)))
             (if merged?
                 (begin
                   (unless merge-cid
                     (set! merge-cid (alloc-snapshot-id-locked!)))
                   (if can-scrub?
                       (scrub-records-for-ids-locked! head my-ids)
                       (set! deferred-scrubs (cons (cons obj my-ids) deferred-scrubs)))
                   (writable-record-alloc-locked!
                    (lambda () (state-object-first-record obj))
                    (lambda (r) (set-state-object-first-record! obj r))
                    merge-cid merged-val))
                 ;; Keep only the newest record among my-ids; defer scrubbing older prevs if children live.
                 (let ((prevs (snapshot-previous-ids snap)))
                   (when (pair? prevs)
                     (let ((scrub-ids (filter (lambda (id)
                                                (not (= id (state-record-snapshot-id applied-rec))))
                                              my-ids)))
                       (when (pair? scrub-ids)
                         (if can-scrub?
                             (scrub-records-for-ids-locked! head scrub-ids)
                             (set! deferred-scrubs (cons (cons obj scrub-ids) deferred-scrubs))))))))))
         ordered-plans)
        (for-each
         (lambda (noop-entry)
           (let* ((obj (car noop-entry))
                  (applied-rec (cadr noop-entry))
                  (base-rec (caddr noop-entry))
                  (base-val (state-record-value base-rec))
                  (head (state-object-first-record obj)))
             (if can-scrub?
                 (scrub-records-for-ids-locked! head my-ids)
                 (begin
                   (unless (and (= (state-record-snapshot-id applied-rec) my-sid)
                                (eq? (state-record-value applied-rec) base-val))
                     (if (= (state-record-snapshot-id applied-rec) my-sid)
                         (set-state-record-value! applied-rec base-val)
                         (writable-record-alloc-locked!
                          (lambda () (state-object-first-record obj))
                          (lambda (r) (set-state-object-first-record! obj r))
                          my-sid base-val)))
                   (set! deferred-scrubs (cons (cons obj my-ids) deferred-scrubs))))))
         noop-objs)
        (when (and (pair? deriveds) (pair? (snapshot-previous-ids snap)))
          (let ((prev-scrub-ids (filter (lambda (id) (not (= id my-sid))) my-ids)))
            (when (pair? prev-scrub-ids)
              (for-each
               (lambda (d)
                 (if can-scrub?
                     (scrub-records-for-ids-locked! (derived-state-first-record d) prev-scrub-ids)
                     (set! deferred-derived-scrubs
                           (cons (cons d prev-scrub-ids) deferred-derived-scrubs))))
               deriveds))))
        (release-snapshot-open-ids-locked! snap)
        (set-snapshot-applied?! snap #t)
        (when lc
          (atomic-box-set! (lc-pending-ids-box lc) '())
          (atomic-box-set! (lc-scrub-ids-box lc) '())
          (atomic-box-set! (lc-modified-box lc) '())
          (atomic-box-set! (lc-deferred-scrubs-box lc) deferred-scrubs)
          (atomic-box-set! (lc-deferred-derived-scrubs-box lc) deferred-derived-scrubs)
          (release-self-lifecycle-locked! lc))
        (call-with-values advance-global-snapshot-locked!
          (lambda (_old-gid old-global-mod)
            (let ((lo (rt-lowest-pin)))
              (for-each (lambda (obj)
                          (compact-obscured-records-locked! (state-object-first-record obj) lo))
                        modified)
              (for-each (lambda (d)
                          (compact-obscured-records-locked! (derived-state-first-record d) lo))
                        deriveds))
            (values (ok committed-mod) committed-mod old-global-mod))))))))

(define (snapshot-apply! snap)
  (assert-snapshot 'snapshot-apply! snap)
  (when (eq? (snapshot-kind snap) 'global)
    (raise-assertion-error 'snapshot-apply! "cannot apply the global snapshot directly"))
  (when (snapshot-read-only? snap)
    (raise-assertion-error 'snapshot-apply! "cannot apply a read-only snapshot"))
  (if (eq? (snapshot-kind snap) 'nested-mutable)
      (let retry ((merge-cache '()))
        (let ((res (with-nonblocking-lock %snapshot-lock
                     (lambda ()
                       (drain-orphan-pins-locked!)
                       (assert-live-snapshot-locked 'snapshot-apply! snap)
                       (when (snapshot-applied? snap)
                         (raise-assertion-error 'snapshot-apply! "snapshot has already been applied"))
                       (apply-nested-mutable-locked! snap merge-cache)))))
          (if (and (pair? res) (eq? (car res) %need-custom-merges-sentinel))
              (retry (evaluate-custom-merges (snapshot-parent snap) (cdr res) merge-cache))
              (begin
                (maybe-test-yield!)
                res))))
      (let retry ((merge-cache '()))
        (call-with-values
          (lambda ()
            (with-nonblocking-lock %snapshot-lock
              (lambda ()
                (drain-orphan-pins-locked!)
                (assert-live-snapshot-locked 'snapshot-apply! snap)
                (when (snapshot-applied? snap)
                  (raise-assertion-error 'snapshot-apply! "snapshot has already been applied"))
                (apply-top-mutable-locked! snap merge-cache))))
          (lambda (res applied-mod old-global-mod)
            (if (and (pair? res) (eq? (car res) %need-custom-merges-sentinel))
                (retry (evaluate-custom-merges #f (cdr res) merge-cache))
                (begin
                  (when (pair? old-global-mod)
                    (dispatch-apply-observers! old-global-mod (rt-global-snap)))
                  (when (and (ok? res) (pair? applied-mod))
                    (dispatch-apply-observers! applied-mod snap))
                  (maybe-test-yield!)
                  res)))))))

(define call-with-snapshot
  (case-lambda
    ((thunk)
     (unless (procedure? thunk)
       (raise-assertion-error 'call-with-snapshot
                              (format #f "expected procedure, got ~s" thunk)))
     (let ((snap-box (make-atomic-box #f)))
       (call-with-eval-cleanup
         (lambda ()
           (let ((s (atomic-box-swap! snap-box #f)))
             (when s (snapshot-dispose! s))))
         (lambda ()
           (let ((s (take-snapshot-internal #f snap-box)))
             (call-in-snapshot-fluid s thunk))))))
    ((snap thunk)
     (assert-live-snapshot 'call-with-snapshot snap)
     (unless (procedure? thunk)
       (raise-assertion-error 'call-with-snapshot
                              (format #f "expected procedure, got ~s" thunk)))
     (call-in-snapshot-fluid snap thunk))))

(define* (try-with-mutable-snapshot thunk #:key (read-observer #f) (write-observer #f))
  (unless (procedure? thunk)
    (raise-assertion-error 'try-with-mutable-snapshot
                           (format #f "expected procedure, got ~s" thunk)))
  (when (and read-observer (not (procedure? read-observer)))
    (raise-assertion-error 'try-with-mutable-snapshot
                           (format #f "read-observer must be #f or procedure, got ~s" read-observer)))
  (when (and write-observer (not (procedure? write-observer)))
    (raise-assertion-error 'try-with-mutable-snapshot
                           (format #f "write-observer must be #f or procedure, got ~s" write-observer)))
  (let ((parent (current-snapshot))
        (snap-box (make-atomic-box #f)))
    (call-with-eval-cleanup
      (lambda ()
        (let ((m (atomic-box-swap! snap-box #f)))
          (when m (snapshot-dispose! m))))
      (lambda ()
        (let* ((m (if (or (eq? (snapshot-kind parent) 'mutable)
                          (eq? (snapshot-kind parent) 'nested-mutable))
                      (take-nested-mutable-snapshot-internal parent read-observer write-observer snap-box)
                      (take-mutable-snapshot-internal read-observer write-observer snap-box)))
               (val (call-in-snapshot-fluid m thunk))
               (applied (snapshot-apply! m)))
          (if (ok? applied)
              (ok val)
              applied))))))

(define* (call-with-mutable-snapshot thunk #:key (read-observer #f) (write-observer #f))
  (let ((res (try-with-mutable-snapshot thunk
                                        #:read-observer read-observer
                                        #:write-observer write-observer)))
    (if (ok? res)
        (ok-value res)
        (raise-snapshot-conflict (snapshot-apply-failure-conflicts (err-error res))))))

;;; ============================================================================
;;; 8. ABA-Proof <derived-state> (`derived-state-of`)
;;; ============================================================================

(define* (derived-state-of compute-thunk #:key (policy %referential-equality-policy))
  (unless (procedure? compute-thunk)
    (raise-assertion-error 'derived-state-of
                           (format #f "expected procedure, got ~s" compute-thunk)))
  (unless (merge-policy? policy)
    (raise-assertion-error 'derived-state-of
                           (format #f "expected <merge-policy>, got ~s" policy)))
  (let* ((id (atomic-next-id! %next-object-id-box))
         (init-cache (%make-derived-cache 0 -1 %unset-sentinel #()))
         (init-rec (%make-state-record %preexisting-snapshot-id 1 init-cache #f)))
    (%make-derived-state id compute-thunk policy (make-atomic-box 0) init-rec)))

(define (derived-state-recompute-count d)
  (unless (derived-state? d)
    (raise-assertion-error 'derived-state-recompute-count
                           (format #f "expected <derived-state>, got ~s" d)))
  (atomic-box-ref (derived-state-recompute-count-box d)))

(define (derived-deps-valid? deps-vec snap)
  ;; Refresh any nested <derived-state> dependencies outside %snapshot-lock first,
  ;; then validate all (dep, rec, stamp) triples atomically in a single fast lock.
  (let ((len (vector-length deps-vec)))
    (let pre ((i 0))
      (when (< i len)
        (let ((dep (vector-ref deps-vec i)))
          (when (derived-state? dep)
            (derived-state-read-raw dep #f)))
        (pre (+ i 3))))
    (with-fast-lock %snapshot-lock
      (and (not (snapshot-disposed? snap))
           (let ((sid (snapshot-id snap))
                 (inv (snapshot-invalid-set snap)))
             (let loop ((i 0))
               (if (>= i len)
                   #t
                   (let* ((dep (vector-ref deps-vec i))
                          (saved-rec (vector-ref deps-vec (+ i 1)))
                          (saved-stamp (vector-ref deps-vec (+ i 2)))
                          (cur-rec (readable-record-scan
                                    (if (state-object? dep)
                                        (state-object-first-record dep)
                                        (derived-state-first-record dep))
                                    sid inv)))
                     (if (and (eq? cur-rec saved-rec)
                              (= (state-record-stamp cur-rec) saved-stamp))
                         (loop (+ i 3))
                         #f)))))))))

(define (derived-recompute-and-store! d snap start-sid start-wc prev-cache stack)
  (let* ((seen (make-hash-table 8))
         (deps-rev '())
         (dep-count 0)
         (collector
          (lambda (dep)
            (unless (hashq-ref seen dep)
              (hashq-set! seen dep #t)
              (set! deps-rev (cons dep deps-rev))
              (set! dep-count (+ dep-count 1)))))
         (new-val
          (with-fluid* %derived-eval-stack-fluid (cons d stack)
            (lambda ()
              (with-fluid* %raw-read-observers-fluid (list collector)
                (lambda ()
                  (with-fluid* %observer-sessions-fluid '()
                    (lambda ()
                      (with-fluid* %in-flight-sessions-fluid '()
                        (lambda ()
                          (with-fluid* %current-read-observer-fluid collector
                            (derived-state-compute d)))))))))))
         (ordered-deps (reverse deps-rev)))
    (atomic-next-id! (derived-state-recompute-count-box d))
    (let* ((policy (derived-state-policy d))
           (equiv? (merge-policy-equivalent? policy))
           (init-prev-res (and prev-cache (derived-cache-result prev-cache)))
           (init-had-prev? (and prev-cache (not (eq? init-prev-res %unset-sentinel))))
           (init-same? (and init-had-prev?
                            (if (builtin-safe-policy? policy)
                                (equiv? init-prev-res new-val)
                                (without-read-observation
                                 (lambda () (equiv? init-prev-res new-val)))))))
      (let store-loop ((known-prev-cache prev-cache)
                       (known-same? init-same?))
        (let ((res
               (with-nonblocking-lock %snapshot-lock
                 (lambda ()
                   (drain-orphan-pins-locked!)
                   (when (snapshot-disposed? snap)
                     (raise-assertion-error 'derived-state-ref
                                            "cannot read derived-state in a disposed snapshot"))
                   ;; Only publish to the MVCC record chain if SNAP is still open at (start-sid, start-wc).
                   (if (and (not (snapshot-applied? snap))
                            (= (snapshot-id snap) start-sid)
                            (= (snapshot-write-count snap) start-wc))
                       (let ((inv (snapshot-invalid-set snap)))
                         (compact-obscured-records-locked! (derived-state-first-record d) (rt-lowest-pin))
                         (let* ((cur-prev-rec (readable-record-scan (derived-state-first-record d)
                                                                    start-sid inv))
                                (cur-prev-cache (and cur-prev-rec (state-record-value cur-prev-rec)))
                                (cur-prev-res (and cur-prev-cache (derived-cache-result cur-prev-cache)))
                                (cur-had-prev? (and cur-prev-cache
                                                    (not (eq? cur-prev-res %unset-sentinel)))))
                           (if (and cur-had-prev?
                                    (not (builtin-safe-policy? policy))
                                    (not (eq? cur-prev-cache known-prev-cache)))
                               (cons 'retry-equiv cur-prev-cache)
                               (let ((deps-vec (make-vector (* dep-count 3))))
                                 (let fill ((xs ordered-deps) (i 0))
                                   (unless (null? xs)
                                     (let* ((dep (car xs))
                                            (drec (readable-record-scan
                                                   (if (state-object? dep)
                                                       (state-object-first-record dep)
                                                       (derived-state-first-record dep))
                                                   start-sid inv)))
                                       (vector-set! deps-vec i dep)
                                       (vector-set! deps-vec (+ i 1) drec)
                                       (vector-set! deps-vec (+ i 2)
                                                    (if drec (state-record-stamp drec) 0))
                                       (fill (cdr xs) (+ i 3)))))
                                 (let* ((same? (and cur-had-prev?
                                                    (if (eq? cur-prev-cache known-prev-cache)
                                                        known-same?
                                                        (equiv? cur-prev-res new-val))))
                                        (stored-val (if same? cur-prev-res new-val))
                                        (new-cache (%make-derived-cache start-sid start-wc stored-val deps-vec)))
                                   (cond
                                    ((and cur-prev-rec (= (state-record-snapshot-id cur-prev-rec) start-sid))
                                     (set-state-record-value! cur-prev-rec new-cache)
                                     (unless same?
                                       (set-state-record-stamp!
                                        cur-prev-rec
                                        (next-record-stamp (state-record-stamp cur-prev-rec)))))
                                    ((and cur-prev-rec
                                          (not cur-had-prev?)
                                          (= (state-record-snapshot-id cur-prev-rec) %preexisting-snapshot-id)
                                          (not (snapshot-uncommitted? snap)))
                                     (set-state-record-value! cur-prev-rec new-cache)
                                     (set-state-record-stamp!
                                      cur-prev-rec
                                      (next-record-stamp (state-record-stamp cur-prev-rec))))
                                    (else
                                     (let ((rec (writable-record-alloc-locked!
                                                 (lambda () (derived-state-first-record d))
                                                 (lambda (r) (set-derived-state-first-record! d r))
                                                 start-sid new-cache)))
                                       (when (and same? cur-prev-rec)
                                         (set-state-record-stamp!
                                          rec (state-record-stamp cur-prev-rec))))))
                                   (when (snapshot-uncommitted? snap)
                                     (snapshot-record-derived-locked! snap d))
                                   (cons 'done stored-val))))))
                       (cons 'done (if init-same? init-prev-res new-val)))))))
          (if (eq? (car res) 'retry-equiv)
              (let* ((next-prev-cache (cdr res))
                     (next-same? (without-read-observation
                                  (lambda () (equiv? (derived-cache-result next-prev-cache) new-val)))))
                (store-loop next-prev-cache next-same?))
              (cdr res)))))))

(define (derived-state-read-miss d snap stack)
  (let ((c-or-flag
         (with-fast-lock %snapshot-lock
           (if (snapshot-disposed? snap)
               %disposed-read-sentinel
               (let ((r (readable-record-scan (derived-state-first-record d)
                                              (snapshot-id snap)
                                              (snapshot-invalid-set snap))))
                 (and r (state-record-value r)))))))
    (cond
     ((eq? c-or-flag %disposed-read-sentinel)
      (raise-assertion-error 'derived-state-ref
                             "cannot read derived-state in a disposed snapshot"))
     ((and c-or-flag
           (not (eq? (derived-cache-result c-or-flag) %unset-sentinel))
           (derived-deps-valid? (derived-cache-deps-vec c-or-flag) snap))
      (when (not (snapshot-read-only? snap))
        (with-fast-lock %snapshot-lock
          (when (and (not (snapshot-disposed? snap))
                     (not (snapshot-applied? snap)))
            (let* ((sid (snapshot-id snap))
                   (r (readable-record-scan (derived-state-first-record d)
                                            sid
                                            (snapshot-invalid-set snap))))
              (when (and r
                         (= (state-record-snapshot-id r) sid)
                         (eq? (state-record-value r) c-or-flag))
                (set-derived-cache-valid-sid! c-or-flag sid)
                (set-derived-cache-valid-wc! c-or-flag (snapshot-write-count snap)))))))
      (derived-cache-result c-or-flag))
     (else
      (let ((meta
             (with-fast-lock %snapshot-lock
               (if (snapshot-disposed? snap)
                   %disposed-read-sentinel
                   (let* ((sid (snapshot-id snap))
                          (wc (snapshot-write-count snap))
                          (r (readable-record-scan (derived-state-first-record d)
                                                   sid
                                                   (snapshot-invalid-set snap)))
                          (c (and r (state-record-value r))))
                     (vector sid wc c))))))
        (when (eq? meta %disposed-read-sentinel)
          (raise-assertion-error 'derived-state-ref
                                 "cannot read derived-state in a disposed snapshot"))
        (derived-recompute-and-store! d
                                      snap
                                      (vector-ref meta 0)
                                      (vector-ref meta 1)
                                      (vector-ref meta 2)
                                      stack))))))

(define (derived-state-read-raw d notify?)
  (let ((stack (fluid-ref %derived-eval-stack-fluid)))
    (when (memq d stack)
      (raise-assertion-error 'derived-state-of "cyclic derived-state dependency detected"))
    (let* ((snap (or (fluid-ref %current-snapshot-fluid) (rt-global-snap)))
           (fast-val
            (with-fast-lock %snapshot-lock
              (if (snapshot-disposed? snap)
                  %disposed-read-sentinel
                  (let* ((sid (snapshot-id snap))
                         (wc (snapshot-write-count snap))
                         (r (readable-record-scan (derived-state-first-record d)
                                                  sid
                                                  (snapshot-invalid-set snap)))
                         (c (and r (state-record-value r))))
                    (if (and c
                             (not (eq? (derived-cache-result c) %unset-sentinel))
                             (= (derived-cache-valid-sid c) sid)
                             (= (derived-cache-valid-wc c) wc))
                        (derived-cache-result c)
                        %cache-miss-sentinel)))))
           (val (cond
                 ((eq? fast-val %disposed-read-sentinel)
                  (raise-assertion-error 'derived-state-ref
                                         "cannot read derived-state in a disposed snapshot"))
                 ((not (eq? fast-val %cache-miss-sentinel))
                  fast-val)
                 (else
                  (derived-state-read-miss d snap stack)))))
      (when notify?
        (notify-read-observer! d))
      val)))

(define (derived-state-ref d)
  (unless (derived-state? d)
    (raise-assertion-error 'derived-state-ref
                           (format #f "expected <derived-state>, got ~s" d)))
  (derived-state-read-raw d #t))

(define (derived-state-dependencies d)
  (unless (derived-state? d)
    (raise-assertion-error 'derived-state-dependencies
                           (format #f "expected <derived-state>, got ~s" d)))
  (derived-state-read-raw d #f)
  (let* ((snap (current-snapshot))
         (dv (with-fast-lock %snapshot-lock
               (if (snapshot-disposed? snap)
                   %disposed-read-sentinel
                   (let* ((rec (readable-record-scan (derived-state-first-record d)
                                                     (snapshot-id snap)
                                                     (snapshot-invalid-set snap)))
                          (cache (and rec (state-record-value rec))))
                     (if cache (derived-cache-deps-vec cache) #()))))))
    (when (eq? dv %disposed-read-sentinel)
      (raise-assertion-error 'derived-state-dependencies
                             "cannot read derived-state in a disposed snapshot"))
    (let loop ((i 0) (acc '()))
      (if (>= i (vector-length dv))
          (reverse acc)
          (loop (+ i 3) (cons (vector-ref dv i) acc))))))

(define (derived-state-leaf-dependencies d)
  ;; Transitive closure of leaf <state-object>s depended on by derived-state D.
  (let ((visited (make-hash-table 8))
        (leaves '()))
    (define (walk obj)
      (unless (hashq-ref visited obj)
        (hashq-set! visited obj #t)
        (cond
         ((state-object? obj)
          (set! leaves (cons obj leaves)))
         ((derived-state? obj)
          (for-each walk (derived-state-dependencies obj))))))
    (walk d)
    leaves))

(define (derived-cache-valid-locked? c sid wc inv depth)
  (and c
       (not (eq? (derived-cache-result c) %unset-sentinel))
       (or (and (= (derived-cache-valid-sid c) sid)
                (= (derived-cache-valid-wc c) wc))
           (and (> depth 0)
                (let* ((dv (derived-cache-deps-vec c))
                       (len (vector-length dv)))
                  (let loop ((i 0))
                    (if (>= i len)
                        #t
                        (let* ((dep (vector-ref dv i))
                               (saved-rec (vector-ref dv (+ i 1)))
                               (saved-stamp (vector-ref dv (+ i 2))))
                          (if (state-object? dep)
                              (let ((cur-rec (readable-record-scan
                                              (state-object-first-record dep) sid inv)))
                                (and (eq? cur-rec saved-rec)
                                     (= (state-record-stamp cur-rec) saved-stamp)
                                     (loop (+ i 3))))
                              (let ((cur-rec (readable-record-scan
                                              (derived-state-first-record dep) sid inv)))
                                (and cur-rec
                                     (eq? cur-rec saved-rec)
                                     (= (state-record-stamp cur-rec) saved-stamp)
                                     (derived-cache-valid-locked?
                                      (state-record-value cur-rec) sid wc inv (- depth 1))
                                     (loop (+ i 3)))))))))))))

(define (derived-state-cached? d)
  (unless (derived-state? d)
    (raise-assertion-error 'derived-state-cached?
                           (format #f "expected <derived-state>, got ~s" d)))
  (let* ((snap (current-snapshot))
         (res (with-fast-lock %snapshot-lock
                (if (snapshot-disposed? snap)
                    %disposed-read-sentinel
                    (let* ((sid (snapshot-id snap))
                           (wc (snapshot-write-count snap))
                           (inv (snapshot-invalid-set snap))
                           (r (readable-record-scan (derived-state-first-record d) sid inv)))
                      (and r
                           (derived-cache-valid-locked?
                            (state-record-value r) sid wc inv 64)
                           #t))))))
    (when (eq? res %disposed-read-sentinel)
      (raise-assertion-error 'derived-state-cached?
                             "cannot read derived-state in a disposed snapshot"))
    res))

(define* (derived-state-peek-cached d #:optional (default #f))
  (unless (derived-state? d)
    (raise-assertion-error 'derived-state-peek-cached
                           (format #f "expected <derived-state>, got ~s" d)))
  (let* ((snap (current-snapshot))
         (res (with-fast-lock %snapshot-lock
                (if (snapshot-disposed? snap)
                    %disposed-read-sentinel
                    (let* ((sid (snapshot-id snap))
                           (wc (snapshot-write-count snap))
                           (inv (snapshot-invalid-set snap))
                           (r (readable-record-scan (derived-state-first-record d) sid inv))
                           (c (and r (state-record-value r))))
                      (if (and c (derived-cache-valid-locked? c sid wc inv 64))
                          (derived-cache-result c)
                          %cache-miss-sentinel))))))
    (cond
     ((eq? res %disposed-read-sentinel)
      (raise-assertion-error 'derived-state-peek-cached
                             "cannot read derived-state in a disposed snapshot"))
     ((eq? res %cache-miss-sentinel) default)
     (else res))))

(define (derived-state-cached-dependencies d)
  (unless (derived-state? d)
    (raise-assertion-error 'derived-state-cached-dependencies
                           (format #f "expected <derived-state>, got ~s" d)))
  (let* ((snap (current-snapshot))
         (dv (with-fast-lock %snapshot-lock
               (if (snapshot-disposed? snap)
                   %disposed-read-sentinel
                   (let* ((r (readable-record-scan (derived-state-first-record d)
                                                   (snapshot-id snap)
                                                   (snapshot-invalid-set snap)))
                          (c (and r (state-record-value r))))
                     (if (and c (not (eq? (derived-cache-result c) %unset-sentinel)))
                         (derived-cache-deps-vec c)
                         #()))))))
    (when (eq? dv %disposed-read-sentinel)
      (raise-assertion-error 'derived-state-cached-dependencies
                             "cannot read derived-state in a disposed snapshot"))
    (let loop ((i 0) (acc '()))
      (if (>= i (vector-length dv))
          (reverse acc)
          (loop (+ i 3) (cons (vector-ref dv i) acc))))))

;;; ============================================================================
;;; 9. <snapshot-observer> & 3-Phase Mosaic <frame-snapshot-observer>
;;; ============================================================================

;; Per-phase subscription tables stored inside a <phase-map>:
;;   - state->scopes : hashq(state-obj -> list of scopes)
;;   - scope->states : hashq(scope -> list of state-objs)
;;   - derived->scopes : hashq(derived -> list of (scope . last-observed-val))
;;   - scope->deriveds : hashq(scope -> list of deriveds)
;;   - leaf->deriveds : hashq(state-obj -> list of deriveds)
;;   - derived->leaves : hashq(derived -> list of state-objs)
(define-hot-record-type <phase-map>
  (%make-phase-map state->scopes scope->states
                   derived->scopes scope->deriveds
                   leaf->deriveds derived->leaves)
  phase-map?
  (state->scopes   pm-state->scopes)
  (scope->states   pm-scope->states)
  (derived->scopes pm-derived->scopes)
  (scope->deriveds pm-scope->deriveds)
  (leaf->deriveds  pm-leaf->deriveds)
  (derived->leaves pm-derived->leaves))

(define (make-phase-map)
  (%make-phase-map (make-hash-table 16)
                   (make-hash-table 16)
                   (make-hash-table 8)
                   (make-hash-table 8)
                   (make-hash-table 8)
                   (make-hash-table 8)))

(define (pm-ht-add-unique! ht key val)
  (let ((cur (hashq-ref ht key '())))
    (unless (memq val cur)
      (hashq-set! ht key (cons val cur)))))

(define (pm-ht-remove-eq! ht key val)
  (let ((cur (hashq-ref ht key #f)))
    (when cur
      (let ((next (delq val cur)))
        (if (null? next)
            (hashq-remove! ht key)
            (hashq-set! ht key next))))))

(define (pm-unregister-derived-leaves! pm d)
  (let ((old-leaves (hashq-ref (pm-derived->leaves pm) d '())))
    (for-each (lambda (leaf)
                (pm-ht-remove-eq! (pm-leaf->deriveds pm) leaf d))
              old-leaves)
    (hashq-remove! (pm-derived->leaves pm) d)))

(define (pm-sync-derived-leaves! pm d leaves)
  (pm-unregister-derived-leaves! pm d)
  (hashq-set! (pm-derived->leaves pm) d leaves)
  (for-each (lambda (leaf)
              (pm-ht-add-unique! (pm-leaf->deriveds pm) leaf d))
            leaves))

(define (pm-clear-scope! pm scope)
  (let ((old-states (hashq-ref (pm-scope->states pm) scope '())))
    (for-each (lambda (st)
                (pm-ht-remove-eq! (pm-state->scopes pm) st scope))
              old-states)
    (hashq-remove! (pm-scope->states pm) scope))
  (let ((old-ds (hashq-ref (pm-scope->deriveds pm) scope '())))
    (for-each (lambda (d)
                (let* ((entries (hashq-ref (pm-derived->scopes pm) d '()))
                       (next (filter (lambda (p) (not (eq? (car p) scope))) entries)))
                  (if (null? next)
                      (begin
                        (hashq-remove! (pm-derived->scopes pm) d)
                        (pm-unregister-derived-leaves! pm d))
                      (hashq-set! (pm-derived->scopes pm) d next))))
              old-ds)
    (hashq-remove! (pm-scope->deriveds pm) scope)))

(define (pm-clear-all! pm)
  (hash-clear! (pm-state->scopes pm))
  (hash-clear! (pm-scope->states pm))
  (hash-clear! (pm-derived->scopes pm))
  (hash-clear! (pm-scope->deriveds pm))
  (hash-clear! (pm-leaf->deriveds pm))
  (hash-clear! (pm-derived->leaves pm)))

(define-hot-record-type <snapshot-observer>
  (%make-snapshot-observer lock on-changed on-batch phases-ht running-box unsub-box)
  snapshot-observer?
  (lock        sobs-lock)
  (on-changed  sobs-on-changed)
  (on-batch    sobs-on-batch)
  (phases-ht   sobs-phases-ht)
  (running-box sobs-running-box)
  (unsub-box   sobs-unsub-box))

(define (assert-snapshot-observer who obs)
  (unless (snapshot-observer? obs)
    (raise-assertion-error who (format #f "expected <snapshot-observer>, got ~s" obs))))

(define* (make-snapshot-observer on-changed! #:key (phases #f) (on-batch! #f))
  (unless (procedure? on-changed!)
    (raise-assertion-error 'make-snapshot-observer
                           (format #f "on-changed! must be a procedure, got ~s" on-changed!)))
  (when (and on-batch! (not (procedure? on-batch!)))
    (raise-assertion-error 'make-snapshot-observer
                           (format #f "on-batch! must be #f or a procedure, got ~s" on-batch!)))
  (when (and phases (not (and (list? phases) (every symbol? phases))))
    (raise-assertion-error 'make-snapshot-observer
                           (format #f "phases must be #f or a list of symbols, got ~s" phases)))
  (let ((pht (make-hash-table 8)))
    (when phases
      (for-each (lambda (ph) (hashq-set! pht ph (make-phase-map))) phases))
    (%make-snapshot-observer (make-nonblocking-lock)
                             on-changed!
                             on-batch!
                             pht
                             (make-atomic-box #f)
                             (make-atomic-box #f))))

(define (snapshot-observer-running? obs)
  (assert-snapshot-observer 'snapshot-observer-running? obs)
  (atomic-box-ref (sobs-running-box obs)))

(define (sobs-handle-apply! obs modified-objs _snap)
  (when (atomic-box-ref (sobs-running-box obs))
    (let ((invalidations '())
          (candidate-deriveds '()))
      ;; Step 1: Collect direct state invalidations & affected derived states under obs lock.
      (with-nonblocking-lock (sobs-lock obs)
        (lambda ()
          (hash-for-each
           (lambda (phase pm)
             (let ((seen-scopes (make-hash-table 8))
                   (seen-ds (make-hash-table 8)))
               (for-each
                (lambda (st)
                  (for-each
                   (lambda (sc)
                     (unless (hashq-ref seen-scopes sc)
                       (hashq-set! seen-scopes sc #t)
                       (set! invalidations (cons (cons phase sc) invalidations))))
                   (hashq-ref (pm-state->scopes pm) st '()))
                  (for-each
                   (lambda (d)
                     (unless (hashq-ref seen-ds d)
                       (hashq-set! seen-ds d #t)
                       (set! candidate-deriveds (cons (list phase pm d) candidate-deriveds))))
                   (hashq-ref (pm-leaf->deriveds pm) st '())))
                modified-objs)))
           (sobs-phases-ht obs))))
      ;; Step 2: Re-evaluate affected <derived-state>s against committed global
      ;; OUTSIDE obs lock using without-read-observation.
      (when (pair? candidate-deriveds)
        (let ((d-results (make-hash-table 8)))
          (with-fluid* %current-snapshot-fluid #f
            (lambda ()
              (without-read-observation
               (lambda ()
                 (for-each
                  (lambda (item)
                    (let ((d (caddr item)))
                      (unless (hashq-ref d-results d)
                        (let ((new-v (derived-state-read-raw d #f))
                              (new-leaves (derived-state-leaf-dependencies d)))
                          (hashq-set! d-results d (cons new-v new-leaves))))))
                  candidate-deriveds)))))
          ;; Step 3: Compare against recorded values under obs lock and queue changed scopes.
          (with-nonblocking-lock (sobs-lock obs)
            (lambda ()
              (for-each
               (lambda (item)
                 (let* ((phase (car item))
                        (pm (cadr item))
                        (d (caddr item))
                        (res (hashq-ref d-results d))
                        (new-v (car res))
                        (new-leaves (cdr res))
                        (equiv? (merge-policy-equivalent? (derived-state-policy d)))
                        (entries (hashq-ref (pm-derived->scopes pm) d '())))
                   (when (pair? entries)
                     (pm-sync-derived-leaves! pm d new-leaves)
                     (for-each
                      (lambda (pair)
                        (let ((sc (car pair))
                              (old-v (cdr pair)))
                          (unless (equiv? old-v new-v)
                            (set-cdr! pair new-v)
                            (set! invalidations (cons (cons phase sc) invalidations)))))
                      entries))))
               candidate-deriveds)))))
      ;; Step 4: Deduplicate (phase . scope) pairs and emit atomically (batch if configured).
      (when (pair? invalidations)
        (let ((fired (make-hash-table 16))
              (deduped-rev '()))
          (for-each
           (lambda (ps)
             (let* ((ph (car ps))
                    (sc (cdr ps))
                    (ph-seen (or (hashq-ref fired ph)
                                 (let ((t (make-hash-table 8)))
                                   (hashq-set! fired ph t)
                                   t))))
               (unless (hashq-ref ph-seen sc)
                 (hashq-set! ph-seen sc #t)
                 (set! deduped-rev (cons ps deduped-rev)))))
           (reverse invalidations))
          (let ((batch (reverse deduped-rev))
                (batch-cb (sobs-on-batch obs))
                (cb (sobs-on-changed obs)))
            (when (pair? batch)
              (if batch-cb
                  (batch-cb batch)
                  (for-each (lambda (ps) (cb (car ps) (cdr ps))) batch)))))))))

(define (snapshot-observer-start! obs)
  (assert-snapshot-observer 'snapshot-observer-start! obs)
  (when (eq? (atomic-box-compare-and-swap! (sobs-running-box obs) #f #t) #f)
    (let ((unsub (register-apply-observer!
                  (lambda (modified snap)
                    (sobs-handle-apply! obs modified snap)))))
      (atomic-box-set! (sobs-unsub-box obs) unsub)))
  #t)

(define (snapshot-observer-stop! obs)
  (assert-snapshot-observer 'snapshot-observer-stop! obs)
  (when (eq? (atomic-box-compare-and-swap! (sobs-running-box obs) #t #f) #t)
    (let ((unsub (atomic-box-swap! (sobs-unsub-box obs) #f)))
      (when unsub (unsub))))
  #t)

(define (find-in-flight-session inflight obs phase scope)
  (let loop ((xs inflight))
    (cond
     ((null? xs) #f)
     ((let ((s (car xs)))
        (and (eq? (osess-obs s) obs)
             (eq? (osess-phase s) phase)
             (eq? (osess-scope s) scope)))
      (car xs))
     (else (loop (cdr xs))))))

(define (replace-observer-session sess-list obs new-sess)
  (cons new-sess
        (filter (lambda (s) (not (eq? (osess-obs s) obs))) sess-list)))

(define (make-fresh-observer-session obs phase scope)
  (let* ((seen-states (make-hash-table 8))
         (seen-deriveds (make-hash-table 4))
         (sess (%make-observer-session obs phase scope #f seen-states seen-deriveds '() '())))
    (set-osess-record-fn!
     sess
     (lambda (obj)
       (cond
        ((state-object? obj)
         (unless (hashq-ref seen-states obj)
           (hashq-set! seen-states obj #t)
           (set-osess-states-rev! sess (cons obj (osess-states-rev sess)))))
        ((derived-state? obj)
         (unless (hashq-ref seen-deriveds obj)
           (hashq-set! seen-deriveds obj #t)
           (set-osess-deriveds-rev! sess (cons obj (osess-deriveds-rev sess))))))))
    sess))

(define (union-eq xs ys)
  (cond
   ((null? ys) xs)
   ((null? xs) ys)
   (else
    (let loop ((rest ys) (acc xs))
      (if (null? rest)
          acc
          (let ((x (car rest)))
            (loop (cdr rest)
                  (if (memq x acc) acc (cons x acc)))))))))

(define (snapshot-observer-observe! obs phase scope thunk)
  (assert-snapshot-observer 'snapshot-observer-observe! obs)
  (unless (symbol? phase)
    (raise-assertion-error 'snapshot-observer-observe!
                           (format #f "phase must be a symbol, got ~s" phase)))
  (unless (procedure? thunk)
    (raise-assertion-error 'snapshot-observer-observe!
                           (format #f "thunk must be a procedure, got ~s" thunk)))
  (let* ((base-raw (fluid-ref %raw-read-observers-fluid))
         (base-sess (fluid-ref %observer-sessions-fluid))
         (base-inflight (fluid-ref %in-flight-sessions-fluid))
         (existing (find-in-flight-session base-inflight obs phase scope))
         (reentrant? (and existing #t))
         (sess (or existing (make-fresh-observer-session obs phase scope)))
         (next-sess (replace-observer-session base-sess obs sess))
         (next-inflight (if reentrant? base-inflight (cons sess base-inflight)))
         (dispatch (build-read-observer-dispatcher base-raw next-sess))
         (result
          (with-fluid* %raw-read-observers-fluid base-raw
            (lambda ()
              (with-fluid* %observer-sessions-fluid next-sess
                (lambda ()
                  (with-fluid* %in-flight-sessions-fluid next-inflight
                    (lambda ()
                      (with-fluid* %current-read-observer-fluid dispatch thunk)))))))))
    (unless reentrant?
      (let* ((states-rev (osess-states-rev sess))
             (deriveds-rev (osess-deriveds-rev sess))
             (obs-snap (current-snapshot))
             (non-global? (not (eq? obs-snap (rt-global-snap))))
             (derived-info
              (if (null? deriveds-rev)
                  '()
                  (without-read-observation
                   (lambda ()
                     (map (lambda (d)
                            (let* ((obs-val (derived-state-read-raw d #f))
                                   (obs-leaves (derived-state-leaf-dependencies d))
                                   (leaves
                                    (if non-global?
                                        (let ((g-leaves
                                               (with-exception-handler
                                                 (lambda (_ex) '())
                                                 (lambda ()
                                                   (call-with-committed-global-context
                                                    (lambda ()
                                                      (derived-state-leaf-dependencies d))))
                                                 #:unwind? #t)))
                                          (union-eq obs-leaves g-leaves))
                                        obs-leaves)))
                              (list d obs-val leaves)))
                          (reverse deriveds-rev)))))))
        (with-nonblocking-lock (sobs-lock obs)
          (lambda ()
            (let ((pm (or (hashq-ref (sobs-phases-ht obs) phase)
                          (let ((m (make-phase-map)))
                            (hashq-set! (sobs-phases-ht obs) phase m)
                            m))))
              (pm-clear-scope! pm scope)
              (let ((st-list (reverse states-rev)))
                (when (pair? st-list)
                  (hashq-set! (pm-scope->states pm) scope st-list)
                  (for-each (lambda (st)
                              (pm-ht-add-unique! (pm-state->scopes pm) st scope))
                            st-list)))
              (when (pair? derived-info)
                (hashq-set! (pm-scope->deriveds pm) scope (map car derived-info))
                (for-each
                 (lambda (info)
                   (let* ((d (car info))
                          (val (cadr info))
                          (leaves (caddr info))
                          (merged-leaves
                           (if non-global?
                               (union-eq leaves (hashq-ref (pm-derived->leaves pm) d '()))
                               leaves))
                          (cur (hashq-ref (pm-derived->scopes pm) d '())))
                     (hashq-set! (pm-derived->scopes pm) d (cons (cons scope val) cur))
                     (pm-sync-derived-leaves! pm d merged-leaves)))
                 derived-info)))))))
    result))

(define (sessions-have-obs? xs obs)
  (let lp ((rest xs))
    (and (pair? rest)
         (or (eq? (osess-obs (car rest)) obs)
             (lp (cdr rest))))))

(define (snapshot-observer-without-observation obs thunk)
  (assert-snapshot-observer 'snapshot-observer-without-observation obs)
  (unless (procedure? thunk)
    (raise-assertion-error 'snapshot-observer-without-observation
                           (format #f "thunk must be a procedure, got ~s" thunk)))
  (let ((base-sess (fluid-ref %observer-sessions-fluid)))
    (if (not (sessions-have-obs? base-sess obs))
        (thunk)
        (let* ((base-raw (fluid-ref %raw-read-observers-fluid))
               (next-sess (filter (lambda (s) (not (eq? (osess-obs s) obs))) base-sess))
               (dispatch (build-read-observer-dispatcher base-raw next-sess)))
          (with-fluid* %observer-sessions-fluid next-sess
            (lambda ()
              (with-fluid* %current-read-observer-fluid dispatch thunk)))))))

(define* (snapshot-observer-clear-scope! obs scope #:optional (phase #f))
  (assert-snapshot-observer 'snapshot-observer-clear-scope! obs)
  (when (and phase (not (symbol? phase)))
    (raise-assertion-error 'snapshot-observer-clear-scope!
                           (format #f "phase must be #f or symbol, got ~s" phase)))
  (with-nonblocking-lock (sobs-lock obs)
    (lambda ()
      (if phase
          (let ((pm (hashq-ref (sobs-phases-ht obs) phase)))
            (when pm (pm-clear-scope! pm scope)))
          (hash-for-each (lambda (_ph pm) (pm-clear-scope! pm scope))
                         (sobs-phases-ht obs)))))
  #t)

(define (snapshot-observer-clear! obs)
  (assert-snapshot-observer 'snapshot-observer-clear! obs)
  (with-nonblocking-lock (sobs-lock obs)
    (lambda ()
      (hash-for-each (lambda (_ph pm) (pm-clear-all! pm))
                     (sobs-phases-ht obs))))
  #t)

;;; --- 3-Phase Mosaic <frame-snapshot-observer> ---

(define-hot-record-type <frame-snapshot-observer>
  (%make-frame-snapshot-observer observer lock on-dirty
                                 recompose-q recompose-ht
                                 layout-q layout-ht
                                 draw-q draw-ht)
  frame-snapshot-observer?
  (observer     fobs-observer)
  (lock         fobs-lock)
  (on-dirty     fobs-on-dirty)
  (recompose-q  fobs-recompose-q  set-fobs-recompose-q!)
  (recompose-ht fobs-recompose-ht)
  (layout-q     fobs-layout-q     set-fobs-layout-q!)
  (layout-ht    fobs-layout-ht)
  (draw-q       fobs-draw-q       set-fobs-draw-q!)
  (draw-ht      fobs-draw-ht))

(define (assert-frame-observer who fobs)
  (unless (frame-snapshot-observer? fobs)
    (raise-assertion-error who (format #f "expected <frame-snapshot-observer>, got ~s" fobs))))

(define* (make-frame-snapshot-observer #:key (on-dirty! #f))
  (when (and on-dirty! (not (procedure? on-dirty!)))
    (raise-assertion-error 'make-frame-snapshot-observer
                           (format #f "on-dirty! must be #f or procedure, got ~s" on-dirty!)))
  (let* ((box (make-atomic-box #f))
         (enqueue-batch!
          (lambda (batch)
            (let ((fobs (atomic-box-ref box)))
              (when fobs
                (let ((newly-dirty
                       (with-nonblocking-lock (fobs-lock fobs)
                         (lambda ()
                           (let ((rec-empty? (null? (fobs-recompose-q fobs)))
                                 (lay-empty? (null? (fobs-layout-q fobs)))
                                 (drw-empty? (null? (fobs-draw-q fobs)))
                                 (rec-hit? #f)
                                 (lay-hit? #f)
                                 (drw-hit? #f))
                             (for-each
                              (lambda (ps)
                                (let ((phase (car ps))
                                      (scope (cdr ps)))
                                  (case phase
                                    ((recompose)
                                     (set! rec-hit? #t)
                                     (unless (hashq-ref (fobs-recompose-ht fobs) scope)
                                       (hashq-set! (fobs-recompose-ht fobs) scope #t)
                                       (set-fobs-recompose-q! fobs (cons scope (fobs-recompose-q fobs)))))
                                    ((layout)
                                     (set! lay-hit? #t)
                                     (unless (hashq-ref (fobs-layout-ht fobs) scope)
                                       (hashq-set! (fobs-layout-ht fobs) scope #t)
                                       (set-fobs-layout-q! fobs (cons scope (fobs-layout-q fobs)))))
                                    ((draw)
                                     (set! drw-hit? #t)
                                     (unless (hashq-ref (fobs-draw-ht fobs) scope)
                                       (hashq-set! (fobs-draw-ht fobs) scope #t)
                                       (set-fobs-draw-q! fobs (cons scope (fobs-draw-q fobs))))))))
                              batch)
                             (let ((acc '()))
                               (when (and drw-empty? drw-hit?)
                                 (set! acc (cons 'draw acc)))
                               (when (and lay-empty? lay-hit?)
                                 (set! acc (cons 'layout acc)))
                               (when (and rec-empty? rec-hit?)
                                 (set! acc (cons 'recompose acc)))
                               acc))))))
                  (when (and (pair? newly-dirty) (fobs-on-dirty fobs))
                    (for-each (fobs-on-dirty fobs) newly-dirty)))))))
         (obs (make-snapshot-observer
               (lambda (phase scope) (enqueue-batch! (list (cons phase scope))))
               #:phases '(recompose layout draw)
               #:on-batch! enqueue-batch!))
         (fobs (%make-frame-snapshot-observer obs
                                              (make-nonblocking-lock)
                                              on-dirty!
                                              '() (make-hash-table 16)
                                              '() (make-hash-table 16)
                                              '() (make-hash-table 16))))
    (atomic-box-set! box fobs)
    fobs))

(define (frame-observer-start! fobs)
  (assert-frame-observer 'frame-observer-start! fobs)
  (snapshot-observer-start! (fobs-observer fobs)))

(define (frame-observer-stop! fobs)
  (assert-frame-observer 'frame-observer-stop! fobs)
  (snapshot-observer-stop! (fobs-observer fobs)))

(define (frame-observer-running? fobs)
  (assert-frame-observer 'frame-observer-running? fobs)
  (snapshot-observer-running? (fobs-observer fobs)))

(define (frame-observer-observe-recompose! fobs scope thunk)
  (assert-frame-observer 'frame-observer-observe-recompose! fobs)
  (snapshot-observer-observe! (fobs-observer fobs) 'recompose scope thunk))

(define (frame-observer-observe-layout! fobs scope thunk)
  (assert-frame-observer 'frame-observer-observe-layout! fobs)
  (snapshot-observer-observe! (fobs-observer fobs) 'layout scope thunk))

(define (frame-observer-observe-draw! fobs scope thunk)
  (assert-frame-observer 'frame-observer-observe-draw! fobs)
  (snapshot-observer-observe! (fobs-observer fobs) 'draw scope thunk))

(define (frame-observer-without-observation fobs thunk)
  (assert-frame-observer 'frame-observer-without-observation fobs)
  (snapshot-observer-without-observation (fobs-observer fobs) thunk))

(define* (frame-observer-clear-scope! fobs scope #:optional (phase #f))
  (assert-frame-observer 'frame-observer-clear-scope! fobs)
  (snapshot-observer-clear-scope! (fobs-observer fobs) scope phase)
  (with-nonblocking-lock (fobs-lock fobs)
    (lambda ()
      (when (or (not phase) (eq? phase 'recompose))
        (hashq-remove! (fobs-recompose-ht fobs) scope)
        (set-fobs-recompose-q! fobs (delq scope (fobs-recompose-q fobs))))
      (when (or (not phase) (eq? phase 'layout))
        (hashq-remove! (fobs-layout-ht fobs) scope)
        (set-fobs-layout-q! fobs (delq scope (fobs-layout-q fobs))))
      (when (or (not phase) (eq? phase 'draw))
        (hashq-remove! (fobs-draw-ht fobs) scope)
        (set-fobs-draw-q! fobs (delq scope (fobs-draw-q fobs))))))
  #t)

(define (frame-observer-clear! fobs)
  (assert-frame-observer 'frame-observer-clear! fobs)
  (snapshot-observer-clear! (fobs-observer fobs))
  (with-nonblocking-lock (fobs-lock fobs)
    (lambda ()
      (set-fobs-recompose-q! fobs '())
      (hash-clear! (fobs-recompose-ht fobs))
      (set-fobs-layout-q! fobs '())
      (hash-clear! (fobs-layout-ht fobs))
      (set-fobs-draw-q! fobs '())
      (hash-clear! (fobs-draw-ht fobs))))
  #t)

(define (frame-observer-phase-dirty? fobs phase)
  (assert-frame-observer 'frame-observer-phase-dirty? fobs)
  (case phase
    ((recompose) (pair? (fobs-recompose-q fobs)))
    ((layout)    (pair? (fobs-layout-q fobs)))
    ((draw)      (pair? (fobs-draw-q fobs)))
    (else #f)))

(define (frame-observer-dirty-phases fobs)
  (assert-frame-observer 'frame-observer-dirty-phases fobs)
  (with-nonblocking-lock (fobs-lock fobs)
    (lambda ()
      (let ((acc '()))
        (when (pair? (fobs-draw-q fobs))
          (set! acc (cons 'draw acc)))
        (when (pair? (fobs-layout-q fobs))
          (set! acc (cons 'layout acc)))
        (when (pair? (fobs-recompose-q fobs))
          (set! acc (cons 'recompose acc)))
        acc))))

(define (frame-observer-drain-recompose! fobs)
  (assert-frame-observer 'frame-observer-drain-recompose! fobs)
  (with-nonblocking-lock (fobs-lock fobs)
    (lambda ()
      (let ((items (reverse (fobs-recompose-q fobs))))
        (set-fobs-recompose-q! fobs '())
        (hash-clear! (fobs-recompose-ht fobs))
        items))))

(define (frame-observer-drain-layout! fobs)
  (assert-frame-observer 'frame-observer-drain-layout! fobs)
  (with-nonblocking-lock (fobs-lock fobs)
    (lambda ()
      (let ((items (reverse (fobs-layout-q fobs))))
        (set-fobs-layout-q! fobs '())
        (hash-clear! (fobs-layout-ht fobs))
        items))))

(define (frame-observer-drain-draw! fobs)
  (assert-frame-observer 'frame-observer-drain-draw! fobs)
  (with-nonblocking-lock (fobs-lock fobs)
    (lambda ()
      (let ((items (reverse (fobs-draw-q fobs))))
        (set-fobs-draw-q! fobs '())
        (hash-clear! (fobs-draw-ht fobs))
        items))))

;;; ============================================================================
;;; 10. Structural Invariant Checker
;;; ============================================================================

(define* (snapshot-check-invariants! #:optional (state-objects '()) #:key (quiescent? #f))
  (with-nonblocking-lock %snapshot-lock
    (lambda ()
      (drain-orphan-pins-locked!)
      (let* ((g (rt-global-snap))
             (gid (snapshot-id g))
             (open (rt-open-set))
             (ginv (snapshot-invalid-set g))
             (expected-ginv (sidset-clear-raw open gid))
             (open-lo (or (sidset-lowest-raw open) (rt-next-id)))
             (expected-lo (let loop ((xs (rt-pin-table)) (m open-lo))
                            (if (null? xs) m (loop (cdr xs) (min m (cadr (car xs))))))))
        (unless (sidset-has-raw? open gid)
          (raise-assertion-error
           'snapshot-check-invariants!
           (format #f "global snapshot id ~a missing from open-set ~s"
                   gid (sidset->list-raw open))))
        (unless (equal? (sidset->list-raw ginv) (sidset->list-raw expected-ginv))
          (raise-assertion-error
           'snapshot-check-invariants!
           (format #f "global invalid-set drift: got ~s, expected ~s"
                   (sidset->list-raw ginv) (sidset->list-raw expected-ginv))))
        (unless (= (rt-lowest-pin) expected-lo)
          (raise-assertion-error
           'snapshot-check-invariants!
           (format #f "lowest-pinned-id drift: cached ~a, expected ~a"
                   (rt-lowest-pin) expected-lo)))
        (when quiescent?
          (unless (sidset-empty-raw? ginv)
            (raise-assertion-error
             'snapshot-check-invariants!
             (format #f "expected quiescent empty global.invalid, got ~s"
                     (sidset->list-raw ginv))))
          (unless (null? (rt-pin-table))
            (raise-assertion-error
             'snapshot-check-invariants!
             (format #f "expected quiescent empty pin-table, got ~a entries"
                     (length (rt-pin-table)))))
          (unless (= (rt-lowest-pin) gid)
            (raise-assertion-error
             'snapshot-check-invariants!
             (format #f "expected quiescent lowest-pinned-id ~a, got ~a"
                     gid (rt-lowest-pin)))))
        (for-each
         (lambda (obj)
           (unless (or (state-object? obj) (derived-state? obj))
             (raise-assertion-error
              'snapshot-check-invariants!
              (format #f "expected <state-object> or <derived-state>, got ~s" obj)))
           (let* ((is-state? (state-object? obj))
                  (head (if is-state?
                            (state-object-first-record obj)
                            (derived-state-first-record obj)))
                  (oid (if is-state? (state-object-id obj) (derived-state-id obj)))
                  (label (if is-state? "state-object" "derived-state"))
                  (next-id (rt-next-id)))
             (unless (state-record? head)
               (raise-assertion-error
                'snapshot-check-invariants!
                (format #f "~a #~a has empty or invalid record chain head ~s"
                        label oid head)))
             (let loop ((cur head) (seen-rids '()))
               (when cur
                 (unless (state-record? cur)
                   (raise-assertion-error
                    'snapshot-check-invariants!
                    (format #f "~a #~a has non-record chain link ~s"
                            label oid cur)))
                 (let ((rid (state-record-snapshot-id cur))
                       (st (state-record-stamp cur))
                       (val (state-record-value cur)))
                   (unless (and (integer? rid) (exact? rid) (>= rid 0) (< rid next-id))
                     (raise-assertion-error
                      'snapshot-check-invariants!
                      (format #f "~a #~a record has out-of-range snapshot-id ~s (next-id=~a)"
                              label oid rid next-id)))
                   (unless (and (integer? st) (exact? st) (>= st 1) (<= st %max-stamp))
                     (raise-assertion-error
                      'snapshot-check-invariants!
                      (format #f "~a #~a record has out-of-range stamp ~s"
                              label oid st)))
                   (if (= rid 0)
                       (begin
                         (unless (eq? val #f)
                           (raise-assertion-error
                            'snapshot-check-invariants!
                            (format #f "recycled record in ~a #~a retained non-#f value"
                                    label oid)))
                         (loop (state-record-next cur) seen-rids))
                       (begin
                         (when (memv rid seen-rids)
                           (raise-assertion-error
                            'snapshot-check-invariants!
                            (format #f "~a #~a has duplicate active snapshot-id ~a"
                                    label oid rid)))
                         (unless is-state?
                           (unless (and (derived-cache? val)
                                        (vector? (derived-cache-deps-vec val))
                                        (= (modulo (vector-length (derived-cache-deps-vec val)) 3) 0))
                             (raise-assertion-error
                              'snapshot-check-invariants!
                              (format #f "derived-state #~a record @~a has invalid cache ~s"
                                      oid rid val))))
                         (when quiescent?
                           (unless (<= rid gid)
                             (raise-assertion-error
                              'snapshot-check-invariants!
                              (format #f "~a #~a has active record @~a > global id ~a while quiescent"
                                      label oid rid gid))))
                         (loop (state-record-next cur) (cons rid seen-rids)))))))
             (when quiescent?
               (unless (readable-record-scan head gid ginv)
                 (raise-assertion-error
                  'snapshot-check-invariants!
                  (format #f "~a #~a has no readable record on quiescent global snapshot ~a"
                          label oid gid))))))
         state-objects))))
  #t)
