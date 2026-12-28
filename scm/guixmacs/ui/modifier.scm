;;; guixmacs --- Stateful Modifier.Node Chain, 60-Bit SizeConstraint & Coordinator (M2C-2)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Jetpack Compose-style stateful Modifier.Node reconciliation (INV-LAY1),
;;; unboxed 60-bit fixnum SizeConstraint / PackedSize / PackedOffset geometry, and
;;; zero-closure NodeCoordinator measure/draw/placement runners over <text-surface>.
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers (uses call-with-eval-cleanup)
;;;   - INV-LAY1: Stateful <modifier-node> chains reconcile in place (eq? preserved)
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs ui modifier)
  #:use-module (ice-9 exceptions)
  #:use-module ((guixmacs kernel raw) #:select (gm-unicode-char-width))
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs ui design)
  #:use-module (guixmacs tty surface)
  #:use-module (guixmacs tty input)
  #:export (;; 60-bit fixnum SizeConstraint & packed geometry
            %constraint-mask
            %constraint-infinity
            %max-constraint-dim
            constraints?
            make-constraints
            tight-constraints
            constraints-min-w
            constraints-max-w
            constraints-min-h
            constraints-max-h
            constraints-has-bounded-w?
            constraints-has-bounded-h?
            constraints-tight-w?
            constraints-tight-h?
            constrain-width
            constrain-height
            offset-constraints
            enforce-constraints
            pack-size
            unpack-size-w
            unpack-size-h
            %min-packed-offset
            %max-packed-offset
            pack-offset
            unpack-offset-dx
            unpack-offset-dy
            ;; Capability & phase dirty bitmasks
            CAP_NONE
            CAP_LAYOUT
            CAP_DRAW
            CAP_PARENT_DATA
            CAP_PLACED
            CAP_FOCUS
            CAP_KEY
            CAP_SEMANTICS
            DIRTY_NONE
            DIRTY_LAYOUT
            DIRTY_DRAW
            DIRTY_PARENT_DATA
            DIRTY_FOCUS
            DIRTY_SEMANTICS
            caps->dirty-mask
            ;; Modifier algebra & custom Modifier.Node API
            <modifier>
            modifier?
            %empty-modifier
            modifier-empty?
            modifier-elements
            modifier-element-count
            modifier-then
            modifier
            <modifier-element>
            modifier-element?
            make-modifier-element
            me-type-tag
            me-caps
            me-props
            <modifier-node>
            modifier-node?
            make-modifier-node
            mn-prev
            mn-next
            mn-owner
            mn-type-tag
            mn-kind-mask
            mn-aggregate-child-kind-mask
            mn-attached?
            mn-props
            mn-state
            set-mn-state!
            mn-coord-w
            mn-coord-h
            mn-coord-dx
            mn-coord-dy
            set-mn-coord-w!
            set-mn-coord-h!
            set-mn-coord-dx!
            set-mn-coord-dy!
            mn-key-fn
            mn-preview-key-fn
            ;; Chain lifecycle, reconciler & coordinator runners
            <modifier-node-chain>
            modifier-node-chain?
            make-modifier-node-chain
            modifier-chain-owner
            set-modifier-chain-owner!
            modifier-chain-head
            modifier-chain-tail
            modifier-chain-count
            modifier-chain-modifier
            modifier-chain-aggregate-mask
            modifier-chain-attached?
            modifier-chain->list
            modifier-chain-attach!
            modifier-chain-detach!
            modifier-chain-reset!
            reconcile-modifier-chain!
            modifier-measure-from!
            modifier-node-measure-next!
            modifier-chain-measure!
            modifier-draw-from!
            modifier-node-draw-next!
            modifier-chain-draw!
            modifier-chain-notify-placed!
            modifier-chain-parent-data
            modifier-chain-semantics
            modifier-chain-check-invariants!
            ;; Parent data record
            <parent-data>
            parent-data?
            make-parent-data
            parent-data-weight
            parent-data-fill?
            parent-data-align
            parent-data-match-parent-size?
            parent-data-z-index
            parent-data-extras
            ;; Focus node accessors
            focus-node?
            focus-node-id
            focus-node-enabled?
            focus-node-focused?
            focus-node-on-focus-change
            set-focus-node-focused!
            ;; Built-in layout modifiers
            padding
            size
            width
            height
            size-in
            fill-max-width
            fill-max-height
            fill-max-size
            offset
            ;; Built-in parent-data modifiers
            weight
            align
            match-parent-size
            z-index
            parent-data-modifier
            ;; Built-in draw modifiers
            background
            border
            clip-to-bounds
            draw-behind
            draw-with-content
            ;; Built-in lifecycle / focus / key / semantics modifiers
            on-placed
            focus-target
            on-key-event
            on-preview-key-event
            semantics))

;;; ============================================================================
;;; 1. Unboxed 60-Bit Fixnum SizeConstraint, PackedSize & PackedOffset
;;; ============================================================================

(define %constraint-mask     #x7fff)
(define %constraint-infinity #x7fff)
(define %max-constraint-dim  32766)
(define %constraints-all-mask #x0fffffffffffffff)

(define (assert-exact-int who val)
  (unless (and (integer? val) (exact? val))
    (raise-assertion-error who (format #f "expected exact integer, got ~s" val))))

(define (assert-nonneg-int who val)
  (unless (and (integer? val) (exact? val) (>= val 0))
    (raise-assertion-error who (format #f "expected non-negative exact integer, got ~s" val))))

(define (assert-finite-real who val)
  (unless (and (real? val) (finite? val))
    (raise-assertion-error who (format #f "expected finite real number, got ~s" val))))

(define-inlinable (constraints-min-w c) (logand c #x7fff))
(define-inlinable (constraints-max-w c) (logand (ash c -15) #x7fff))
(define-inlinable (constraints-min-h c) (logand (ash c -30) #x7fff))
(define-inlinable (constraints-max-h c) (logand (ash c -45) #x7fff))

(define-inlinable (constraints-has-bounded-w? c)
  (< (constraints-max-w c) %constraint-infinity))

(define-inlinable (constraints-has-bounded-h? c)
  (< (constraints-max-h c) %constraint-infinity))

(define-inlinable (constraints-tight-w? c)
  (= (constraints-min-w c) (constraints-max-w c)))

(define-inlinable (constraints-tight-h? c)
  (= (constraints-min-h c) (constraints-max-h c)))

(define-inlinable (pack-constraints-raw min-w max-w min-h max-h)
  (logior min-w
          (ash max-w 15)
          (ash min-h 30)
          (ash max-h 45)))

(define (constraints? c)
  (and (integer? c)
       (exact? c)
       (>= c 0)
       (<= c %constraints-all-mask)
       (let ((mnw (constraints-min-w c))
             (mxw (constraints-max-w c))
             (mnh (constraints-min-h c))
             (mxh (constraints-max-h c)))
         (and (< mnw %constraint-infinity)
              (< mnh %constraint-infinity)
              (<= mnw mxw)
              (<= mnh mxh)))))

(define (normalize-max-bound who val)
  (cond
   ((eq? val 'infinity) %constraint-infinity)
   ((and (integer? val) (exact? val) (>= val 0) (<= val %constraint-infinity)) val)
   (else
    (raise-assertion-error
     who
     (format #f "max bound must be 'infinity or exact integer in [0, ~a], got ~s"
             %constraint-infinity val)))))

(define (validate-min-bound who val)
  (when (eq? val 'infinity)
    (raise-assertion-error who "min bound cannot be 'infinity"))
  (unless (and (integer? val) (exact? val) (>= val 0) (<= val %max-constraint-dim))
    (raise-assertion-error
     who
     (format #f "min bound must be exact integer in [0, ~a], got ~s"
             %max-constraint-dim val)))
  val)

(define* (make-constraints #:key
                           (min-w 0)
                           (max-w %constraint-infinity)
                           (min-h 0)
                           (max-h %constraint-infinity))
  (let ((mnw (validate-min-bound 'make-constraints min-w))
        (mxw (normalize-max-bound 'make-constraints max-w))
        (mnh (validate-min-bound 'make-constraints min-h))
        (mxh (normalize-max-bound 'make-constraints max-h)))
    (when (> mnw mxw)
      (raise-assertion-error 'make-constraints
                             (format #f "min-w (~a) > max-w (~a)" mnw mxw)))
    (when (> mnh mxh)
      (raise-assertion-error 'make-constraints
                             (format #f "min-h (~a) > max-h (~a)" mnh mxh)))
    (pack-constraints-raw mnw mxw mnh mxh)))

(define (tight-constraints w h)
  (let ((cw (validate-min-bound 'tight-constraints w))
        (ch (validate-min-bound 'tight-constraints h)))
    (pack-constraints-raw cw cw ch ch)))

(define-inlinable (constrain-width c w)
  (let ((clamped (min %max-constraint-dim (max 0 w))))
    (max (constraints-min-w c) (min (constraints-max-w c) clamped))))

(define-inlinable (constrain-height c h)
  (let ((clamped (min %max-constraint-dim (max 0 h))))
    (max (constraints-min-h c) (min (constraints-max-h c) clamped))))

(define-inlinable (offset-constraints c dx dy)
  (let* ((mnw (constraints-min-w c))
         (mxw (constraints-max-w c))
         (mnh (constraints-min-h c))
         (mxh (constraints-max-h c))
         (raw-mnw (max 0 (min %max-constraint-dim (+ mnw dx))))
         (new-mxw (if (= mxw %constraint-infinity)
                      %constraint-infinity
                      (max 0 (min %max-constraint-dim (+ mxw dx)))))
         (new-mnw (min raw-mnw new-mxw))
         (raw-mnh (max 0 (min %max-constraint-dim (+ mnh dy))))
         (new-mxh (if (= mxh %constraint-infinity)
                      %constraint-infinity
                      (max 0 (min %max-constraint-dim (+ mxh dy)))))
         (new-mnh (min raw-mnh new-mxh)))
    (pack-constraints-raw new-mnw new-mxw new-mnh new-mxh)))

(define-inlinable (enforce-constraints outer inner)
  (let* ((o-mnw (constraints-min-w outer))
         (o-mxw (constraints-max-w outer))
         (o-mnh (constraints-min-h outer))
         (o-mxh (constraints-max-h outer))
         (i-mnw (constraints-min-w inner))
         (i-mxw (constraints-max-w inner))
         (i-mnh (constraints-min-h inner))
         (i-mxh (constraints-max-h inner))
         (new-mxw (if (= i-mxw %constraint-infinity)
                      o-mxw
                      (max o-mnw (min o-mxw i-mxw))))
         (new-mnw (min new-mxw (max o-mnw (min o-mxw i-mnw))))
         (new-mxh (if (= i-mxh %constraint-infinity)
                      o-mxh
                      (max o-mnh (min o-mxh i-mxh))))
         (new-mnh (min new-mxh (max o-mnh (min o-mxh i-mnh)))))
    (pack-constraints-raw new-mnw new-mxw new-mnh new-mxh)))

(define-inlinable (pack-size w h)
  (logior (logand (max 0 (min %max-constraint-dim w)) #x7fff)
          (ash (logand (max 0 (min %max-constraint-dim h)) #x7fff) 15)))

(define-inlinable (unpack-size-w ps) (logand ps #x7fff))
(define-inlinable (unpack-size-h ps) (logand (ash ps -15) #x7fff))

(define %min-packed-offset -524288) ;; -#x80000
(define %max-packed-offset  524287) ;;  #x7ffff

(define (assert-offset-coord who val)
  (unless (and (integer? val) (exact? val)
               (>= val %min-packed-offset)
               (<= val %max-packed-offset))
    (raise-assertion-error
     who (format #f "offset coordinate must be exact integer in [~a, ~a], got ~s"
                 %min-packed-offset %max-packed-offset val))))

(define-inlinable (pack-offset dx dy)
  (assert-offset-coord 'pack-offset dx)
  (assert-offset-coord 'pack-offset dy)
  (logior (logand dx #xfffff)
          (ash (logand dy #xfffff) 20)))

(define (assert-packed-offset who po)
  (unless (and (integer? po) (exact? po) (>= po 0) (<= po #xffffffffff))
    (raise-assertion-error
     who (format #f "expected 40-bit packed offset in [0, #xffffffffff], got ~s" po))))

(define-inlinable (unpack-offset-dx po)
  (assert-packed-offset 'unpack-offset-dx po)
  (let ((u (logand po #xfffff)))
    (if (>= u #x80000) (- u #x100000) u)))

(define-inlinable (unpack-offset-dy po)
  (assert-packed-offset 'unpack-offset-dy po)
  (let ((u (logand (ash po -20) #xfffff)))
    (if (>= u #x80000) (- u #x100000) u)))

;;; ============================================================================
;;; 2. Capability & Phase Dirty Bitmasks
;;; ============================================================================

(define CAP_NONE        0)
(define CAP_LAYOUT      1)
(define CAP_DRAW        2)
(define CAP_PARENT_DATA 4)
(define CAP_PLACED      8)
(define CAP_FOCUS       16)
(define CAP_KEY         32)
(define CAP_SEMANTICS   64)

(define DIRTY_NONE        0)
(define DIRTY_LAYOUT      1)
(define DIRTY_DRAW        2)
(define DIRTY_PARENT_DATA 4)
(define DIRTY_FOCUS       8)
(define DIRTY_SEMANTICS   16)

(define (caps->dirty-mask caps)
  (let ((d DIRTY_NONE))
    (when (not (= (logand caps CAP_LAYOUT) 0))
      (set! d (logior d DIRTY_LAYOUT DIRTY_DRAW)))
    (when (not (= (logand caps CAP_DRAW) 0))
      (set! d (logior d DIRTY_DRAW)))
    (when (not (= (logand caps CAP_PARENT_DATA) 0))
      (set! d (logior d DIRTY_PARENT_DATA DIRTY_LAYOUT DIRTY_DRAW)))
    (when (not (= (logand caps CAP_PLACED) 0))
      (set! d (logior d DIRTY_LAYOUT)))
    (when (not (= (logand caps CAP_FOCUS) 0))
      (set! d (logior d DIRTY_FOCUS)))
    (when (not (= (logand caps CAP_SEMANTICS) 0))
      (set! d (logior d DIRTY_SEMANTICS)))
    d))

;;; ============================================================================
;;; 3. Hot Records, Modifier Algebra & Node Chain Reconciler (INV-LAY1)
;;; ============================================================================

(define-hot-record-type <modifier-element>
  (%make-modifier-element type-tag caps props equal-fn create-fn update-fn)
  modifier-element?
  (type-tag  me-type-tag)
  (caps      me-caps)
  (props     me-props)
  (equal-fn  me-equal-fn)
  (create-fn me-create-fn)
  (update-fn me-update-fn))

(define* (make-modifier-element #:key
                                type-tag
                                (caps CAP_NONE)
                                (props #f)
                                (equal-fn equal?)
                                create-fn
                                update-fn)
  (unless (symbol? type-tag)
    (raise-assertion-error 'make-modifier-element
                           (format #f "type-tag must be a symbol, got ~s" type-tag)))
  (assert-nonneg-int 'make-modifier-element caps)
  (unless (procedure? equal-fn)
    (raise-assertion-error 'make-modifier-element "equal-fn must be a procedure"))
  (unless (procedure? create-fn)
    (raise-assertion-error 'make-modifier-element "create-fn must be a procedure"))
  (unless (procedure? update-fn)
    (raise-assertion-error 'make-modifier-element "update-fn must be a procedure"))
  (%make-modifier-element type-tag caps props equal-fn create-fn update-fn))

(define-hot-record-type <modifier>
  (%make-modifier elements)
  modifier?
  (elements modifier-elements))

(define-once %empty-modifier (%make-modifier '#()))

(define (modifier-element-count m)
  (unless (modifier? m)
    (raise-assertion-error 'modifier-element-count
                           (format #f "expected <modifier>, got ~s" m)))
  (vector-length (modifier-elements m)))

(define (modifier-empty? m)
  (unless (modifier? m)
    (raise-assertion-error 'modifier-empty?
                           (format #f "expected <modifier>, got ~s" m)))
  (= (vector-length (modifier-elements m)) 0))

(define (normalize-modifier-arg who x)
  (cond
   ((not x) %empty-modifier)
   ((modifier? x) x)
   ((modifier-element? x) (%make-modifier (vector x)))
   (else
    (raise-assertion-error
     who
     (format #f "expected <modifier>, <modifier-element>, or #f, got ~s" x)))))

(define (modifier-then m1 m2)
  (cond
   ((not m1) (normalize-modifier-arg 'modifier-then m2))
   ((not m2) (normalize-modifier-arg 'modifier-then m1))
   (else
    (let* ((a (if (modifier? m1) m1 (normalize-modifier-arg 'modifier-then m1)))
           (b (if (modifier? m2) m2 (normalize-modifier-arg 'modifier-then m2)))
           (va (modifier-elements a))
           (vb (modifier-elements b))
           (na (vector-length va))
           (nb (vector-length vb)))
      (cond
       ((= na 0) b)
       ((= nb 0) a)
       (else
        (let ((out (make-vector (+ na nb))))
          (do ((i 0 (+ i 1))) ((>= i na))
            (vector-set! out i (vector-ref va i)))
          (do ((i 0 (+ i 1))) ((>= i nb))
            (vector-set! out (+ na i) (vector-ref vb i)))
          (%make-modifier out))))))))

(define (modifier . args)
  (if (null? args)
      %empty-modifier
      (let ((total 0)
            (non-empty-count 0)
            (last-mod #f))
        (let count-lp ((xs args))
          (unless (null? xs)
            (let ((x (car xs)))
              (cond
               ((not x) (count-lp (cdr xs)))
               ((modifier? x)
                (let ((n (vector-length (modifier-elements x))))
                  (when (> n 0)
                    (set! total (+ total n))
                    (set! non-empty-count (+ non-empty-count 1))
                    (set! last-mod x)))
                (count-lp (cdr xs)))
               ((modifier-element? x)
                (set! total (+ total 1))
                (set! non-empty-count (+ non-empty-count 1))
                (set! last-mod #f)
                (count-lp (cdr xs)))
               (else
                (raise-assertion-error
                 'modifier
                 (format #f "expected <modifier>, <modifier-element>, or #f, got ~s" x)))))))
        (cond
         ((= total 0) %empty-modifier)
         ((and (= non-empty-count 1) last-mod) last-mod)
         (else
          (let ((out (make-vector total))
                (pos 0))
            (let fill-lp ((xs args))
              (unless (null? xs)
                (let ((x (car xs)))
                  (cond
                   ((not x) #f)
                   ((modifier? x)
                    (let* ((v (modifier-elements x))
                           (n (vector-length v)))
                      (do ((i 0 (+ i 1))) ((>= i n))
                        (vector-set! out (+ pos i) (vector-ref v i)))
                      (set! pos (+ pos n))))
                   ((modifier-element? x)
                    (vector-set! out pos x)
                    (set! pos (+ pos 1)))))
                (fill-lp (cdr xs))))
            (%make-modifier out)))))))

(define-hot-record-type <modifier-node>
  (%make-modifier-node prev next owner type-tag kind-mask aggregate-child-kind-mask
                       attached? props state
                       coord-w coord-h coord-dx coord-dy
                       on-attach on-detach
                       layout-fn draw-fn parent-data-fn placed-fn
                       key-fn preview-key-fn semantics-fn)
  modifier-node?
  (prev                     mn-prev                     set-mn-prev!)
  (next                     mn-next                     set-mn-next!)
  (owner                    mn-owner                    set-mn-owner!)
  (type-tag                 mn-type-tag)
  (kind-mask                mn-kind-mask)
  (aggregate-child-kind-mask mn-aggregate-child-kind-mask set-mn-aggregate-child-kind-mask!)
  (attached?                mn-attached?                set-mn-attached?!)
  (props                    mn-props                    set-mn-props!)
  (state                    mn-state                    set-mn-state!)
  (coord-w                  mn-coord-w                  set-mn-coord-w!)
  (coord-h                  mn-coord-h                  set-mn-coord-h!)
  (coord-dx                 mn-coord-dx                 set-mn-coord-dx!)
  (coord-dy                 mn-coord-dy                 set-mn-coord-dy!)
  (on-attach                mn-on-attach)
  (on-detach                mn-on-detach)
  (layout-fn                mn-layout-fn                set-mn-layout-fn!)
  (draw-fn                  mn-draw-fn                  set-mn-draw-fn!)
  (parent-data-fn           mn-parent-data-fn           set-mn-parent-data-fn!)
  (placed-fn                mn-placed-fn                set-mn-placed-fn!)
  (key-fn                   mn-key-fn                   set-mn-key-fn!)
  (preview-key-fn           mn-preview-key-fn           set-mn-preview-key-fn!)
  (semantics-fn             mn-semantics-fn             set-mn-semantics-fn!))

(define* (make-modifier-node #:key
                             type-tag
                             (kind-mask CAP_NONE)
                             (props #f)
                             (state #f)
                             (on-attach! #f)
                             (on-detach! #f)
                             (layout-fn #f)
                             (draw-fn #f)
                             (parent-data-fn #f)
                             (placed-fn #f)
                             (key-fn #f)
                             (preview-key-fn #f)
                             (semantics-fn #f))
  (unless (symbol? type-tag)
    (raise-assertion-error 'make-modifier-node
                           (format #f "type-tag must be a symbol, got ~s" type-tag)))
  (assert-nonneg-int 'make-modifier-node kind-mask)
  (%make-modifier-node #f #f #f type-tag kind-mask kind-mask
                       #f props state
                       -1 -1 0 0
                       on-attach! on-detach!
                       layout-fn draw-fn parent-data-fn placed-fn
                       key-fn preview-key-fn semantics-fn))

(define-hot-record-type <modifier-node-chain>
  (%make-modifier-node-chain owner head tail count modifier aggregate-mask attached? initialized?)
  modifier-node-chain?
  (owner          modifier-chain-owner          set-modifier-chain-owner!)
  (head           modifier-chain-head           set-mnc-head!)
  (tail           modifier-chain-tail           set-mnc-tail!)
  (count          modifier-chain-count          set-mnc-count!)
  (modifier       modifier-chain-modifier       set-mnc-modifier!)
  (aggregate-mask modifier-chain-aggregate-mask set-mnc-aggregate-mask!)
  (attached?      modifier-chain-attached?      set-mnc-attached?!)
  (initialized?   mnc-initialized?              set-mnc-initialized?!))

(define (assert-modifier-chain who chain)
  (unless (modifier-node-chain? chain)
    (raise-assertion-error who (format #f "expected <modifier-node-chain>, got ~s" chain))))

(define* (make-modifier-node-chain #:optional (owner #f) #:key (attached? #t))
  (%make-modifier-node-chain owner #f #f 0 %empty-modifier 0 (and attached? #t) #f))

(define (modifier-chain->list chain)
  (assert-modifier-chain 'modifier-chain->list chain)
  (let lp ((n (modifier-chain-head chain)) (acc '()))
    (if (not n)
        (reverse acc)
        (lp (mn-next n) (cons n acc)))))

(define (recompute-chain-aggregates! chain)
  (let lp ((n (modifier-chain-tail chain)) (agg 0) (cur-w -1) (cur-h -1))
    (if (not n)
        (begin
          (set-mnc-aggregate-mask! chain agg)
          agg)
        (let* ((km (mn-kind-mask n))
               (na (logior km agg))
               (is-layout? (not (= (logand km CAP_LAYOUT) 0))))
          (set-mn-aggregate-child-kind-mask! n na)
          (if is-layout?
              (lp (mn-prev n) na (mn-coord-w n) (mn-coord-h n))
              (begin
                (set-mn-coord-w! n cur-w)
                (set-mn-coord-h! n cur-h)
                (set-mn-coord-dx! n 0)
                (set-mn-coord-dy! n 0)
                (lp (mn-prev n) na cur-w cur-h)))))))

(define (run-modifier-callbacks-isolated! nodes getter)
  (let ((first-ex #f))
    (for-each
     (lambda (n)
       (let ((fn (getter n)))
         (when fn
           (with-exception-handler
             (lambda (ex) (unless first-ex (set! first-ex ex)))
             (lambda () (fn n))
             #:unwind? #t))))
     nodes)
    first-ex))

(define (modifier-chain-attach! chain)
  (assert-modifier-chain 'modifier-chain-attach! chain)
  (set-mnc-attached?! chain #t)
  (let ((newly-rev '()))
    (let lp ((n (modifier-chain-head chain)))
      (when n
        (unless (mn-attached? n)
          (set-mn-attached?! n #t)
          (set! newly-rev (cons n newly-rev)))
        (lp (mn-next n))))
    (let ((first-ex (run-modifier-callbacks-isolated! (reverse newly-rev) mn-on-attach)))
      (when first-ex (raise-exception first-ex))))
  #t)

(define (modifier-chain-detach! chain)
  (assert-modifier-chain 'modifier-chain-detach! chain)
  ;; Walk inner-to-outer (LIFO) while retaining linked nodes for SubcomposeLayout pooling.
  (set-mnc-attached?! chain #f)
  (let ((detached-rev '()))
    (let lp ((n (modifier-chain-tail chain)))
      (when n
        (when (mn-attached? n)
          (set-mn-attached?! n #f)
          (set! detached-rev (cons n detached-rev)))
        (lp (mn-prev n))))
    (let ((first-ex (run-modifier-callbacks-isolated! (reverse detached-rev) mn-on-detach)))
      (when first-ex (raise-exception first-ex))))
  #t)

(define (modifier-chain-reset! chain)
  (assert-modifier-chain 'modifier-chain-reset! chain)
  (let ((was-attached? (modifier-chain-attached? chain))
        (cur (modifier-chain-tail chain))
        (to-detach-rev '()))
    (let lp ((n cur))
      (when n
        (let ((prev (mn-prev n)))
          (when (and was-attached? (mn-attached? n))
            (set-mn-attached?! n #f)
            (set! to-detach-rev (cons n to-detach-rev)))
          (set-mn-prev! n #f)
          (set-mn-next! n #f)
          (set-mn-owner! n #f)
          (lp prev))))
    (set-mnc-head! chain #f)
    (set-mnc-tail! chain #f)
    (set-mnc-count! chain 0)
    (set-mnc-modifier! chain %empty-modifier)
    (set-mnc-aggregate-mask! chain 0)
    (set-mnc-initialized?! chain #f)
    (let ((first-ex (run-modifier-callbacks-isolated! (reverse to-detach-rev) mn-on-detach)))
      (when first-ex (raise-exception first-ex)))
    #t))

(define (instantiate-modifier-node elem)
  (let ((n ((me-create-fn elem) (me-props elem))))
    (unless (modifier-node? n)
      (raise-assertion-error 'reconcile-modifier-chain!
                             (format #f "create-fn for ~s did not return <modifier-node>: ~s"
                                     (me-type-tag elem) n)))
    (set-mn-props! n (me-props elem))
    n))

(define (update-modifier-node-in-place! node elem)
  (let ((new-props (me-props elem))
        (eq-fn (me-equal-fn elem)))
    (if (eq-fn (mn-props node) new-props)
        DIRTY_NONE
        (let ((d ((me-update-fn elem) node new-props)))
          (set-mn-props! node new-props)
          (if (and (integer? d) (exact? d) (>= d 0)) d DIRTY_NONE)))))

(define (same-type-tags-in-order? head elems nlen)
  (let lp ((n head) (i 0))
    (cond
     ((>= i nlen) (not n))
     ((not n) #f)
     ((eq? (mn-type-tag n) (me-type-tag (vector-ref elems i)))
      (lp (mn-next n) (+ i 1)))
     (else #f))))

(define (find-matching-old-in-window old-vec used-vec mid-start old-mid-end elem)
  ;; Prefer an exact equal-props match in the middle window before falling back to type-tag.
  (let ((tag (me-type-tag elem))
        (eq-fn (me-equal-fn elem))
        (nprops (me-props elem))
        (tag-hit #f))
    (let lp ((j mid-start))
      (if (>= j old-mid-end)
          tag-hit
          (if (vector-ref used-vec j)
              (lp (+ j 1))
              (let ((cand (vector-ref old-vec j)))
                (if (eq? (mn-type-tag cand) tag)
                    (if (eq-fn (mn-props cand) nprops)
                        j
                        (begin
                          (unless tag-hit (set! tag-hit j))
                          (lp (+ j 1))))
                    (lp (+ j 1)))))))))

(define (reconcile-modifier-chain! chain new-mod)
  (assert-modifier-chain 'reconcile-modifier-chain! chain)
  (let ((mod (if (modifier? new-mod)
                 new-mod
                 (normalize-modifier-arg 'reconcile-modifier-chain! new-mod))))
    ;; Fast Path 1: eq? modifier identity (0 B allocated!).
    (if (and (mnc-initialized? chain)
             (eq? mod (modifier-chain-modifier chain)))
        DIRTY_NONE
        (let* ((elems (modifier-elements mod))
               (new-len (vector-length elems))
               (old-len (modifier-chain-count chain))
               (old-head (modifier-chain-head chain)))
          ;; Fast Path 2: same length & type-tags in order (0 temporary vector allocations!).
          (if (and (> new-len 0)
                   (= old-len new-len)
                   (same-type-tags-in-order? old-head elems new-len))
              (begin
                (set-mnc-initialized?! chain #f)
                (let lp ((n old-head) (i 0) (dirty DIRTY_NONE))
                  (if (>= i new-len)
                      (begin
                        (set-mnc-modifier! chain mod)
                        (set-mnc-initialized?! chain #t)
                        dirty)
                      (let ((d (update-modifier-node-in-place! n (vector-ref elems i))))
                        (lp (mn-next n) (+ i 1) (logior dirty d))))))
              ;; General Structural Path: prefix + suffix + middle-window reconciliation.
              (let* ((owner (modifier-chain-owner chain))
                     (chain-attached? (modifier-chain-attached? chain))
                     (old-vec (make-vector old-len #f))
                     (used-vec (make-vector old-len #f))
                     (new-vec (make-vector new-len #f))
                     (is-new-vec (make-vector new-len #f))
                     (dirty DIRTY_NONE))
                (set-mnc-initialized?! chain #f)
                (let fill ((n old-head) (i 0))
                  (when n
                    (vector-set! old-vec i n)
                    (fill (mn-next n) (+ i 1))))
                ;; 1. Common prefix match.
                (let* ((limit (min old-len new-len))
                       (prefix
                        (let lp ((i 0))
                          (if (and (< i limit)
                                   (eq? (mn-type-tag (vector-ref old-vec i))
                                        (me-type-tag (vector-ref elems i))))
                              (let* ((nd (vector-ref old-vec i))
                                     (el (vector-ref elems i))
                                     (d (update-modifier-node-in-place! nd el)))
                                (vector-set! used-vec i #t)
                                (vector-set! new-vec i nd)
                                (set! dirty (logior dirty d))
                                (lp (+ i 1)))
                              i)))
                       ;; 2. Common suffix match.
                       (max-suffix (- limit prefix))
                       (suffix
                        (let lp ((k 0))
                          (if (and (< k max-suffix)
                                   (let ((oi (- old-len 1 k))
                                         (ni (- new-len 1 k)))
                                     (eq? (mn-type-tag (vector-ref old-vec oi))
                                          (me-type-tag (vector-ref elems ni)))))
                              (let* ((oi (- old-len 1 k))
                                     (ni (- new-len 1 k))
                                     (nd (vector-ref old-vec oi))
                                     (el (vector-ref elems ni))
                                     (d (update-modifier-node-in-place! nd el)))
                                (vector-set! used-vec oi #t)
                                (vector-set! new-vec ni nd)
                                (set! dirty (logior dirty d))
                                (lp (+ k 1)))
                              k)))
                       (old-mid-end (- old-len suffix))
                       (new-mid-end (- new-len suffix))
                       (matched-old-vec (make-vector new-len -1))
                       (last-matched-old -1))
                  ;; 3. Middle-window match (reusing matching type-tag nodes eq? in place).
                  (do ((i prefix (+ i 1))) ((>= i new-mid-end))
                    (let* ((el (vector-ref elems i))
                           (hit (find-matching-old-in-window old-vec used-vec prefix old-mid-end el)))
                      (if hit
                          (let* ((nd (vector-ref old-vec hit))
                                 (d (update-modifier-node-in-place! nd el)))
                            (vector-set! used-vec hit #t)
                            (vector-set! new-vec i nd)
                            (vector-set! matched-old-vec i hit)
                            (set! dirty (logior dirty d))
                            (if (< hit last-matched-old)
                                (begin
                                  (set! dirty (logior dirty (caps->dirty-mask (mn-kind-mask nd))))
                                  (do ((j prefix (+ j 1))) ((>= j i))
                                    (when (> (vector-ref matched-old-vec j) hit)
                                      (set! dirty (logior dirty (caps->dirty-mask (mn-kind-mask (vector-ref new-vec j))))))))
                                (set! last-matched-old hit)))
                          (let ((fresh (instantiate-modifier-node el)))
                            (vector-set! new-vec i fresh)
                            (vector-set! is-new-vec i #t)
                            (set! dirty (logior dirty (caps->dirty-mask (mn-kind-mask fresh))))))))
                  ;; 4. Scrub removed nodes & collect attached ones inner-to-outer (LIFO)
                  ;;    BEFORE running any user callbacks so chain invariants hold on throw.
                  (let ((removed-to-detach-rev '())
                        (new-to-attach-rev '()))
                    (do ((i (- old-len 1) (- i 1))) ((< i 0))
                      (unless (vector-ref used-vec i)
                        (let ((rm (vector-ref old-vec i)))
                          (set! dirty (logior dirty (caps->dirty-mask (mn-kind-mask rm))))
                          (when (mn-attached? rm)
                            (set-mn-attached?! rm #f)
                            (set! removed-to-detach-rev (cons rm removed-to-detach-rev)))
                          (set-mn-prev! rm #f)
                          (set-mn-next! rm #f)
                          (set-mn-owner! rm #f))))
                    ;; 5. Atomically relink doubly-linked chain, sync mn-attached?, & recompute aggregates.
                    (if (= new-len 0)
                        (begin
                          (set-mnc-head! chain #f)
                          (set-mnc-tail! chain #f))
                        (begin
                          (do ((i 0 (+ i 1))) ((>= i new-len))
                            (let ((nd (vector-ref new-vec i)))
                              (set-mn-owner! nd owner)
                              (set-mn-prev! nd (if (> i 0) (vector-ref new-vec (- i 1)) #f))
                              (set-mn-next! nd (if (< (+ i 1) new-len) (vector-ref new-vec (+ i 1)) #f))
                              (when (and chain-attached? (vector-ref is-new-vec i))
                                (set-mn-attached?! nd #t)
                                (set! new-to-attach-rev (cons nd new-to-attach-rev)))))
                          (set-mnc-head! chain (vector-ref new-vec 0))
                          (set-mnc-tail! chain (vector-ref new-vec (- new-len 1)))))
                    (set-mnc-count! chain new-len)
                    (recompute-chain-aggregates! chain)
                    ;; 6. Run isolated on-detach! (LIFO) then on-attach! (FIFO); commit Fast Path 1 only on success.
                    (let* ((ex1 (run-modifier-callbacks-isolated! (reverse removed-to-detach-rev) mn-on-detach))
                           (ex2 (run-modifier-callbacks-isolated! (reverse new-to-attach-rev) mn-on-attach))
                           (first-ex (or ex1 ex2)))
                      (when first-ex
                        (raise-exception first-ex))
                      (set-mnc-modifier! chain mod)
                      (set-mnc-initialized?! chain #t)
                      dirty)))))))))

(define (modifier-chain-check-invariants! chain)
  (assert-modifier-chain 'modifier-chain-check-invariants! chain)
  (let ((owner (modifier-chain-owner chain))
        (attached? (modifier-chain-attached? chain))
        (head (modifier-chain-head chain))
        (tail (modifier-chain-tail chain))
        (expected-count (modifier-chain-count chain)))
    (if (not head)
        (begin
          (when tail
            (raise-assertion-error 'modifier-chain-check-invariants! "empty head with non-empty tail"))
          (unless (= expected-count 0)
            (raise-assertion-error 'modifier-chain-check-invariants! "empty head with count != 0"))
          (unless (= (modifier-chain-aggregate-mask chain) 0)
            (raise-assertion-error 'modifier-chain-check-invariants! "empty chain has non-zero aggregate-mask")))
        (begin
          (when (mn-prev head)
            (raise-assertion-error 'modifier-chain-check-invariants! "head has non-#f prev"))
          (when (or (not tail) (mn-next tail))
            (raise-assertion-error 'modifier-chain-check-invariants! "tail invalid or has non-#f next"))
          (let lp ((n head) (prev #f) (cnt 0))
            (cond
             ((not n)
              (unless (= cnt expected-count)
                (raise-assertion-error 'modifier-chain-check-invariants!
                                       (format #f "chain count mismatch: got ~a, expected ~a" cnt expected-count)))
              (unless (eq? prev tail)
                (raise-assertion-error 'modifier-chain-check-invariants! "last node != tail")))
             (else
              (unless (eq? (mn-prev n) prev)
                (raise-assertion-error 'modifier-chain-check-invariants! "broken prev link"))
              (unless (eq? (mn-owner n) owner)
                (raise-assertion-error 'modifier-chain-check-invariants! "node owner mismatch"))
              (unless (eq? (mn-attached? n) attached?)
                (raise-assertion-error 'modifier-chain-check-invariants! "node attached? mismatch"))
              (lp (mn-next n) n (+ cnt 1)))))
          (let agg-lp ((n tail) (acc 0))
            (if (not n)
                (unless (= (modifier-chain-aggregate-mask chain) acc)
                  (raise-assertion-error 'modifier-chain-check-invariants! "chain aggregate-mask mismatch"))
                (let ((expected-agg (logior (mn-kind-mask n) acc)))
                  (unless (= (mn-aggregate-child-kind-mask n) expected-agg)
                    (raise-assertion-error 'modifier-chain-check-invariants!
                                           (format #f "node ~s aggregate mask mismatch" (mn-type-tag n))))
                  (agg-lp (mn-prev n) expected-agg))))))
    #t))

;;; ============================================================================
;;; 4. Zero-Closure NodeCoordinator Runners
;;; ============================================================================

(define (modifier-measure-from! node constraints inner-measure-fn)
  (if (not node)
      (inner-measure-fn constraints)
      (if (not (= (logand (mn-kind-mask node) CAP_LAYOUT) 0))
          (let ((ps ((mn-layout-fn node) node constraints inner-measure-fn)))
            (set-mn-coord-w! node (unpack-size-w ps))
            (set-mn-coord-h! node (unpack-size-h ps))
            ps)
          (let ((ps (modifier-measure-from! (mn-next node) constraints inner-measure-fn)))
            (set-mn-coord-w! node (unpack-size-w ps))
            (set-mn-coord-h! node (unpack-size-h ps))
            (set-mn-coord-dx! node 0)
            (set-mn-coord-dy! node 0)
            ps))))

(define-inlinable (modifier-node-measure-next! node child-constraints inner-measure-fn)
  (modifier-measure-from! (mn-next node) child-constraints inner-measure-fn))

(define (modifier-chain-measure! chain constraints inner-measure-fn)
  (assert-modifier-chain 'modifier-chain-measure! chain)
  (unless (constraints? constraints)
    (raise-assertion-error 'modifier-chain-measure!
                           (format #f "expected packed SizeConstraint, got ~s" constraints)))
  (modifier-measure-from! (modifier-chain-head chain) constraints inner-measure-fn))

(define (modifier-draw-from! node surf x y inner-w inner-h inner-draw-fn)
  (if (not node)
      (inner-draw-fn surf x y inner-w inner-h)
      (if (not (= (logand (mn-kind-mask node) CAP_DRAW) 0))
          ((mn-draw-fn node) node surf x y
           (mn-coord-w node) (mn-coord-h node)
           inner-w inner-h inner-draw-fn)
          (modifier-draw-from! (mn-next node) surf
                               (+ x (mn-coord-dx node))
                               (+ y (mn-coord-dy node))
                               inner-w inner-h inner-draw-fn))))

(define-inlinable (modifier-node-draw-next! node surf x y inner-w inner-h inner-draw-fn)
  (modifier-draw-from! (mn-next node) surf
                       (+ x (mn-coord-dx node))
                       (+ y (mn-coord-dy node))
                       inner-w inner-h inner-draw-fn))

(define (modifier-chain-draw! chain surf origin-x origin-y inner-w inner-h inner-draw-fn)
  (assert-modifier-chain 'modifier-chain-draw! chain)
  (unless (text-surface? surf)
    (raise-assertion-error 'modifier-chain-draw!
                           (format #f "expected <text-surface>, got ~s" surf)))
  (modifier-draw-from! (modifier-chain-head chain) surf origin-x origin-y inner-w inner-h inner-draw-fn))

(define (modifier-chain-notify-placed! chain origin-x origin-y inner-w inner-h)
  (assert-modifier-chain 'modifier-chain-notify-placed! chain)
  (if (= (logand (modifier-chain-aggregate-mask chain) CAP_PLACED) 0)
      #f
      (let lp ((n (modifier-chain-head chain)) (cx origin-x) (cy origin-y))
        (when n
          (when (not (= (logand (mn-kind-mask n) CAP_PLACED) 0))
            (let ((fn (mn-placed-fn n))
                  (w (if (>= (mn-coord-w n) 0) (mn-coord-w n) inner-w))
                  (h (if (>= (mn-coord-h n) 0) (mn-coord-h n) inner-h)))
              (when fn (fn n cx cy w h))))
          (lp (mn-next n) (+ cx (mn-coord-dx n)) (+ cy (mn-coord-dy n))))
        #t)))

(define-hot-record-type <parent-data>
  (%make-parent-data weight fill? align match-parent-size? z-index extras)
  parent-data?
  (weight             parent-data-weight             set-pd-weight!)
  (fill?              parent-data-fill?              set-pd-fill?!)
  (align              parent-data-align              set-pd-align!)
  (match-parent-size? parent-data-match-parent-size? set-pd-match-parent-size?!)
  (z-index            parent-data-z-index            set-pd-z-index!)
  (extras             parent-data-extras             set-pd-extras!))

(define* (make-parent-data #:key
                           (weight #f)
                           (fill? #t)
                           (align #f)
                           (match-parent-size? #f)
                           (z-index 0)
                           (extras '()))
  (%make-parent-data weight (and fill? #t) align (and match-parent-size? #t) z-index extras))

(define (modifier-chain-parent-data chain)
  (assert-modifier-chain 'modifier-chain-parent-data chain)
  (if (= (logand (modifier-chain-aggregate-mask chain) CAP_PARENT_DATA) 0)
      #f
      (let ((pd (make-parent-data)))
        ;; Walk inner-to-outer (tail -> head) so outer modifiers override inner modifiers.
        (let lp ((n (modifier-chain-tail chain)))
          (when n
            (when (not (= (logand (mn-kind-mask n) CAP_PARENT_DATA) 0))
              (let ((fn (mn-parent-data-fn n)))
                (when fn (fn n pd))))
            (lp (mn-prev n))))
        pd)))

(define (modifier-chain-semantics chain)
  (assert-modifier-chain 'modifier-chain-semantics chain)
  (if (= (logand (modifier-chain-aggregate-mask chain) CAP_SEMANTICS) 0)
      #f
      (let ((role #f)
            (label #f)
            (state-alist '()))
        ;; Walk inner-to-outer (tail -> head) so outer modifiers override inner fields.
        (let lp ((n (modifier-chain-tail chain)))
          (when n
            (when (not (= (logand (mn-kind-mask n) CAP_SEMANTICS) 0))
              (let ((spec ((mn-semantics-fn n) n)))
                (let ((r (assq-ref spec 'role))
                      (l (assq-ref spec 'label))
                      (st (assq-ref spec 'state)))
                  (when r (set! role r))
                  (when l (set! label l))
                  (when (pair? st)
                    (for-each
                     (lambda (kv)
                       (set! state-alist (assq-set! state-alist (car kv) (cdr kv))))
                     st)))))
            (lp (mn-prev n))))
        `((role . ,role)
          (label . ,label)
          (state . ,state-alist)))))

;;; ============================================================================
;;; 5. Built-In Layout, Parent-Data, Draw, Lifecycle, Focus, Key & Semantics
;;; ============================================================================

;; --- 5.1 Layout Modifiers ---

(define (padding . args)
  (let ((l 0) (t 0) (r 0) (b 0))
    (cond
     ((and (= (length args) 1) (integer? (car args)) (exact? (car args)))
      (let ((all (car args)))
        (assert-nonneg-int 'padding all)
        (set! l all) (set! t all) (set! r all) (set! b all)))
     (else
      (let ((left-set? #f) (top-set? #f) (right-set? #f) (bottom-set? #f)
            (horiz #f) (vert #f))
        (let lp ((xs args))
          (unless (null? xs)
            (when (null? (cdr xs))
              (raise-assertion-error 'padding (format #f "missing value for keyword ~s" (car xs))))
            (let ((kw (car xs)) (v (cadr xs)))
              (cond
               ((eq? kw #:left)       (assert-nonneg-int 'padding v) (set! l v) (set! left-set? #t))
               ((eq? kw #:top)        (assert-nonneg-int 'padding v) (set! t v) (set! top-set? #t))
               ((eq? kw #:right)      (assert-nonneg-int 'padding v) (set! r v) (set! right-set? #t))
               ((eq? kw #:bottom)     (assert-nonneg-int 'padding v) (set! b v) (set! bottom-set? #t))
               ((eq? kw #:horizontal) (assert-nonneg-int 'padding v) (set! horiz v))
               ((eq? kw #:vertical)   (assert-nonneg-int 'padding v) (set! vert v))
               (else (raise-assertion-error 'padding (format #f "unknown padding argument ~s" kw)))))
            (lp (cddr xs))))
        (when horiz
          (unless left-set?  (set! l horiz))
          (unless right-set? (set! r horiz)))
        (when vert
          (unless top-set?    (set! t vert))
          (unless bottom-set? (set! b vert))))))
    (let ((spec (vector l t r b)))
      (make-modifier-element
       #:type-tag 'padding
       #:caps CAP_LAYOUT
       #:props spec
       #:equal-fn equal?
       #:create-fn
       (lambda (p)
         (make-modifier-node
          #:type-tag 'padding
          #:kind-mask CAP_LAYOUT
          #:props p
          #:layout-fn
          (lambda (node c inner-fn)
            (let* ((sv (mn-props node))
                   (pl (vector-ref sv 0))
                   (pt (vector-ref sv 1))
                   (pr (vector-ref sv 2))
                   (pb (vector-ref sv 3))
                   (hpad (+ pl pr))
                   (vpad (+ pt pb))
                   (child-c (offset-constraints c (- hpad) (- vpad)))
                   (ps (modifier-node-measure-next! node child-c inner-fn))
                   (cw (constrain-width c (+ (unpack-size-w ps) hpad)))
                   (ch (constrain-height c (+ (unpack-size-h ps) vpad))))
              (set-mn-coord-w! node cw)
              (set-mn-coord-h! node ch)
              (set-mn-coord-dx! node pl)
              (set-mn-coord-dy! node pt)
              (pack-size cw ch)))))
       #:update-fn
       (lambda (_node _new-p)
         (logior DIRTY_LAYOUT DIRTY_DRAW))))))

(define* (size-in #:key
                  (min-w 0)
                  (max-w %constraint-infinity)
                  (min-h 0)
                  (max-h %constraint-infinity))
  (let ((c-spec (make-constraints #:min-w min-w #:max-w max-w #:min-h min-h #:max-h max-h)))
    (make-modifier-element
     #:type-tag 'size-in
     #:caps CAP_LAYOUT
     #:props c-spec
     #:equal-fn =
     #:create-fn
     (lambda (p)
       (make-modifier-node
        #:type-tag 'size-in
        #:kind-mask CAP_LAYOUT
        #:props p
        #:layout-fn
        (lambda (node c inner-fn)
          (let* ((target (enforce-constraints c (mn-props node)))
                 (ps (modifier-node-measure-next! node target inner-fn))
                 (cw (constrain-width c (unpack-size-w ps)))
                 (ch (constrain-height c (unpack-size-h ps))))
            (set-mn-coord-w! node cw)
            (set-mn-coord-h! node ch)
            (set-mn-coord-dx! node 0)
            (set-mn-coord-dy! node 0)
            (pack-size cw ch)))))
     #:update-fn
     (lambda (_node _new-p)
       (logior DIRTY_LAYOUT DIRTY_DRAW)))))

(define* (size w #:optional (h w))
  (let ((ww (validate-min-bound 'size w))
        (hh (validate-min-bound 'size h)))
    (size-in #:min-w ww #:max-w ww #:min-h hh #:max-h hh)))

(define (width w)
  (let ((ww (validate-min-bound 'width w)))
    (size-in #:min-w ww #:max-w ww)))

(define (height h)
  (let ((hh (validate-min-bound 'height h)))
    (size-in #:min-h hh #:max-h hh)))

(define (validate-fraction who f)
  (assert-finite-real who f)
  (unless (and (> f 0.0) (<= f 1.0))
    (raise-assertion-error who (format #f "fraction must be in (0.0, 1.0], got ~s" f)))
  (exact->inexact f))

(define (make-fill-modifier tag frac-w frac-h)
  (let ((spec (cons frac-w frac-h)))
    (make-modifier-element
     #:type-tag tag
     #:caps CAP_LAYOUT
     #:props spec
     #:equal-fn equal?
     #:create-fn
     (lambda (p)
       (make-modifier-node
        #:type-tag tag
        #:kind-mask CAP_LAYOUT
        #:props p
        #:layout-fn
        (lambda (node c inner-fn)
          (let* ((sp (mn-props node))
                 (fw (car sp))
                 (fh (cdr sp))
                 (c-mnw (constraints-min-w c))
                 (c-mxw (constraints-max-w c))
                 (c-mnh (constraints-min-h c))
                 (c-mxh (constraints-max-h c))
                 (mnw c-mnw) (mxw c-mxw)
                 (mnh c-mnh) (mxh c-mxh))
            (when (and fw (< c-mxw %constraint-infinity))
              (let ((tw (max c-mnw (min c-mxw (inexact->exact (round (* c-mxw fw)))))))
                (set! mnw tw)
                (set! mxw tw)))
            (when (and fh (< c-mxh %constraint-infinity))
              (let ((th (max c-mnh (min c-mxh (inexact->exact (round (* c-mxh fh)))))))
                (set! mnh th)
                (set! mxh th)))
            (let* ((ps (modifier-node-measure-next! node (pack-constraints-raw mnw mxw mnh mxh) inner-fn))
                   (cw (constrain-width c (unpack-size-w ps)))
                   (ch (constrain-height c (unpack-size-h ps))))
              (set-mn-coord-w! node cw)
              (set-mn-coord-h! node ch)
              (set-mn-coord-dx! node 0)
              (set-mn-coord-dy! node 0)
              (pack-size cw ch))))))
     #:update-fn
     (lambda (_node _new-p)
       (logior DIRTY_LAYOUT DIRTY_DRAW)))))

(define* (fill-max-width #:optional (fraction 1.0))
  (make-fill-modifier 'fill-max-width (validate-fraction 'fill-max-width fraction) #f))

(define* (fill-max-height #:optional (fraction 1.0))
  (make-fill-modifier 'fill-max-height #f (validate-fraction 'fill-max-height fraction)))

(define* (fill-max-size #:optional (fraction 1.0))
  (let ((f (validate-fraction 'fill-max-size fraction)))
    (make-fill-modifier 'fill-max-size f f)))

(define (offset-node-layout-fn node c inner-fn)
  (let* ((p (mn-props node))
         (ps (modifier-node-measure-next! node c inner-fn))
         (cw (unpack-size-w ps))
         (ch (unpack-size-h ps)))
    (if (pair? p)
        (begin
          (set-mn-coord-w! node cw)
          (set-mn-coord-h! node ch)
          (set-mn-coord-dx! node (car p))
          (set-mn-coord-dy! node (cdr p))
          ps)
        (let ((res (p))
              (dx 0)
              (dy 0))
          (cond
           ((pair? res)
            (assert-offset-coord 'offset (car res))
            (assert-offset-coord 'offset (cdr res))
            (set! dx (car res))
            (set! dy (cdr res)))
           ((and (integer? res) (exact? res) (>= res 0) (<= res #xffffffffff))
            (set! dx (unpack-offset-dx res))
            (set! dy (unpack-offset-dy res)))
           (else
            (raise-assertion-error
             'offset
             (format #f "offset thunk must return (dx . dy) or packed offset, got ~s" res))))
          (set-mn-coord-w! node cw)
          (set-mn-coord-h! node ch)
          (set-mn-coord-dx! node dx)
          (set-mn-coord-dy! node dy)
          ps))))

(define offset
  (case-lambda
    ((thunk)
     (unless (procedure? thunk)
       (raise-assertion-error 'offset
                              (format #f "1-arg offset expects procedure, got ~s" thunk)))
     (make-modifier-element
      #:type-tag 'offset
      #:caps CAP_LAYOUT
      #:props thunk
      #:equal-fn equal?
      #:create-fn
      (lambda (p)
        (make-modifier-node
         #:type-tag 'offset
         #:kind-mask CAP_LAYOUT
         #:props p
         #:layout-fn offset-node-layout-fn))
      #:update-fn
      (lambda (_node _new-p)
        (logior DIRTY_LAYOUT DIRTY_DRAW))))
    ((dx dy)
     (assert-offset-coord 'offset dx)
     (assert-offset-coord 'offset dy)
     (let ((spec (cons dx dy)))
       (make-modifier-element
        #:type-tag 'offset
        #:caps CAP_LAYOUT
        #:props spec
        #:equal-fn equal?
        #:create-fn
        (lambda (p)
          (make-modifier-node
           #:type-tag 'offset
           #:kind-mask CAP_LAYOUT
           #:props p
           #:layout-fn offset-node-layout-fn))
        #:update-fn
        (lambda (_node _new-p)
          (logior DIRTY_LAYOUT DIRTY_DRAW)))))))

;; --- 5.2 Parent-Data Modifiers ---

(define* (weight w #:key (fill? #t))
  (assert-finite-real 'weight w)
  (unless (> w 0)
    (raise-assertion-error 'weight (format #f "weight must be > 0, got ~s" w)))
  (unless (boolean? fill?)
    (raise-assertion-error 'weight (format #f "fill? must be boolean, got ~s" fill?)))
  (let ((spec (cons w fill?)))
    (make-modifier-element
     #:type-tag 'weight
     #:caps CAP_PARENT_DATA
     #:props spec
     #:equal-fn equal?
     #:create-fn
     (lambda (p)
       (make-modifier-node
        #:type-tag 'weight
        #:kind-mask CAP_PARENT_DATA
        #:props p
        #:parent-data-fn
        (lambda (node pd)
          (let ((sp (mn-props node)))
            (set-pd-weight! pd (car sp))
            (set-pd-fill?! pd (cdr sp))))))
     #:update-fn
     (lambda (_node _new-p)
       (logior DIRTY_PARENT_DATA DIRTY_LAYOUT DIRTY_DRAW)))))

(define %valid-alignments
  '(top-start top-center top-end
    center-start center center-end
    bottom-start bottom-center bottom-end
    start end stretch stretch-horizontal stretch-vertical
    top bottom left right))

(define (align alignment)
  (unless (memq alignment %valid-alignments)
    (raise-assertion-error 'align (format #f "unknown alignment ~s" alignment)))
  (make-modifier-element
   #:type-tag 'align
   #:caps CAP_PARENT_DATA
   #:props alignment
   #:equal-fn eq?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'align
      #:kind-mask CAP_PARENT_DATA
      #:props p
      #:parent-data-fn
      (lambda (node pd)
        (set-pd-align! pd (mn-props node)))))
   #:update-fn
   (lambda (_node _new-p)
     (logior DIRTY_PARENT_DATA DIRTY_LAYOUT DIRTY_DRAW))))

(define (match-parent-size)
  (make-modifier-element
   #:type-tag 'match-parent-size
   #:caps CAP_PARENT_DATA
   #:props #t
   #:equal-fn eq?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'match-parent-size
      #:kind-mask CAP_PARENT_DATA
      #:props p
      #:parent-data-fn
      (lambda (_node pd)
        (set-pd-match-parent-size?! pd #t))))
   #:update-fn
   (lambda (_node _new-p)
     (logior DIRTY_PARENT_DATA DIRTY_LAYOUT DIRTY_DRAW))))

(define (z-index z)
  (assert-finite-real 'z-index z)
  (make-modifier-element
   #:type-tag 'z-index
   #:caps CAP_PARENT_DATA
   #:props z
   #:equal-fn =
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'z-index
      #:kind-mask CAP_PARENT_DATA
      #:props p
      #:parent-data-fn
      (lambda (node pd)
        (set-pd-z-index! pd (mn-props node)))))
   #:update-fn
   (lambda (_node _new-p)
     (logior DIRTY_PARENT_DATA DIRTY_LAYOUT DIRTY_DRAW))))

(define (parent-data-modifier key val)
  (unless (symbol? key)
    (raise-assertion-error 'parent-data-modifier
                           (format #f "key must be a symbol, got ~s" key)))
  (make-modifier-element
   #:type-tag 'parent-data
   #:caps CAP_PARENT_DATA
   #:props (cons key val)
   #:equal-fn equal?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'parent-data
      #:kind-mask CAP_PARENT_DATA
      #:props p
      #:parent-data-fn
      (lambda (node pd)
        (let ((kv (mn-props node)))
          (set-pd-extras! pd (assq-set! (parent-data-extras pd) (car kv) (cdr kv)))))))
   #:update-fn
   (lambda (_node _new-p)
     (logior DIRTY_PARENT_DATA DIRTY_LAYOUT DIRTY_DRAW))))

;; --- 5.3 Draw Modifiers ---

(define (resolve-style-or-thunk val)
  (let ((st (if (procedure? val) (val) val)))
    (unless (style? st)
      (raise-assertion-error 'resolve-style-or-thunk
                             (format #f "expected packed style fixnum, got ~s" st)))
    st))

(define (assert-safe-width1-glyph who glyph)
  (let ((cp (cond
             ((char? glyph) (char->integer glyph))
             ((and (integer? glyph) (exact? glyph)) glyph)
             (else
              (raise-assertion-error
               who (format #f "expected safe width-1 glyph char/codepoint, got ~s" glyph))))))
    (unless (and (>= cp #x20)
                 (<= cp #x10ffff)
                 (not (and (>= cp #x7f) (<= cp #x9f)))
                 (not (and (>= cp #xd800) (<= cp #xdfff)))
                 (= (gm-unicode-char-width cp) 1))
      (raise-assertion-error
       who (format #f "glyph must be safe width-1 Unicode scalar, got ~s" glyph)))
    cp))

(define* (background style-or-thunk #:key (glyph #\space))
  (unless (or (style? style-or-thunk) (procedure? style-or-thunk))
    (raise-assertion-error 'background
                           (format #f "expected packed style or 0-arg thunk, got ~s" style-or-thunk)))
  (let* ((cp (assert-safe-width1-glyph 'background glyph))
         (spec (cons style-or-thunk cp)))
    (make-modifier-element
     #:type-tag 'background
     #:caps CAP_DRAW
     #:props spec
     #:equal-fn equal?
     #:create-fn
     (lambda (p)
       (make-modifier-node
        #:type-tag 'background
        #:kind-mask CAP_DRAW
        #:props p
        #:draw-fn
        (lambda (node surf x y cw ch inner-w inner-h inner-draw-fn)
          (let* ((sp (mn-props node))
                 (st (resolve-style-or-thunk (car sp)))
                 (gl (cdr sp))
                 (dw (if (>= cw 0) cw inner-w))
                 (dh (if (>= ch 0) ch inner-h)))
            (when (and (> dw 0) (> dh 0))
              (surface-fill-rect! surf x y dw dh gl st))
            (modifier-node-draw-next! node surf x y inner-w inner-h inner-draw-fn)))))
     #:update-fn
     (lambda (_node _new-p) DIRTY_DRAW))))

(define %valid-border-kinds '(single rounded double heavy ascii))

(define* (border #:key
                 (kind 'single)
                 (style %default-style)
                 (title #f)
                 (title-style #f)
                 (draw-order 'after))
  (unless (memq kind %valid-border-kinds)
    (raise-assertion-error 'border (format #f "unknown border kind ~s" kind)))
  (unless (memq draw-order '(before after))
    (raise-assertion-error 'border (format #f "draw-order must be 'before or 'after, got ~s" draw-order)))
  (unless (or (style? style) (procedure? style))
    (raise-assertion-error 'border (format #f "style must be packed style or thunk, got ~s" style)))
  (unless (or (not title) (string? title) (procedure? title))
    (raise-assertion-error 'border (format #f "title must be #f, string, or thunk, got ~s" title)))
  (unless (or (not title-style) (style? title-style) (procedure? title-style))
    (raise-assertion-error 'border (format #f "title-style must be #f, style, or thunk, got ~s" title-style)))
  (let ((spec (vector kind style title title-style draw-order)))
    (make-modifier-element
     #:type-tag 'border
     #:caps CAP_DRAW
     #:props spec
     #:equal-fn equal?
     #:create-fn
     (lambda (p)
       (make-modifier-node
        #:type-tag 'border
        #:kind-mask CAP_DRAW
        #:props p
        #:draw-fn
        (lambda (node surf x y cw ch inner-w inner-h inner-draw-fn)
          (let* ((sv (mn-props node))
                 (k  (vector-ref sv 0))
                 (st (resolve-style-or-thunk (vector-ref sv 1)))
                 (tr (let ((tv (vector-ref sv 2)))
                       (if (procedure? tv) (tv) tv)))
                 (ts (let ((tsv (vector-ref sv 3)))
                       (if tsv (resolve-style-or-thunk tsv) st)))
                 (ord (vector-ref sv 4))
                 (dw (if (>= cw 0) cw inner-w))
                 (dh (if (>= ch 0) ch inner-h)))
            (if (eq? ord 'before)
                (begin
                  (when (and (>= dw 2) (>= dh 2))
                    (surface-draw-box! surf x y dw dh st #:kind k #:title tr #:title-style ts))
                  (modifier-node-draw-next! node surf x y inner-w inner-h inner-draw-fn))
                (begin
                  (modifier-node-draw-next! node surf x y inner-w inner-h inner-draw-fn)
                  (when (and (>= dw 2) (>= dh 2))
                    (surface-draw-box! surf x y dw dh st #:kind k #:title tr #:title-style ts))))))))
     #:update-fn
     (lambda (_node _new-p) DIRTY_DRAW))))

(define (clip-to-bounds)
  (make-modifier-element
   #:type-tag 'clip-to-bounds
   #:caps CAP_DRAW
   #:props #t
   #:equal-fn eq?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'clip-to-bounds
      #:kind-mask CAP_DRAW
      #:props p
      #:draw-fn
      (lambda (node surf x y cw ch inner-w inner-h inner-draw-fn)
        (let ((dw (if (>= cw 0) cw inner-w))
              (dh (if (>= ch 0) ch inner-h)))
          (surface-with-clip!
           surf x y (max 0 dw) (max 0 dh)
           (lambda ()
             (modifier-node-draw-next! node surf x y inner-w inner-h inner-draw-fn)))))))
   #:update-fn
   (lambda (_node _new-p) DIRTY_DRAW)))

(define (draw-behind fn)
  (unless (procedure? fn)
    (raise-assertion-error 'draw-behind (format #f "expected procedure, got ~s" fn)))
  (make-modifier-element
   #:type-tag 'draw-behind
   #:caps CAP_DRAW
   #:props fn
   #:equal-fn eq?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'draw-behind
      #:kind-mask CAP_DRAW
      #:props p
      #:draw-fn
      (lambda (node surf x y cw ch inner-w inner-h inner-draw-fn)
        (let ((dw (if (>= cw 0) cw inner-w))
              (dh (if (>= ch 0) ch inner-h)))
          ((mn-props node) surf x y dw dh)
          (modifier-node-draw-next! node surf x y inner-w inner-h inner-draw-fn)))))
   #:update-fn
   (lambda (_node _new-p) DIRTY_DRAW)))

(define (draw-with-content fn)
  (unless (procedure? fn)
    (raise-assertion-error 'draw-with-content (format #f "expected procedure, got ~s" fn)))
  (make-modifier-element
   #:type-tag 'draw-with-content
   #:caps CAP_DRAW
   #:props fn
   #:equal-fn eq?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'draw-with-content
      #:kind-mask CAP_DRAW
      #:props p
      #:draw-fn
      (lambda (node surf x y cw ch inner-w inner-h inner-draw-fn)
        (let ((dw (if (>= cw 0) cw inner-w))
              (dh (if (>= ch 0) ch inner-h)))
          ((mn-props node)
           surf x y dw dh
           (lambda ()
             (modifier-node-draw-next! node surf x y inner-w inner-h inner-draw-fn)))))))
   #:update-fn
   (lambda (_node _new-p) DIRTY_DRAW)))

;; --- 5.4 Lifecycle, Focus, Key & Semantics Modifiers ---

(define (on-placed callback)
  (unless (procedure? callback)
    (raise-assertion-error 'on-placed (format #f "expected procedure, got ~s" callback)))
  (make-modifier-element
   #:type-tag 'on-placed
   #:caps CAP_PLACED
   #:props callback
   #:equal-fn eq?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'on-placed
      #:kind-mask CAP_PLACED
      #:props p
      #:state (vector 0 0 0 0 #f) ;; #(last-x last-y last-w last-h placed?)
      #:on-detach!
      (lambda (node)
        (vector-set! (mn-state node) 4 #f))
      #:placed-fn
      (lambda (node x y w h)
        (let ((st (mn-state node)))
          (when (or (not (vector-ref st 4))
                    (not (= (vector-ref st 0) x))
                    (not (= (vector-ref st 1) y))
                    (not (= (vector-ref st 2) w))
                    (not (= (vector-ref st 3) h)))
            (vector-set! st 0 x)
            (vector-set! st 1 y)
            (vector-set! st 2 w)
            (vector-set! st 3 h)
            (vector-set! st 4 #t)
            ((mn-props node) x y w h))))))
   #:update-fn
   (lambda (node _new-p)
     (vector-set! (mn-state node) 4 #f)
     DIRTY_LAYOUT)))

(define-hot-record-type <focus-state>
  (%make-focus-state id enabled? focused? on-focus-change)
  focus-state?
  (id              fs-id              set-fs-id!)
  (enabled?        fs-enabled?        set-fs-enabled?!)
  (focused?        fs-focused?        set-fs-focused?!)
  (on-focus-change fs-on-focus-change set-fs-on-focus-change!))

(define (focus-node? n)
  (and (modifier-node? n) (eq? (mn-type-tag n) 'focus-target)))

(define (assert-focus-node who n)
  (unless (focus-node? n)
    (raise-assertion-error who (format #f "expected focus-target <modifier-node>, got ~s" n))))

(define (focus-node-id n)
  (assert-focus-node 'focus-node-id n)
  (fs-id (mn-state n)))

(define (focus-node-enabled? n)
  (assert-focus-node 'focus-node-enabled? n)
  (fs-enabled? (mn-state n)))

(define (focus-node-focused? n)
  (assert-focus-node 'focus-node-focused? n)
  (fs-focused? (mn-state n)))

(define (focus-node-on-focus-change n)
  (assert-focus-node 'focus-node-on-focus-change n)
  (fs-on-focus-change (mn-state n)))

(define (set-focus-node-focused! n val)
  (assert-focus-node 'set-focus-node-focused! n)
  (let* ((st (mn-state n))
         (next (and val #t))
         (prev (fs-focused? st)))
    (unless (eq? prev next)
      (set-fs-focused?! st next)
      (let ((cb (fs-on-focus-change st)))
        (when cb (cb next))))
    next))

(define* (focus-target #:key (id #f) (enabled? #t) (on-focus-change #f))
  (when (and on-focus-change (not (procedure? on-focus-change)))
    (raise-assertion-error 'focus-target
                           (format #f "on-focus-change must be #f or procedure, got ~s" on-focus-change)))
  (let ((spec (vector id (and enabled? #t) on-focus-change)))
    (make-modifier-element
     #:type-tag 'focus-target
     #:caps CAP_FOCUS
     #:props spec
     #:equal-fn equal?
     #:create-fn
     (lambda (p)
       (make-modifier-node
        #:type-tag 'focus-target
        #:kind-mask CAP_FOCUS
        #:props p
        #:state (%make-focus-state (vector-ref p 0) (vector-ref p 1) #f (vector-ref p 2))
        #:on-detach!
        (lambda (node)
          (set-focus-node-focused! node #f))))
     #:update-fn
     (lambda (node new-p)
       (let* ((st (mn-state node))
              (old-cb (fs-on-focus-change st))
              (new-id (vector-ref new-p 0))
              (new-en (vector-ref new-p 1))
              (new-cb (vector-ref new-p 2)))
         (set-fs-id! st new-id)
         (set-fs-enabled?! st new-en)
         (set-fs-on-focus-change! st new-cb)
         (when (and (not new-en) (fs-focused? st))
           (set-fs-focused?! st #f)
           (let ((cb (or new-cb old-cb)))
             (when cb (cb #f))))
         DIRTY_FOCUS)))))

(define (on-key-event handler)
  (unless (procedure? handler)
    (raise-assertion-error 'on-key-event (format #f "expected procedure, got ~s" handler)))
  (make-modifier-element
   #:type-tag 'on-key-event
   #:caps CAP_KEY
   #:props handler
   #:equal-fn eq?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'on-key-event
      #:kind-mask CAP_KEY
      #:props p
      #:key-fn p))
   #:update-fn
   (lambda (node new-p)
     (set-mn-key-fn! node new-p)
     DIRTY_NONE)))

(define (on-preview-key-event handler)
  (unless (procedure? handler)
    (raise-assertion-error 'on-preview-key-event (format #f "expected procedure, got ~s" handler)))
  (make-modifier-element
   #:type-tag 'on-preview-key-event
   #:caps CAP_KEY
   #:props handler
   #:equal-fn eq?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag 'on-preview-key-event
      #:kind-mask CAP_KEY
      #:props p
      #:preview-key-fn p))
   #:update-fn
   (lambda (node new-p)
     (set-mn-preview-key-fn! node new-p)
     DIRTY_NONE)))

(define* (semantics #:key (role #f) (label #f) (state '()))
  (when (and role (not (symbol? role)))
    (raise-assertion-error 'semantics (format #f "role must be #f or symbol, got ~s" role)))
  (when (and label (not (string? label)))
    (raise-assertion-error 'semantics (format #f "label must be #f or string, got ~s" label)))
  (unless (list? state)
    (raise-assertion-error 'semantics (format #f "state must be an alist, got ~s" state)))
  (let ((spec `((role . ,role) (label . ,label) (state . ,state))))
    (make-modifier-element
     #:type-tag 'semantics
     #:caps CAP_SEMANTICS
     #:props spec
     #:equal-fn equal?
     #:create-fn
     (lambda (p)
       (make-modifier-node
        #:type-tag 'semantics
        #:kind-mask CAP_SEMANTICS
        #:props p
        #:semantics-fn (lambda (node) (mn-props node))))
     #:update-fn
     (lambda (_node _new-p) DIRTY_SEMANTICS))))
