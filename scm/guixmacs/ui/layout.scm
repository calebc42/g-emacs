;;; guixmacs --- Single-Pass Layout Engine, SubcomposeLayout Pool & Focus Router (M2C-2)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Jetpack Compose-style single-pass <layout-node> tree (INV-LAY2),
;;; SubcomposeLayout reuse pool (INV-LAY3), built-in measure policies (Box, Row,
;;; Column, SplitPane), %layout-node-applier, <focus-manager>, and two-phase key
;;; routing (on-preview-key-event capture -> on-key-event bubble).
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers (uses call-with-eval-cleanup / with-fluid*)
;;;   - INV-LAY2: Measuring any <layout-node> twice in one pass raises &assertion-failure
;;;   - INV-LAY3: SubcomposeLayout pools deactivated compositions per content-type
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs ui layout)
  #:use-module ((srfi srfi-1) #:select (any every filter))
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs util)
  #:use-module (guixmacs sumtree)
  #:use-module (guixmacs compose snapshot)
  #:use-module (guixmacs compose runtime)
  #:use-module (guixmacs ui design)
  #:use-module (guixmacs tty surface)
  #:use-module (guixmacs tty input)
  #:use-module (guixmacs ui modifier)
  #:re-export (%constraint-mask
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
               unpack-offset-dy)
  #:export (;; Layout node & tree lifecycle
            <phase-scope>
            phase-scope?
            phase-scope-phase
            phase-scope-node
            <layout-node>
            layout-node?
            make-layout-node
            layout-node-id
            layout-node-tag
            set-layout-node-tag!
            layout-node-parent
            layout-node-children
            layout-node-attached?
            layout-node-frame-observer
            layout-node-modifier-chain
            layout-node-subtree-cap-mask
            layout-node-measure-policy
            set-layout-node-measure-policy!
            layout-node-draw-fn
            set-layout-node-draw-fn!
            layout-node-measured?
            layout-node-last-constraints
            layout-node-width
            layout-node-height
            layout-node-inner-width
            layout-node-inner-height
            layout-node-x
            layout-node-y
            layout-node-placed?
            layout-node-layout-dirty?
            layout-node-child-layout-dirty?
            layout-node-draw-dirty?
            layout-node-child-draw-dirty?
            layout-node-subcompose-state
            set-layout-node-modifier!
            layout-node-parent-data
            layout-node-semantics
            layout-node-mark-layout-dirty!
            layout-node-mark-draw-dirty!
            layout-node-attach-subtree!
            layout-node-detach-subtree!
            layout-node-dispose-subtree!
            layout-node-insert-child!
            layout-node-remove-range!
            layout-node-move-children!
            layout-node-clear-children!
            ;; %layout-node-applier implementing %applier-contract
            <layout-applier-state>
            layout-applier-state?
            make-layout-applier-state
            layout-applier-root
            layout-applier-begin-count
            layout-applier-end-count
            %layout-node-applier
            ;; Single-pass measure / place / draw engine (INV-LAY2)
            layout-tree-drain-dirty!
            layout-tree-needs-layout?
            layout-tree-needs-draw?
            measure-layout-node!
            place-layout-node!
            layout-tree-measure!
            layout-tree-draw!
            ;; Built-in single-pass measure policies
            empty-measure-policy
            make-box-measure-policy
            make-flex-measure-policy
            make-split-pane-measure-policy
            ;; SubcomposeLayout state & reuse pool (INV-LAY3)
            <subcompose-state>
            subcompose-state?
            make-subcompose-state
            layout-node-ensure-subcompose-state!
            subcompose-set-parent-locals!
            subcompose-set-max-pool-per-type!
            subcompose-with-pass!
            subcompose-slot!
            subcompose-dispose!
            subcompose-active-count
            subcompose-pool-count
            ;; Focus manager & two-phase key routing
            <focus-manager>
            focus-manager?
            make-focus-manager
            focus-manager-root
            set-focus-manager-root!
            focus-current-node
            focus-current-layout-node
            focus-current-id
            focus-repair!
            request-focus!
            clear-focus!
            focus-next!
            focus-prev!
            dispatch-key-to-layout!
            ;; Invariant verifier
            layout-node-check-invariants!))

;;; ============================================================================
;;; 1. Hot Records, Tree Mutation & %layout-node-applier
;;; ============================================================================

(define-once %next-layout-node-id-box (make-atomic-box 0))
(define-once %next-layout-pass-id-box (make-atomic-box 0))
(define-once %current-layout-pass-id-fluid (make-fluid #f))
(define-once %empty-parent-locals (make-sumtree-map <))
(define %cap-subcompose #x10000000)

(define (next-atomic-id! box)
  (let lp ()
    (let* ((cur (atomic-box-ref box))
           (nxt (+ cur 1)))
      (if (eq? (atomic-box-compare-and-swap! box cur nxt) cur)
          nxt
          (lp)))))

(define (assert-exact-int who val)
  (unless (and (integer? val) (exact? val))
    (raise-assertion-error who (format #f "expected exact integer, got ~s" val))))

(define (assert-nonneg-int who val)
  (unless (and (integer? val) (exact? val) (>= val 0))
    (raise-assertion-error who (format #f "expected non-negative exact integer, got ~s" val))))

(define (assert-finite-real who val)
  (unless (and (real? val) (finite? val))
    (raise-assertion-error who (format #f "expected finite real number, got ~s" val))))

(define-hot-record-type <phase-scope>
  (%make-phase-scope phase node)
  phase-scope?
  (phase phase-scope-phase)
  (node  phase-scope-node))

(define-hot-record-type <layout-node>
  (%make-layout-node id tag parent virtual-host children attached?
                     frame-observer on-invalidate
                     modifier-chain subtree-cap-mask
                     measure-policy draw-fn
                     last-measured-pass-id last-placed-pass-id measured? last-constraints
                     width height inner-width inner-height x y placed?
                     cached-parent-data parent-data-dirty?
                     layout-dirty? child-layout-dirty?
                     draw-dirty? child-draw-dirty?
                     layout-scope draw-scope
                     subcompose-state)
  layout-node?
  (id                    layout-node-id)
  (tag                   layout-node-tag                set-ln-tag!)
  (parent                layout-node-parent             set-ln-parent!)
  (virtual-host          ln-virtual-host                set-ln-virtual-host!)
  (children              layout-node-children           set-ln-children!)
  (attached?             layout-node-attached?          set-ln-attached?!)
  (frame-observer        layout-node-frame-observer     set-ln-frame-observer!)
  (on-invalidate         ln-on-invalidate               set-ln-on-invalidate!)
  (modifier-chain        layout-node-modifier-chain)
  (subtree-cap-mask      layout-node-subtree-cap-mask   set-ln-subtree-cap-mask!)
  (measure-policy        layout-node-measure-policy     set-ln-measure-policy!)
  (draw-fn               layout-node-draw-fn            set-ln-draw-fn!)
  (last-measured-pass-id ln-last-measured-pass-id       set-ln-last-measured-pass-id!)
  (last-placed-pass-id   ln-last-placed-pass-id         set-ln-last-placed-pass-id!)
  (measured?             layout-node-measured?          set-ln-measured?!)
  (last-constraints      layout-node-last-constraints   set-ln-last-constraints!)
  (width                 layout-node-width              set-ln-width!)
  (height                layout-node-height             set-ln-height!)
  (inner-width           layout-node-inner-width        set-ln-inner-width!)
  (inner-height          layout-node-inner-height       set-ln-inner-height!)
  (x                     layout-node-x                  set-ln-x!)
  (y                     layout-node-y                  set-ln-y!)
  (placed?               layout-node-placed?            set-ln-placed?!)
  (cached-parent-data    ln-cached-parent-data          set-ln-cached-parent-data!)
  (parent-data-dirty?    ln-parent-data-dirty?          set-ln-parent-data-dirty?!)
  (layout-dirty?         layout-node-layout-dirty?      set-ln-layout-dirty?!)
  (child-layout-dirty?   layout-node-child-layout-dirty? set-ln-child-layout-dirty?!)
  (draw-dirty?           layout-node-draw-dirty?        set-ln-draw-dirty?!)
  (child-draw-dirty?     layout-node-child-draw-dirty?  set-ln-child-draw-dirty?!)
  (layout-scope          ln-layout-scope                set-ln-layout-scope!)
  (draw-scope            ln-draw-scope                  set-ln-draw-scope!)
  (subcompose-state      layout-node-subcompose-state   set-ln-subcompose-state!))

(define (assert-layout-node who n)
  (unless (layout-node? n)
    (raise-assertion-error who (format #f "expected <layout-node>, got ~s" n))))

(define (empty-measure-policy _node constraints)
  (pack-size (constraints-min-w constraints)
             (constraints-min-h constraints)))

(define* (make-layout-node #:key
                           (tag 'layout)
                           (modifier %empty-modifier)
                           (measure-policy empty-measure-policy)
                           (draw-fn #f)
                           (attached? #f)
                           (frame-observer #f)
                           (on-invalidate! #f))
  (unless (procedure? measure-policy)
    (raise-assertion-error 'make-layout-node "measure-policy must be a procedure"))
  (when (and draw-fn (not (procedure? draw-fn)))
    (raise-assertion-error 'make-layout-node "draw-fn must be #f or procedure"))
  (let* ((id (next-atomic-id! %next-layout-node-id-box))
         (chain (make-modifier-node-chain #f #:attached? (and attached? #t)))
         (node (%make-layout-node id tag #f #f '() (and attached? #t)
                                  frame-observer on-invalidate!
                                  chain 0
                                  measure-policy draw-fn
                                  #f #f #f 0
                                  0 0 0 0 0 0 #f
                                  #f #t
                                  #t #f #t #f
                                  #f #f
                                  #f)))
    ;; Install back-references to `node` now that record exists.
    (set-modifier-chain-owner! chain node)
    (let ((ls (%make-phase-scope 'layout node))
          (ds (%make-phase-scope 'draw node)))
      (set-ln-layout-scope! node ls)
      (set-ln-draw-scope! node ds))
    (reconcile-modifier-chain! chain modifier)
    (set-ln-subtree-cap-mask! node (modifier-chain-aggregate-mask chain))
    node))

(define (in-active-subcompose-pass? node)
  (let ((sc (layout-node-subcompose-state node)))
    (and sc (scs-in-pass? sc))))

(define (layout-node-mark-layout-dirty! node)
  (assert-layout-node 'layout-node-mark-layout-dirty! node)
  (unless (in-active-subcompose-pass? node)
    (set-ln-layout-dirty?! node #t)
    (set-ln-draw-dirty?! node #t)
    (let lp ((cur (layout-node-parent node)) (last node))
      (cond
       ((not cur)
        (let ((inv (ln-on-invalidate last)))
          (when inv (inv 'layout))))
       ((in-active-subcompose-pass? cur) #t)
       (else
        (set-ln-child-layout-dirty?! cur #t)
        (set-ln-child-draw-dirty?! cur #t)
        (lp (layout-node-parent cur) cur)))))
  #t)

(define (layout-node-mark-draw-dirty! node)
  (assert-layout-node 'layout-node-mark-draw-dirty! node)
  (set-ln-draw-dirty?! node #t)
  (let lp ((cur (layout-node-parent node)) (last node))
    (if (not cur)
        (let ((inv (ln-on-invalidate last)))
          (when inv (inv 'draw)))
        (begin
          (set-ln-child-draw-dirty?! cur #t)
          (lp (layout-node-parent cur) cur))))
  #t)

(define (refresh-node-subtree-caps! node)
  (let lp ((cur node))
    (when cur
      (let ((mask (logior (modifier-chain-aggregate-mask (layout-node-modifier-chain cur))
                          (if (layout-node-subcompose-state cur) %cap-subcompose 0))))
        (for-each (lambda (ch)
                    (set! mask (logior mask (layout-node-subtree-cap-mask ch))))
                  (layout-node-children cur))
        (unless (= mask (layout-node-subtree-cap-mask cur))
          (set-ln-subtree-cap-mask! cur mask)
          (lp (layout-node-parent cur)))))))

(define (set-layout-node-tag! node tag)
  (assert-layout-node 'set-layout-node-tag! node)
  (set-ln-tag! node tag)
  node)

(define (set-layout-node-modifier! node mod)
  (assert-layout-node 'set-layout-node-modifier! node)
  (let ((dirty (reconcile-modifier-chain! (layout-node-modifier-chain node) mod)))
    (refresh-node-subtree-caps! node)
    (when (not (= (logand dirty DIRTY_PARENT_DATA) 0))
      (set-ln-parent-data-dirty?! node #t)
      (layout-node-mark-layout-dirty! (or (layout-node-parent node) node)))
    (when (not (= (logand dirty DIRTY_LAYOUT) 0))
      (layout-node-mark-layout-dirty! node))
    (when (not (= (logand dirty DIRTY_DRAW) 0))
      (layout-node-mark-draw-dirty! node))
    node))

(define (set-layout-node-measure-policy! node policy)
  (assert-layout-node 'set-layout-node-measure-policy! node)
  (unless (procedure? policy)
    (raise-assertion-error 'set-layout-node-measure-policy!
                           "measure-policy must be a procedure"))
  (unless (eq? (layout-node-measure-policy node) policy)
    (set-ln-measure-policy! node policy)
    (layout-node-mark-layout-dirty! node))
  node)

(define (set-layout-node-draw-fn! node fn)
  (assert-layout-node 'set-layout-node-draw-fn! node)
  (when (and fn (not (procedure? fn)))
    (raise-assertion-error 'set-layout-node-draw-fn!
                           "draw-fn must be #f or procedure"))
  (unless (eq? (layout-node-draw-fn node) fn)
    (set-ln-draw-fn! node fn)
    (layout-node-mark-draw-dirty! node))
  node)

(define (layout-node-parent-data node)
  (assert-layout-node 'layout-node-parent-data node)
  (when (ln-parent-data-dirty? node)
    (set-ln-cached-parent-data!
     node (modifier-chain-parent-data (layout-node-modifier-chain node)))
    (set-ln-parent-data-dirty?! node #f))
  (ln-cached-parent-data node))

(define (layout-node-semantics node)
  (assert-layout-node 'layout-node-semantics node)
  (modifier-chain-semantics (layout-node-modifier-chain node)))

(define (layout-node-attach-subtree! node fobs on-inv!)
  (assert-layout-node 'layout-node-attach-subtree! node)
  (set-ln-attached?! node #t)
  (set-ln-frame-observer! node fobs)
  (set-ln-on-invalidate! node on-inv!)
  (modifier-chain-attach! (layout-node-modifier-chain node))
  (let* ((sc (layout-node-subcompose-state node))
         (mask (logior (modifier-chain-aggregate-mask (layout-node-modifier-chain node))
                       (if sc %cap-subcompose 0))))
    (if sc
        (begin
          (for-each
           (lambda (e)
             (let ((sr (sce-sub-root e))
                   (sfobs (composition-frame-observer (sce-composition e))))
               (layout-node-attach-subtree! sr sfobs #f)
               (for-each (lambda (ch) (set-ln-parent! ch node))
                         (layout-node-children sr))))
           (scs-active-entries sc))
          (for-each (lambda (ch)
                      (set! mask (logior mask (layout-node-subtree-cap-mask ch))))
                    (layout-node-children node)))
        (for-each (lambda (ch)
                    (layout-node-attach-subtree! ch fobs on-inv!)
                    (set! mask (logior mask (layout-node-subtree-cap-mask ch))))
                  (layout-node-children node)))
    (set-ln-subtree-cap-mask! node mask))
  #t)

(define* (layout-node-detach-subtree! node #:key (clear-observers? #t) (dispose-subcompose? #f))
  (assert-layout-node 'layout-node-detach-subtree! node)
  (let ((sc (layout-node-subcompose-state node)))
    (if sc
        (if dispose-subcompose?
            (subcompose-dispose! sc)
            (subcompose-deactivate-all! sc))
        (for-each (lambda (ch)
                    (layout-node-detach-subtree! ch
                                                 #:clear-observers? clear-observers?
                                                 #:dispose-subcompose? dispose-subcompose?))
                  (reverse (layout-node-children node)))))
  (when clear-observers?
    (let ((fobs (layout-node-frame-observer node)))
      (when fobs
        (frame-observer-clear-scope! fobs (ln-layout-scope node) 'layout)
        (frame-observer-clear-scope! fobs (ln-draw-scope node) 'draw))))
  (modifier-chain-detach! (layout-node-modifier-chain node))
  (set-ln-attached?! node #f)
  (set-ln-placed?! node #f)
  #t)

(define (layout-node-dispose-subtree! node)
  (assert-layout-node 'layout-node-dispose-subtree! node)
  (layout-node-detach-subtree! node #:clear-observers? #t #:dispose-subcompose? #t)
  (let ((sc (layout-node-subcompose-state node)))
    (unless sc
      (for-each (lambda (ch)
                  (layout-node-dispose-subtree! ch)
                  (set-ln-parent! ch #f))
                (reverse (layout-node-children node)))))
  (modifier-chain-reset! (layout-node-modifier-chain node))
  (set-ln-children! node '())
  (set-ln-parent! node #f)
  (set-ln-frame-observer! node #f)
  (set-ln-on-invalidate! node #f)
  (set-ln-subtree-cap-mask! node 0)
  (set-ln-measured?! node #f)
  (set-ln-placed?! node #f)
  #t)

(define (list-insert-at xs index val)
  (let ((len (length xs)))
    (unless (and (integer? index) (exact? index) (>= index 0) (<= index len))
      (raise-assertion-error 'layout-node-insert-child!
                             (format #f "index ~s out of range [0, ~a]" index len)))
    (let loop ((rest xs) (i 0) (acc '()))
      (if (= i index)
          (append (reverse acc) (cons val rest))
          (loop (cdr rest) (+ i 1) (cons (car rest) acc))))))

(define (list-split-remove-range xs index count)
  (let ((len (length xs)))
    (unless (and (integer? index) (exact? index)
                 (integer? count) (exact? count)
                 (>= index 0) (>= count 0) (<= (+ index count) len))
      (raise-assertion-error 'layout-node-remove-range!
                             (format #f "remove range [~a, +~a) out of bounds (len=~a)"
                                     index count len)))
    (let loop ((rest xs) (i 0) (kept '()) (removed '()))
      (cond
       ((null? rest) (values (reverse kept) (reverse removed)))
       ((and (>= i index) (< i (+ index count)))
        (loop (cdr rest) (+ i 1) kept (cons (car rest) removed)))
       (else
        (loop (cdr rest) (+ i 1) (cons (car rest) kept) removed))))))

(define (list-move-symmetric xs from to count)
  (let* ((len (length xs))
         (max-pos (- len count)))
    (unless (and (integer? count) (exact? count) (>= count 0) (<= count len)
                 (integer? from) (exact? from) (>= from 0) (<= from max-pos)
                 (integer? to) (exact? to) (>= to 0) (<= to max-pos))
      (raise-assertion-error 'layout-node-move-children!
                             (format #f "move (from=~a to=~a count=~a) out of bounds (len=~a)"
                                     from to count len)))
    (if (or (= count 0) (= from to))
        xs
        (let split ((rest xs) (i 0) (taken '()) (kept '()))
          (cond
           ((null? rest)
            (let ((moved (reverse taken))
                  (rem (reverse kept)))
              (let splice ((r rem) (j 0) (acc '()))
                (if (= j to)
                    (append (reverse acc) moved r)
                    (splice (cdr r) (+ j 1) (cons (car r) acc))))))
           ((and (>= i from) (< i (+ from count)))
            (split (cdr rest) (+ i 1) (cons (car rest) taken) kept))
           (else
            (split (cdr rest) (+ i 1) taken (cons (car rest) kept))))))))

(define (layout-node-insert-child! parent index child)
  (assert-layout-node 'layout-node-insert-child! parent)
  (assert-layout-node 'layout-node-insert-child! child)
  (let ((owner-parent (or (ln-virtual-host parent) parent)))
    (set-ln-parent! child owner-parent)
    (set-ln-children! parent (list-insert-at (layout-node-children parent) index child))
    (when (layout-node-attached? parent)
      (layout-node-attach-subtree! child
                                   (layout-node-frame-observer parent)
                                   (ln-on-invalidate parent)))
    (refresh-node-subtree-caps! owner-parent)
    (layout-node-mark-layout-dirty! owner-parent)
    child))

(define (layout-node-remove-range! parent index count)
  (assert-layout-node 'layout-node-remove-range! parent)
  (let ((owner-parent (or (ln-virtual-host parent) parent)))
    (call-with-values
      (lambda () (list-split-remove-range (layout-node-children parent) index count))
      (lambda (kept removed)
        (set-ln-children! parent kept)
        (for-each layout-node-dispose-subtree! removed)
        (refresh-node-subtree-caps! owner-parent)
        (layout-node-mark-layout-dirty! owner-parent)
        #t))))

(define (layout-node-move-children! parent from to count)
  (assert-layout-node 'layout-node-move-children! parent)
  (let ((owner-parent (or (ln-virtual-host parent) parent)))
    (set-ln-children! parent (list-move-symmetric (layout-node-children parent) from to count))
    (layout-node-mark-layout-dirty! owner-parent)
    #t))

(define (layout-node-clear-children! parent)
  (assert-layout-node 'layout-node-clear-children! parent)
  (let ((old (layout-node-children parent))
        (owner-parent (or (ln-virtual-host parent) parent)))
    (set-ln-children! parent '())
    (for-each layout-node-dispose-subtree! old)
    (refresh-node-subtree-caps! owner-parent)
    (layout-node-mark-layout-dirty! owner-parent)
    #t))

;; --- %layout-node-applier implementing %applier-contract ---

(define-hot-record-type <layout-applier-state>
  (%make-layout-applier-state root stack begin-count end-count)
  layout-applier-state?
  (root        las-root)
  (stack       las-stack       set-las-stack!)
  (begin-count las-begin-count set-las-begin-count!)
  (end-count   las-end-count   set-las-end-count!))

(define* (make-layout-applier-state
          #:optional (root (make-layout-node #:tag 'root
                                             #:measure-policy (make-box-measure-policy)
                                             #:attached? #t)))
  (assert-layout-node 'make-layout-applier-state root)
  (%make-layout-applier-state root (list root) 0 0))

(define (layout-applier-root st)        (las-root st))
(define (layout-applier-begin-count st) (las-begin-count st))
(define (layout-applier-end-count st)   (las-end-count st))

(define-implementation %layout-node-applier %applier-contract
  ((current-node state)
    (car (las-stack state)))
  ((down! state node)
    (set-las-stack! state (cons node (las-stack state)))
    node)
  ((up! state)
    (let ((st (las-stack state)))
      (when (null? (cdr st))
        (raise-assertion-error 'layout-node-applier-up! "cannot ascend past root node"))
      (set-las-stack! state (cdr st))
      (car (cdr st))))
  ((insert-top-down! _state _index _node)
    #t)
  ((insert-bottom-up! state index node)
    (layout-node-insert-child! (car (las-stack state)) index node))
  ((remove! state index count)
    (layout-node-remove-range! (car (las-stack state)) index count))
  ((move! state from to count)
    (layout-node-move-children! (car (las-stack state)) from to count))
  ((clear! state)
    (layout-node-clear-children! (las-root state))
    (set-las-stack! state (list (las-root state)))
    #t)
  ((on-begin-changes! state)
    (set-las-begin-count! state (+ (las-begin-count state) 1))
    #t)
  ((on-end-changes! state)
    (set-las-end-count! state (+ (las-end-count state) 1))
    #t))

;;; ============================================================================
;;; 2. Single-Pass Measure, Place & Draw Engine (INV-LAY2)
;;; ============================================================================

(define (drain-fobs-into-nodes! fobs)
  (when fobs
    (when (frame-observer-phase-dirty? fobs 'layout)
      (for-each (lambda (sc)
                  (when (and (phase-scope? sc)
                             (layout-node-attached? (phase-scope-node sc)))
                    (layout-node-mark-layout-dirty! (phase-scope-node sc))))
                (frame-observer-drain-layout! fobs)))
    (when (frame-observer-phase-dirty? fobs 'draw)
      (for-each (lambda (sc)
                  (when (and (phase-scope? sc)
                             (layout-node-attached? (phase-scope-node sc)))
                    (layout-node-mark-draw-dirty! (phase-scope-node sc))))
                (frame-observer-drain-draw! fobs)))))

(define (propagate-child-layout-dirty! node)
  (let lp ((cur (layout-node-parent node)) (last node))
    (if (not cur)
        (let ((inv (ln-on-invalidate last)))
          (when inv (inv 'layout)))
        (begin
          (set-ln-child-layout-dirty?! cur #t)
          (set-ln-child-draw-dirty?! cur #t)
          (lp (layout-node-parent cur) cur)))))

(define (propagate-child-draw-dirty! node)
  (let lp ((cur (layout-node-parent node)) (last node))
    (if (not cur)
        (let ((inv (ln-on-invalidate last)))
          (when inv (inv 'draw)))
        (begin
          (set-ln-child-draw-dirty?! cur #t)
          (lp (layout-node-parent cur) cur)))))

(define (drain-active-subcompose-observers! node)
  (when (not (= (logand (layout-node-subtree-cap-mask node) %cap-subcompose) 0))
    (let ((sc (layout-node-subcompose-state node)))
      (when sc
        (let lp ((es (scs-active-entries sc)))
          (unless (null? es)
            (let* ((entry (car es))
                   (comp (sce-composition entry))
                   (sfobs (composition-frame-observer comp)))
              (drain-fobs-into-nodes! sfobs)
              (when (or (composition-peek-pending-work? comp)
                        (frame-observer-phase-dirty? sfobs 'recompose))
                (layout-node-mark-layout-dirty! node)))
            (lp (cdr es))))))
    (let klp ((ks (layout-node-children node)))
      (unless (null? ks)
        (drain-active-subcompose-observers! (car ks))
        (klp (cdr ks))))))

(define (layout-tree-drain-dirty! root)
  (assert-layout-node 'layout-tree-drain-dirty! root)
  (when (snapshot-has-pending-changes? (global-snapshot))
    (snapshot-send-apply-notifications!))
  (drain-fobs-into-nodes! (layout-node-frame-observer root))
  (drain-active-subcompose-observers! root)
  #t)

(define (layout-tree-needs-layout? root)
  (assert-layout-node 'layout-tree-needs-layout! root)
  (layout-tree-drain-dirty! root)
  (or (not (layout-node-measured? root))
      (layout-node-layout-dirty? root)
      (layout-node-child-layout-dirty? root)))

(define (layout-tree-needs-draw? root)
  (assert-layout-node 'layout-tree-needs-draw! root)
  (layout-tree-drain-dirty! root)
  (or (layout-node-draw-dirty? root)
      (layout-node-child-draw-dirty? root)))

(define (place-layout-node! node x y)
  (assert-layout-node 'place-layout-node! node)
  (assert-exact-int 'place-layout-node! x)
  (assert-exact-int 'place-layout-node! y)
  (let ((pass-id (fluid-ref %current-layout-pass-id-fluid)))
    (when pass-id
      (set-ln-last-placed-pass-id! node pass-id)))
  (when (or (not (layout-node-placed? node))
            (not (= (layout-node-x node) x))
            (not (= (layout-node-y node) y)))
    (set-ln-x! node x)
    (set-ln-y! node y)
    (set-ln-placed?! node #t)
    (layout-node-mark-draw-dirty! node))
  node)

(define (modifier-chain-total-dx chain)
  (let lp ((n (modifier-chain-head chain)) (dx 0))
    (if (not n) dx (lp (mn-next n) (+ dx (mn-coord-dx n))))))

(define (modifier-chain-total-dy chain)
  (let lp ((n (modifier-chain-head chain)) (dy 0))
    (if (not n) dy (lp (mn-next n) (+ dy (mn-coord-dy n))))))

(define (placed-children-have-layout-dirty? kids)
  (let lp ((xs kids))
    (cond
     ((null? xs) #f)
     ((let ((ch (car xs)))
        (and (layout-node-placed? ch)
             (or (layout-node-layout-dirty? ch)
                 (layout-node-child-layout-dirty? ch))))
      #t)
     (else (lp (cdr xs))))))

(define (unplace-layout-subtree! sub owner-to-dirty)
  (let ((had-placed? (layout-node-placed? sub)))
    (define (clear-rec! n)
      (let ((fobs (layout-node-frame-observer n)))
        (when (and fobs (or (layout-node-placed? n) (layout-node-draw-dirty? n)))
          (frame-observer-clear-scope! fobs (ln-draw-scope n) 'draw)))
      (set-ln-placed?! n #f)
      (set-ln-draw-dirty?! n #f)
      (set-ln-child-draw-dirty?! n #f)
      (for-each clear-rec! (layout-node-children n)))
    (when (or had-placed?
              (layout-node-draw-dirty? sub)
              (layout-node-child-draw-dirty? sub))
      (clear-rec! sub))
    (when had-placed?
      (layout-node-mark-draw-dirty! owner-to-dirty))))

(define (placed-children-have-draw-dirty? kids)
  (let lp ((xs kids))
    (cond
     ((null? xs) #f)
     ((let ((ch (car xs)))
        (and (layout-node-placed? ch)
             (or (layout-node-draw-dirty? ch)
                 (layout-node-child-draw-dirty? ch))))
      #t)
     (else (lp (cdr xs))))))

(define (subcompose-has-pending-layout? sc)
  (let lp ((es (scs-active-entries sc)))
    (cond
     ((null? es) #f)
     ((let* ((cp (sce-composition (car es)))
             (sf (composition-frame-observer cp)))
        (or (composition-peek-pending-work? cp)
            (frame-observer-phase-dirty? sf 'recompose)
            (frame-observer-phase-dirty? sf 'layout)))
      #t)
     (else (lp (cdr es))))))

(define (subcompose-has-pending-draw? sc)
  (let lp ((es (scs-active-entries sc)))
    (cond
     ((null? es) #f)
     ((frame-observer-phase-dirty? (composition-frame-observer (sce-composition (car es))) 'draw)
      #t)
     (else (lp (cdr es))))))

(define (measure-layout-node! node constraints)
  (assert-layout-node 'measure-layout-node! node)
  (unless (constraints? constraints)
    (raise-assertion-error 'measure-layout-node!
                           (format #f "expected packed SizeConstraint, got ~s" constraints)))
  (let ((pass-id (fluid-ref %current-layout-pass-id-fluid)))
    (unless pass-id
      (raise-assertion-error 'measure-layout-node!
                             "measure-layout-node! called outside active layout-tree-measure! pass"))
    ;; INV-LAY2: Strictly forbid measuring the same <layout-node> twice in one pass!
    (when (eqv? (ln-last-measured-pass-id node) pass-id)
      (raise-assertion-error 'measure-layout-node!
                             (format #f "INV-LAY2: <layout-node ~s #~a> measured more than once in pass ~a"
                                     (layout-node-tag node) (layout-node-id node) pass-id)))
    (set-ln-last-measured-pass-id! node pass-id)
    ;; Measure Cache fast path.
    (if (and (layout-node-measured? node)
             (not (layout-node-layout-dirty? node))
             (not (layout-node-child-layout-dirty? node))
             (= (layout-node-last-constraints node) constraints))
        (pack-size (layout-node-width node) (layout-node-height node))
        (let* ((fobs (layout-node-frame-observer node))
               (parent (layout-node-parent node))
               (pfobs (and parent (layout-node-frame-observer parent)))
               (chain (layout-node-modifier-chain node))
               (sc (layout-node-subcompose-state node))
               (old-w (layout-node-width node))
               (old-h (layout-node-height node))
               (old-iw (layout-node-inner-width node))
               (old-ih (layout-node-inner-height node))
               (old-dx (modifier-chain-total-dx chain))
               (old-dy (modifier-chain-total-dy chain))
               (was-measured? (layout-node-measured? node))
               (was-ld? (layout-node-layout-dirty? node))
               (was-cld? (layout-node-child-layout-dirty? node))
               (measure-ok? #f))
          (set-ln-layout-dirty?! node #f)
          (set-ln-child-layout-dirty?! node #f)
          (let* ((run-measure
                  (lambda ()
                    (modifier-chain-measure!
                     chain constraints
                     (lambda (ic)
                       (let* ((raw-ps (if sc
                                          (subcompose-with-pass!
                                           sc
                                           (lambda ()
                                             ((layout-node-measure-policy node) node ic)))
                                          ((layout-node-measure-policy node) node ic)))
                              (iw (constrain-width ic (unpack-size-w raw-ps)))
                              (ih (constrain-height ic (unpack-size-h raw-ps))))
                         (set-ln-inner-width! node iw)
                         (set-ln-inner-height! node ih)
                         (pack-size iw ih))))))
                 (observe-run
                  (lambda ()
                    (if fobs
                        (frame-observer-observe-layout! fobs (ln-layout-scope node) run-measure)
                        (run-measure))))
                 (outer-ps
                  (call-with-eval-cleanup
                    (lambda ()
                      (unless measure-ok?
                        (when was-ld? (set-ln-layout-dirty?! node #t))
                        (when was-cld? (set-ln-child-layout-dirty?! node #t))))
                    (lambda ()
                      (let ((res (if (and pfobs (not (eq? pfobs fobs)))
                                     (frame-observer-without-observation pfobs observe-run)
                                     (observe-run))))
                        (set! measure-ok? #t)
                        res))))
                 (ow (unpack-size-w outer-ps))
                 (oh (unpack-size-h outer-ps))
                 (iw (layout-node-inner-width node))
                 (ih (layout-node-inner-height node))
                 (new-dx (modifier-chain-total-dx chain))
                 (new-dy (modifier-chain-total-dy chain)))
            (set-ln-width! node ow)
            (set-ln-height! node oh)
            (set-ln-last-constraints! node constraints)
            (set-ln-measured?! node #t)
            (for-each
             (lambda (ch)
               (unless (eqv? (ln-last-placed-pass-id ch) pass-id)
                 (unplace-layout-subtree! ch node)))
             (layout-node-children node))
            (when (placed-children-have-layout-dirty? (layout-node-children node))
              (set-ln-child-layout-dirty?! node #t))
            (when (and sc (subcompose-has-pending-layout? sc))
              (set-ln-layout-dirty?! node #t))
            (when (or (layout-node-layout-dirty? node)
                      (layout-node-child-layout-dirty? node))
              (propagate-child-layout-dirty! node))
            (when (or (not was-measured?)
                      (not (= ow old-w))
                      (not (= oh old-h))
                      (not (= iw old-iw))
                      (not (= ih old-ih))
                      (not (= new-dx old-dx))
                      (not (= new-dy old-dy)))
              (layout-node-mark-draw-dirty! node))
            (pack-size ow oh))))))

(define (modifier-chain-total-offset chain)
  (let lp ((n (modifier-chain-head chain)) (dx 0) (dy 0))
    (if (not n)
        (values dx dy)
        (lp (mn-next n) (+ dx (mn-coord-dx n)) (+ dy (mn-coord-dy n))))))

(define (notify-layout-tree-placed! node abs-x abs-y)
  (let ((chain (layout-node-modifier-chain node)))
    (modifier-chain-notify-placed! chain abs-x abs-y
                                   (layout-node-inner-width node)
                                   (layout-node-inner-height node))
    (call-with-values
      (lambda () (modifier-chain-total-offset chain))
      (lambda (dx dy)
        (let ((cx (+ abs-x dx))
              (cy (+ abs-y dy)))
          (for-each (lambda (ch)
                      (when (layout-node-placed? ch)
                        (notify-layout-tree-placed! ch
                                                    (+ cx (layout-node-x ch))
                                                    (+ cy (layout-node-y ch)))))
                    (layout-node-children node)))))))

(define (layout-tree-measure! root constraints)
  (assert-layout-node 'layout-tree-measure! root)
  (unless (constraints? constraints)
    (raise-assertion-error 'layout-tree-measure!
                           (format #f "expected packed SizeConstraint, got ~s" constraints)))
  (layout-tree-drain-dirty! root)
  ;; Zero-allocation clean-frame fast path!
  (if (and (layout-node-measured? root)
           (not (layout-node-layout-dirty? root))
           (not (layout-node-child-layout-dirty? root))
           (= (layout-node-last-constraints root) constraints))
      (pack-size (layout-node-width root) (layout-node-height root))
      (let* ((pass-id (next-atomic-id! %next-layout-pass-id-box))
             (ps (with-fluid* %current-layout-pass-id-fluid pass-id
                   (lambda ()
                     (let ((res (measure-layout-node! root constraints)))
                       (place-layout-node! root 0 0)
                       res)))))
        (notify-layout-tree-placed! root 0 0)
        ps)))

(define (child-z-index ch)
  (let ((pd (layout-node-parent-data ch)))
    (if pd (parent-data-z-index pd) 0)))

(define (children-have-nonzero-z? kids)
  (let lp ((xs kids))
    (cond
     ((null? xs) #f)
     ((not (= (child-z-index (car xs)) 0)) #t)
     (else (lp (cdr xs))))))

(define (draw-children-z-ordered! kids surf cx cy)
  (if (not (children-have-nonzero-z? kids))
      (for-each (lambda (ch)
                  (when (layout-node-placed? ch)
                    (draw-layout-node! ch surf (+ cx (layout-node-x ch)) (+ cy (layout-node-y ch)))))
                kids)
      (let* ((indexed
              (let lp ((xs kids) (i 0) (acc '()))
                (if (null? xs)
                    (reverse acc)
                    (let ((ch (car xs)))
                      (lp (cdr xs) (+ i 1)
                          (if (layout-node-placed? ch)
                              (cons (vector (child-z-index ch) i ch) acc)
                              acc))))))
             (sorted
              (sort indexed
                    (lambda (a b)
                      (let ((za (vector-ref a 0))
                            (zb (vector-ref b 0)))
                        (if (= za zb)
                            (< (vector-ref a 1) (vector-ref b 1))
                            (< za zb)))))))
        (for-each (lambda (v)
                    (let ((ch (vector-ref v 2)))
                      (draw-layout-node! ch surf (+ cx (layout-node-x ch)) (+ cy (layout-node-y ch)))))
                  sorted))))

(define (draw-layout-node! node surf abs-x abs-y)
  (let* ((fobs (layout-node-frame-observer node))
         (parent (layout-node-parent node))
         (pfobs (and parent (layout-node-frame-observer parent)))
         (chain (layout-node-modifier-chain node))
         (sc (layout-node-subcompose-state node))
         (iw (layout-node-inner-width node))
         (ih (layout-node-inner-height node))
         (dfn (layout-node-draw-fn node))
         (kids (layout-node-children node))
         (was-dd? (layout-node-draw-dirty? node))
         (was-cdd? (layout-node-child-draw-dirty? node))
         (draw-ok? #f)
         (draw-body
          (lambda ()
            (modifier-chain-draw!
             chain surf abs-x abs-y iw ih
             (lambda (s cx cy w h)
               (when dfn
                 (dfn node s cx cy w h))
               (draw-children-z-ordered! kids s cx cy)))))
         (observe-draw
          (lambda ()
            (if fobs
                (frame-observer-observe-draw! fobs (ln-draw-scope node) draw-body)
                (draw-body)))))
    (set-ln-draw-dirty?! node #f)
    (set-ln-child-draw-dirty?! node #f)
    (call-with-eval-cleanup
      (lambda ()
        (unless draw-ok?
          (when was-dd? (set-ln-draw-dirty?! node #t))
          (when was-cdd? (set-ln-child-draw-dirty?! node #t))))
      (lambda ()
        (if (and pfobs (not (eq? pfobs fobs)))
            (frame-observer-without-observation pfobs observe-draw)
            (observe-draw))
        (set! draw-ok? #t)))
    (when (placed-children-have-draw-dirty? kids)
      (set-ln-child-draw-dirty?! node #t))
    (when (and sc (subcompose-has-pending-draw? sc))
      (set-ln-draw-dirty?! node #t))
    (when (or (layout-node-draw-dirty? node)
              (layout-node-child-draw-dirty? node))
      (propagate-child-draw-dirty! node))))

(define* (layout-tree-draw! root surf #:key (origin-x 0) (origin-y 0) (clear? #t))
  (assert-layout-node 'layout-tree-draw! root)
  (unless (text-surface? surf)
    (raise-assertion-error 'layout-tree-draw!
                           (format #f "expected <text-surface>, got ~s" surf)))
  (assert-exact-int 'layout-tree-draw! origin-x)
  (assert-exact-int 'layout-tree-draw! origin-y)
  (layout-tree-drain-dirty! root)
  (when clear?
    (surface-clear! surf))
  (if (layout-node-placed? root)
      (draw-layout-node! root surf origin-x origin-y)
      (when clear?
        (set-ln-draw-dirty?! root #f)
        (set-ln-child-draw-dirty?! root #f)))
  #t)

;;; ============================================================================
;;; 3. Built-In Single-Pass Measure Policies (Box, Flex Row/Column, SplitPane)
;;; ============================================================================

(define (align-offset align-sym container-size child-size)
  (let ((diff (max 0 (- container-size child-size))))
    (case align-sym
      ((start left top) 0)
      ((center)         (quotient diff 2))
      ((end right bottom) diff)
      (else 0))))

(define (box-align->xy align-sym box-w box-h cw ch)
  (let ((dx (max 0 (- box-w cw)))
        (dy (max 0 (- box-h ch))))
    (case align-sym
      ((top-start left top)    (values 0 0))
      ((top-center)            (values (quotient dx 2) 0))
      ((top-end right)         (values dx 0))
      ((center-start start)    (values 0 (quotient dy 2)))
      ((center)                (values (quotient dx 2) (quotient dy 2)))
      ((center-end end)        (values dx (quotient dy 2)))
      ((bottom-start bottom)   (values 0 dy))
      ((bottom-center)         (values (quotient dx 2) dy))
      ((bottom-end)            (values dx dy))
      (else                    (values 0 0)))))

(define* (make-box-measure-policy #:key (alignment 'top-start) (propagate-min-constraints? #f))
  (lambda (node constraints)
    (let* ((kids (layout-node-children node))
           (mnw (constraints-min-w constraints))
           (mxw (constraints-max-w constraints))
           (mnh (constraints-min-h constraints))
           (mxh (constraints-max-h constraints))
           (base-c (if propagate-min-constraints?
                       constraints
                       (make-constraints #:min-w 0 #:max-w mxw #:min-h 0 #:max-h mxh)))
           (box-w mnw)
           (box-h mnh)
           (matched '())
           (non-matched '()))
      ;; Stage 1: measure non-match-parent-size children once.
      (for-each
       (lambda (ch)
         (let* ((pd (layout-node-parent-data ch))
                (mps? (and pd (parent-data-match-parent-size? pd))))
           (if mps?
               (set! matched (cons ch matched))
               (let* ((ps (measure-layout-node! ch base-c))
                      (cw (unpack-size-w ps))
                      (chh (unpack-size-h ps)))
                 (when (> cw box-w) (set! box-w cw))
                 (when (> chh box-h) (set! box-h chh))
                 (set! non-matched (cons (vector ch cw chh pd) non-matched))))))
       kids)
      (set! box-w (constrain-width constraints box-w))
      (set! box-h (constrain-height constraints box-h))
      ;; Stage 2: measure match-parent-size children once at tight box size.
      (let ((tight (tight-constraints box-w box-h)))
        (for-each
         (lambda (ch)
           (measure-layout-node! ch tight)
           (place-layout-node! ch 0 0))
         matched))
      ;; Place Stage-1 children using per-child align or Box default.
      (for-each
       (lambda (v)
         (let* ((ch (vector-ref v 0))
                (cw (vector-ref v 1))
                (chh (vector-ref v 2))
                (pd (vector-ref v 3))
                (al (or (and pd (parent-data-align pd)) alignment)))
           (call-with-values
             (lambda () (box-align->xy al box-w box-h cw chh))
             (lambda (px py)
               (place-layout-node! ch px py)))))
       non-matched)
      (pack-size box-w box-h))))

(define (flex-cross-align-sym pd default-cross horiz?)
  (let ((a (and pd (parent-data-align pd))))
    (cond
     ((not a) default-cross)
     ((eq? a 'stretch) 'stretch)
     ((eq? a 'stretch-vertical)   (if horiz? 'stretch default-cross))
     ((eq? a 'stretch-horizontal) (if horiz? default-cross 'stretch))
     ((eq? a 'center) 'center)
     ((eq? a 'end) 'end)
     ((eq? a 'start) 'start)
     (horiz? (case a ((top) 'start) ((bottom) 'end) (else default-cross)))
     (else   (case a ((left) 'start) ((right) 'end) (else default-cross))))))

(define (distribute-weights rem-main weight-vec)
  ;; Exact integer proportional distribution with largest-remainder tie-broken by index.
  ;; Normalize by max-w first so extreme finite weights (e.g. 1e308) never overflow IEEE-754.
  (let* ((n (vector-length weight-vec))
         (shares (make-vector n 0))
         (max-w 0.0))
    (do ((i 0 (+ i 1))) ((>= i n))
      (let ((wi (vector-ref weight-vec i)))
        (when (> wi max-w) (set! max-w wi))))
    (if (or (<= rem-main 0) (<= max-w 0.0))
        shares
        (let ((norm-vec (make-vector n 0.0))
              (sum-nw 0.0)
              (used 0)
              (rems '()))
          (do ((i 0 (+ i 1))) ((>= i n))
            (let ((nw (/ (vector-ref weight-vec i) max-w)))
              (vector-set! norm-vec i nw)
              (set! sum-nw (+ sum-nw nw))))
          (do ((i 0 (+ i 1))) ((>= i n))
            (let* ((exact-q (/ (* rem-main (vector-ref norm-vec i)) sum-nw))
                   (fl (inexact->exact (floor exact-q)))
                   (fr (- exact-q fl)))
              (vector-set! shares i fl)
              (set! used (+ used fl))
              (set! rems (cons (vector fr i) rems))))
          (let* ((left (- rem-main used))
                 (sorted (sort rems
                               (lambda (a b)
                                 (let ((fa (vector-ref a 0))
                                       (fb (vector-ref b 0)))
                                   (if (= fa fb)
                                       (< (vector-ref a 1) (vector-ref b 1))
                                       (> fa fb)))))))
            (let lp ((rs sorted) (k left))
              (when (and (> k 0) (pair? rs))
                (let ((idx (vector-ref (car rs) 1)))
                  (vector-set! shares idx (+ (vector-ref shares idx) 1))
                  (lp (cdr rs) (- k 1))))))
          shares))))

(define (compute-flex-positions n arrangement total-main child-mains spacing)
  (let ((positions (make-vector n 0)))
    (when (> n 0)
      (let* ((sum-kids (let lp ((i 0) (acc 0))
                         (if (>= i n) acc (lp (+ i 1) (+ acc (vector-ref child-mains i))))))
             (base-gaps (* spacing (max 0 (- n 1))))
             (free (max 0 (- total-main (+ sum-kids base-gaps)))))
        (case arrangement
          ((start)
           (let lp ((i 0) (pos 0))
             (when (< i n)
               (vector-set! positions i pos)
               (lp (+ i 1) (+ pos (vector-ref child-mains i) spacing)))))
          ((center)
           (let lp ((i 0) (pos (quotient free 2)))
             (when (< i n)
               (vector-set! positions i pos)
               (lp (+ i 1) (+ pos (vector-ref child-mains i) spacing)))))
          ((end)
           (let lp ((i 0) (pos free))
             (when (< i n)
               (vector-set! positions i pos)
               (lp (+ i 1) (+ pos (vector-ref child-mains i) spacing)))))
          ((space-between)
           (if (= n 1)
               (vector-set! positions 0 0)
               (let* ((gaps (- n 1))
                      (extra (quotient free gaps))
                      (rem (remainder free gaps)))
                 (let lp ((i 0) (pos 0))
                   (when (< i n)
                     (vector-set! positions i pos)
                     (let ((gap (+ spacing extra (if (< i rem) 1 0))))
                       (lp (+ i 1) (+ pos (vector-ref child-mains i) gap))))))))
          ((space-around)
           (let ((denom (* 2 n)))
             (let lp ((i 0) (prefix-kids 0))
               (when (< i n)
                 (let ((cum-free (quotient (+ (* (+ (* 2 i) 1) free) n) denom)))
                   (vector-set! positions i (+ prefix-kids (* i spacing) cum-free))
                   (lp (+ i 1) (+ prefix-kids (vector-ref child-mains i))))))))
          ((space-evenly)
           (let* ((gaps (+ n 1))
                  (q (quotient free gaps))
                  (r (remainder free gaps)))
             (let lp ((i 0) (pos (+ q (if (> r 0) 1 0))))
               (when (< i n)
                 (vector-set! positions i pos)
                 (let ((g (+ spacing q (if (< (+ i 1) r) 1 0))))
                   (lp (+ i 1) (+ pos (vector-ref child-mains i) g)))))))
          (else
           (let lp ((i 0) (pos 0))
             (when (< i n)
               (vector-set! positions i pos)
               (lp (+ i 1) (+ pos (vector-ref child-mains i) spacing))))))))
    positions))

(define* (make-flex-measure-policy orientation
                                   #:key
                                   (spacing 0)
                                   (arrangement 'start)
                                   (cross-alignment 'start))
  (unless (memq orientation '(horizontal vertical))
    (raise-assertion-error 'make-flex-measure-policy
                           (format #f "orientation must be 'horizontal or 'vertical, got ~s" orientation)))
  (assert-nonneg-int 'make-flex-measure-policy spacing)
  (let ((horiz? (eq? orientation 'horizontal)))
    (lambda (node constraints)
      (let* ((kids-list (layout-node-children node))
             (n (length kids-list)))
        (if (= n 0)
            (pack-size (constraints-min-w constraints) (constraints-min-h constraints))
            (let* ((kids (list->vector kids-list))
                   (pds (make-vector n #f))
                   (child-mains (make-vector n 0))
                   (child-crosses (make-vector n 0))
                   (child-caligns (make-vector n cross-alignment))
                   (min-main (if horiz? (constraints-min-w constraints) (constraints-min-h constraints)))
                   (max-main (if horiz? (constraints-max-w constraints) (constraints-max-h constraints)))
                   (min-cross (if horiz? (constraints-min-h constraints) (constraints-min-w constraints)))
                   (max-cross (if horiz? (constraints-max-h constraints) (constraints-max-w constraints)))
                   (bounded-main? (< max-main %constraint-infinity))
                   (bounded-cross? (< max-cross %constraint-infinity))
                   (total-spacing (* spacing (max 0 (- n 1))))
                   (used-main 0)
                   (max-seen-cross 0)
                   (has-non-stretch? #f)
                   (reserved-main 0)
                   (unw-non-stretch '())
                   (unw-stretch '())
                   (fixed-stretch '())
                   (weighted '()))
              (define (pack-mc mn cr)
                (if horiz? (pack-size mn cr) (pack-size cr mn)))
              (define (make-mc-constraints mn0 mn1 cr0 cr1)
                (if horiz?
                    (make-constraints #:min-w mn0 #:max-w mn1 #:min-h cr0 #:max-h cr1)
                    (make-constraints #:min-w cr0 #:max-w cr1 #:min-h mn0 #:max-h mn1)))
              (define (resolve-stretch-cross)
                (cond
                 (has-non-stretch? (max min-cross (min max-cross max-seen-cross)))
                 (bounded-cross? max-cross)
                 (else min-cross)))
              ;; Step 0: Classify children & accumulate fixed main-axis reservations (e.g. Divider).
              (do ((i 0 (+ i 1))) ((>= i n))
                (let* ((ch (vector-ref kids i))
                       (pd (layout-node-parent-data ch))
                       (wt (and pd (parent-data-weight pd)))
                       (cal (flex-cross-align-sym pd cross-alignment horiz?))
                       (rsv (and (not wt)
                                 (eq? cal 'stretch)
                                 pd
                                 (assq-ref (parent-data-extras pd) 'flex-reserved-main))))
                  (vector-set! pds i pd)
                  (vector-set! child-caligns i cal)
                  (cond
                   (wt
                    (set! weighted (cons i weighted)))
                   ((and (integer? rsv) (exact? rsv) (>= rsv 0))
                    (set! reserved-main (+ reserved-main rsv))
                    (set! fixed-stretch (cons i fixed-stretch)))
                   ((eq? cal 'stretch)
                    (set! unw-stretch (cons i unw-stretch)))
                   (else
                    (set! unw-non-stretch (cons i unw-non-stretch))))))
              ;; Step 1: Measure unweighted non-stretch children once (respecting reserved-main).
              (for-each
               (lambda (i)
                 (let* ((ch (vector-ref kids i))
                        (rem-mx (if bounded-main?
                                    (max 0 (- max-main used-main reserved-main total-spacing))
                                    %constraint-infinity))
                        (ps (measure-layout-node! ch (make-mc-constraints 0 rem-mx 0 max-cross)))
                        (cm (if horiz? (unpack-size-w ps) (unpack-size-h ps)))
                        (cc (if horiz? (unpack-size-h ps) (unpack-size-w ps))))
                   (vector-set! child-mains i cm)
                   (vector-set! child-crosses i cc)
                   (set! used-main (+ used-main cm))
                   (set! has-non-stretch? #t)
                   (when (> cc max-seen-cross) (set! max-seen-cross cc))))
               (reverse unw-non-stretch))
              ;; Step 2: Measure unweighted variable-main stretch children once.
              (for-each
               (lambda (i)
                 (let* ((ch (vector-ref kids i))
                        (rem-mx (if bounded-main?
                                    (max 0 (- max-main used-main reserved-main total-spacing))
                                    %constraint-infinity))
                        (target-cr (resolve-stretch-cross))
                        (ps (measure-layout-node! ch (make-mc-constraints 0 rem-mx target-cr target-cr)))
                        (cm (if horiz? (unpack-size-w ps) (unpack-size-h ps)))
                        (cc (if horiz? (unpack-size-h ps) (unpack-size-w ps))))
                   (vector-set! child-mains i cm)
                   (vector-set! child-crosses i cc)
                   (set! used-main (+ used-main cm))
                   (when (> cc max-seen-cross) (set! max-seen-cross cc))))
               (reverse unw-stretch))
              ;; Step 3: Measure weighted children once (non-stretch before stretch to avoid blowup).
              (let ((w-idxs (reverse weighted)))
                (when (pair? w-idxs)
                  (if (not bounded-main?)
                      ;; Unbounded main axis: non-stretch weighted first, then stretch weighted.
                      (begin
                        (for-each
                         (lambda (i)
                           (unless (eq? (vector-ref child-caligns i) 'stretch)
                             (let* ((ch (vector-ref kids i))
                                    (ps (measure-layout-node! ch (make-mc-constraints 0 %constraint-infinity 0 max-cross)))
                                    (cm (if horiz? (unpack-size-w ps) (unpack-size-h ps)))
                                    (cc (if horiz? (unpack-size-h ps) (unpack-size-w ps))))
                               (vector-set! child-mains i cm)
                               (vector-set! child-crosses i cc)
                               (set! used-main (+ used-main cm))
                               (set! has-non-stretch? #t)
                               (when (> cc max-seen-cross) (set! max-seen-cross cc)))))
                         w-idxs)
                        (for-each
                         (lambda (i)
                           (when (eq? (vector-ref child-caligns i) 'stretch)
                             (let* ((ch (vector-ref kids i))
                                    (target-cr (resolve-stretch-cross))
                                    (ps (measure-layout-node! ch (make-mc-constraints 0 %constraint-infinity target-cr target-cr)))
                                    (cm (if horiz? (unpack-size-w ps) (unpack-size-h ps)))
                                    (cc (if horiz? (unpack-size-h ps) (unpack-size-w ps))))
                               (vector-set! child-mains i cm)
                               (vector-set! child-crosses i cc)
                               (set! used-main (+ used-main cm))
                               (when (> cc max-seen-cross) (set! max-seen-cross cc)))))
                         w-idxs))
                      (let* ((wn (length w-idxs))
                             (wvec (make-vector wn 0.0))
                             (_ (let lp ((xs w-idxs) (j 0))
                                  (unless (null? xs)
                                    (vector-set! wvec j (exact->inexact
                                                         (parent-data-weight (vector-ref pds (car xs)))))
                                    (lp (cdr xs) (+ j 1)))))
                             (rem-main (max 0 (- max-main used-main reserved-main total-spacing)))
                             (shares (distribute-weights rem-main wvec)))
                        ;; Pass 3a: weighted non-stretch children.
                        (let lp ((xs w-idxs) (j 0))
                          (unless (null? xs)
                            (let ((i (car xs)))
                              (unless (eq? (vector-ref child-caligns i) 'stretch)
                                (let* ((ch (vector-ref kids i))
                                       (pd (vector-ref pds i))
                                       (fill? (parent-data-fill? pd))
                                       (share (vector-ref shares j))
                                       (mn-m (if fill? share 0))
                                       (ps (measure-layout-node! ch (make-mc-constraints mn-m share 0 max-cross)))
                                       (cm (if horiz? (unpack-size-w ps) (unpack-size-h ps)))
                                       (cc (if horiz? (unpack-size-h ps) (unpack-size-w ps))))
                                  (vector-set! child-mains i cm)
                                  (vector-set! child-crosses i cc)
                                  (set! used-main (+ used-main cm))
                                  (set! has-non-stretch? #t)
                                  (when (> cc max-seen-cross) (set! max-seen-cross cc)))))
                            (lp (cdr xs) (+ j 1))))
                        ;; Pass 3b: weighted stretch children.
                        (let lp ((xs w-idxs) (j 0))
                          (unless (null? xs)
                            (let ((i (car xs)))
                              (when (eq? (vector-ref child-caligns i) 'stretch)
                                (let* ((ch (vector-ref kids i))
                                       (pd (vector-ref pds i))
                                       (fill? (parent-data-fill? pd))
                                       (share (vector-ref shares j))
                                       (mn-m (if fill? share 0))
                                       (target-cr (resolve-stretch-cross))
                                       (ps (measure-layout-node! ch (make-mc-constraints mn-m share target-cr target-cr)))
                                       (cm (if horiz? (unpack-size-w ps) (unpack-size-h ps)))
                                       (cc (if horiz? (unpack-size-h ps) (unpack-size-w ps))))
                                  (vector-set! child-mains i cm)
                                  (vector-set! child-crosses i cc)
                                  (set! used-main (+ used-main cm))
                                  (when (> cc max-seen-cross) (set! max-seen-cross cc)))))
                            (lp (cdr xs) (+ j 1))))))))
              ;; Step 4: Measure deferred fixed-thickness cross-stretch children (e.g. Divider).
              (for-each
               (lambda (i)
                 (let* ((ch (vector-ref kids i))
                        (rem-mx (if bounded-main?
                                    (max 0 (- max-main used-main total-spacing))
                                    %constraint-infinity))
                        (target-cr (resolve-stretch-cross))
                        (ps (measure-layout-node! ch (make-mc-constraints 0 rem-mx target-cr target-cr)))
                        (cm (if horiz? (unpack-size-w ps) (unpack-size-h ps)))
                        (cc (if horiz? (unpack-size-h ps) (unpack-size-w ps))))
                   (vector-set! child-mains i cm)
                   (vector-set! child-crosses i cc)
                   (set! used-main (+ used-main cm))
                   (when (> cc max-seen-cross) (set! max-seen-cross cc))))
               (reverse fixed-stretch))
              ;; Final container dimensions & placement.
              (let* ((raw-main (+ used-main total-spacing))
                     (total-main (max min-main (min max-main raw-main)))
                     (total-cross (max min-cross (min max-cross max-seen-cross)))
                     (positions (compute-flex-positions n arrangement total-main child-mains spacing)))
                (do ((i 0 (+ i 1))) ((>= i n))
                  (let* ((ch (vector-ref kids i))
                         (pm (vector-ref positions i))
                         (cc (vector-ref child-crosses i))
                         (cal (vector-ref child-caligns i))
                         (pc (if (eq? cal 'stretch)
                                 0
                                 (align-offset cal total-cross cc))))
                    (if horiz?
                        (place-layout-node! ch pm pc)
                        (place-layout-node! ch pc pm))))
                (pack-mc total-main total-cross))))))))

(define* (make-split-pane-measure-policy orientation
                                         #:key
                                         (ratio 0.5)
                                         (fixed-first #f)
                                         (fixed-second #f)
                                         (min-first 0)
                                         (min-second 0)
                                         (divider? #t))
  (unless (memq orientation '(horizontal vertical))
    (raise-assertion-error 'make-split-pane-measure-policy
                           (format #f "orientation must be 'horizontal or 'vertical, got ~s" orientation)))
  (assert-finite-real 'make-split-pane-measure-policy ratio)
  (unless (and (>= ratio 0.0) (<= ratio 1.0))
    (raise-assertion-error 'make-split-pane-measure-policy
                           (format #f "ratio must be in [0.0, 1.0], got ~s" ratio)))
  (when fixed-first (assert-nonneg-int 'make-split-pane-measure-policy fixed-first))
  (when fixed-second (assert-nonneg-int 'make-split-pane-measure-policy fixed-second))
  (when (and fixed-first fixed-second)
    (raise-assertion-error 'make-split-pane-measure-policy
                           "fixed-first and fixed-second cannot both be non-#f"))
  (assert-nonneg-int 'make-split-pane-measure-policy min-first)
  (assert-nonneg-int 'make-split-pane-measure-policy min-second)
  (let ((horiz? (eq? orientation 'horizontal))
        (div-size (if divider? 1 0)))
    (lambda (node constraints)
      (let* ((kids (layout-node-children node))
             (n (length kids))
             (w (if (constraints-has-bounded-w? constraints)
                    (constraints-max-w constraints)
                    (constraints-min-w constraints)))
             (h (if (constraints-has-bounded-h? constraints)
                    (constraints-max-h constraints)
                    (constraints-min-h constraints))))
        (cond
         ((= n 0) (pack-size w h))
         ((= n 1)
          (measure-layout-node! (car kids) (tight-constraints w h))
          (place-layout-node! (car kids) 0 0)
          (pack-size w h))
         (else
          (let* ((total-main (if horiz? w h))
                 (avail (max 0 (- total-main div-size)))
                 (raw-first (cond
                             (fixed-first fixed-first)
                             (fixed-second (- avail fixed-second))
                             (else (inexact->exact (round (* avail ratio))))))
                 (eff-min-first (min avail min-first))
                 (eff-max-first (max eff-min-first (- avail (min avail min-second))))
                 (first-sz (max eff-min-first (min eff-max-first (max 0 raw-first))))
                 (second-sz (max 0 (- avail first-sz)))
                 (div-actual (max 0 (- total-main first-sz second-sz)))
                 (c1 (if horiz? (tight-constraints first-sz h) (tight-constraints w first-sz)))
                 (c2 (if horiz? (tight-constraints second-sz h) (tight-constraints w second-sz)))
                 (k0 (car kids))
                 (k1 (cadr kids))
                 (has-div-node? (>= n 3))
                 (k2 (and has-div-node? (caddr kids))))
            (measure-layout-node! k0 c1)
            (place-layout-node! k0 0 0)
            (if has-div-node?
                (let ((cd (if horiz? (tight-constraints div-actual h) (tight-constraints w div-actual))))
                  (measure-layout-node! k1 cd)
                  (if horiz?
                      (begin
                        (place-layout-node! k1 first-sz 0)
                        (measure-layout-node! k2 c2)
                        (place-layout-node! k2 (+ first-sz div-actual) 0))
                      (begin
                        (place-layout-node! k1 0 first-sz)
                        (measure-layout-node! k2 c2)
                        (place-layout-node! k2 0 (+ first-sz div-actual)))))
                (begin
                  (measure-layout-node! k1 c2)
                  (if horiz?
                      (place-layout-node! k1 (+ first-sz div-actual) 0)
                      (place-layout-node! k1 0 (+ first-sz div-actual)))))
            (pack-size w h))))))))

;;; ============================================================================
;;; 4. SubcomposeLayout State & Bounded Reuse Pool (INV-LAY3)
;;; ============================================================================

(define-hot-record-type <subcompose-entry>
  (%make-subcompose-entry slot-id content-type composition applier-state sub-root thunk visited?)
  subcompose-entry?
  (slot-id       sce-slot-id       set-sce-slot-id!)
  (content-type  sce-content-type)
  (composition   sce-composition)
  (applier-state sce-applier-state)
  (sub-root      sce-sub-root)
  (thunk         sce-thunk         set-sce-thunk!)
  (visited?      sce-visited?      set-sce-visited?!))

(define-hot-record-type <subcompose-state>
  (%make-subcompose-state host max-pool-per-type parent-locals
                          active-entries pool-alist
                          in-pass? pass-slot-ids-ht pass-children-rev)
  subcompose-state?
  (host              scs-host)
  (max-pool-per-type scs-max-pool-per-type set-scs-max-pool-per-type!)
  (parent-locals     scs-parent-locals     set-scs-parent-locals!)
  (active-entries    scs-active-entries    set-scs-active-entries!)
  (pool-alist        scs-pool-alist        set-scs-pool-alist!)
  (in-pass?          scs-in-pass?          set-scs-in-pass?!)
  (pass-slot-ids-ht  scs-pass-slot-ids-ht)
  (pass-children-rev scs-pass-children-rev set-scs-pass-children-rev!))

(define (assert-subcompose-state who sc)
  (unless (subcompose-state? sc)
    (raise-assertion-error who (format #f "expected <subcompose-state>, got ~s" sc))))

(define* (make-subcompose-state host #:key (max-pool-per-type 8))
  (assert-layout-node 'make-subcompose-state host)
  (assert-nonneg-int 'make-subcompose-state max-pool-per-type)
  (%make-subcompose-state host max-pool-per-type %empty-parent-locals
                          '() '() #f (make-hash-table 16) '()))

(define* (layout-node-ensure-subcompose-state! host #:key (max-pool-per-type 8))
  (assert-layout-node 'layout-node-ensure-subcompose-state! host)
  (or (layout-node-subcompose-state host)
      (let ((sc (make-subcompose-state host #:max-pool-per-type max-pool-per-type)))
        (set-ln-subcompose-state! host sc)
        (refresh-node-subtree-caps! host)
        sc)))

(define (subcompose-active-count sc)
  (assert-subcompose-state 'subcompose-active-count sc)
  (length (scs-active-entries sc)))

(define* (subcompose-pool-count sc #:optional (content-type %slot-empty-tag))
  (assert-subcompose-state 'subcompose-pool-count sc)
  (if (eq? content-type %slot-empty-tag)
      (let lp ((buckets (scs-pool-alist sc)) (acc 0))
        (if (null? buckets)
            acc
            (lp (cdr buckets) (+ acc (length (cdar buckets))))))
      (let ((b (assoc content-type (scs-pool-alist sc))))
        (if b (length (cdr b)) 0))))

(define-once %slot-empty-tag (list 'gm-all-pool-types))

(define (subcompose-set-parent-locals! sc locals-map)
  (assert-subcompose-state 'subcompose-set-parent-locals! sc)
  (unless (sumtree-map? locals-map)
    (raise-assertion-error 'subcompose-set-parent-locals!
                           (format #f "expected <sumtree-map>, got ~s" locals-map)))
  (let ((old (scs-parent-locals sc)))
    (unless (eq? old locals-map)
      (set-scs-parent-locals! sc locals-map)
      (let ((host (scs-host sc)))
        (for-each (lambda (e)
                    (composition-set-parent-locals! (sce-composition e) locals-map))
                  (scs-active-entries sc))
        (when (pair? (scs-active-entries sc))
          (layout-node-mark-layout-dirty! host)))))
  #t)

(define (dispose-subcompose-entry! entry)
  (let ((sr (sce-sub-root entry))
        (cp (sce-composition entry)))
    (set-ln-virtual-host! sr #f)
    (composition-dispose! cp)
    (layout-node-dispose-subtree! sr)))

(define (subcompose-set-max-pool-per-type! sc max-pool-per-type)
  (assert-subcompose-state 'subcompose-set-max-pool-per-type! sc)
  (assert-nonneg-int 'subcompose-set-max-pool-per-type! max-pool-per-type)
  (unless (= (scs-max-pool-per-type sc) max-pool-per-type)
    (set-scs-max-pool-per-type! sc max-pool-per-type)
    (for-each
     (lambda (bucket)
       (let ((entries (cdr bucket)))
         (when (> (length entries) max-pool-per-type)
           (let split ((rest entries) (k max-pool-per-type) (kept-rev '()))
             (if (= k 0)
                 (begin
                   (set-cdr! bucket (reverse kept-rev))
                   (for-each dispose-subcompose-entry! rest))
                 (split (cdr rest) (- k 1) (cons (car rest) kept-rev)))))))
     (scs-pool-alist sc)))
  #t)

(define (find-active-entry-by-slot entries slot-id)
  (let lp ((xs entries))
    (cond
     ((null? xs) #f)
     ((equal? (sce-slot-id (car xs)) slot-id) (car xs))
     (else (lp (cdr xs))))))

(define (pop-pooled-entry! sc content-type)
  (let* ((alist (scs-pool-alist sc))
         (bucket (assoc content-type alist)))
    (if (and bucket (pair? (cdr bucket)))
        (let ((entry (cadr bucket)))
          (set-cdr! bucket (cddr bucket))
          entry)
        #f)))

(define (invalidate-recycled-subtree! node)
  (set-ln-measured?! node #f)
  (set-ln-placed?! node #f)
  (set-ln-layout-dirty?! node #t)
  (set-ln-child-layout-dirty?! node #t)
  (set-ln-draw-dirty?! node #t)
  (set-ln-child-draw-dirty?! node #t)
  (for-each invalidate-recycled-subtree! (layout-node-children node)))

(define (push-pooled-entry! sc entry)
  (let* ((ctype (sce-content-type entry))
         (max-p (scs-max-pool-per-type sc))
         (alist (scs-pool-alist sc))
         (bucket (assoc ctype alist)))
    (if (< (if bucket (length (cdr bucket)) 0) max-p)
        (if bucket
            (set-cdr! bucket (cons entry (cdr bucket)))
            (set-scs-pool-alist! sc (cons (cons ctype (list entry)) alist)))
        (dispose-subcompose-entry! entry))))

(define (deactivate-and-pool-entry! sc entry)
  (let* ((sub-root (sce-sub-root entry))
         (sub-comp (sce-composition entry))
         (first-ex #f))
    (set-ln-virtual-host! sub-root #f)
    (for-each (lambda (ch) (set-ln-parent! ch sub-root))
              (layout-node-children sub-root))
    (with-exception-handler
      (lambda (ex) (unless first-ex (set! first-ex ex)))
      (lambda ()
        (layout-node-detach-subtree! sub-root #:clear-observers? #f #:dispose-subcompose? #f))
      #:unwind? #t)
    (invalidate-recycled-subtree! sub-root)
    (with-exception-handler
      (lambda (ex) (unless first-ex (set! first-ex ex)))
      (lambda ()
        (composition-deactivate! sub-comp))
      #:unwind? #t)
    (push-pooled-entry! sc entry)
    (when first-ex (raise-exception first-ex))))

(define (subcompose-deactivate-all! sc)
  (assert-subcompose-state 'subcompose-deactivate-all! sc)
  (let ((host (scs-host sc))
        (entries (scs-active-entries sc)))
    (set-scs-active-entries! sc '())
    (set-ln-children! host '())
    (set-ln-measured?! host #f)
    (set-ln-layout-dirty?! host #t)
    (set-ln-child-layout-dirty?! host #f)
    (set-ln-draw-dirty?! host #t)
    (set-ln-child-draw-dirty?! host #f)
    (refresh-node-subtree-caps! host)
    (let ((first-ex #f))
      (for-each
       (lambda (e)
         (with-exception-handler
           (lambda (ex) (unless first-ex (set! first-ex ex)))
           (lambda () (deactivate-and-pool-entry! sc e))
           #:unwind? #t))
       (reverse entries))
      (when first-ex (raise-exception first-ex))))
  #t)

(define (subcompose-dispose! sc)
  (assert-subcompose-state 'subcompose-dispose! sc)
  (let ((host (scs-host sc))
        (active (scs-active-entries sc))
        (pools (scs-pool-alist sc))
        (first-ex #f))
    (set-scs-active-entries! sc '())
    (set-scs-pool-alist! sc '())
    (set-ln-children! host '())
    (set-ln-measured?! host #f)
    (set-ln-child-layout-dirty?! host #f)
    (set-ln-child-draw-dirty?! host #f)
    (refresh-node-subtree-caps! host)
    (for-each (lambda (e)
                (with-exception-handler
                  (lambda (ex) (unless first-ex (set! first-ex ex)))
                  (lambda () (dispose-subcompose-entry! e))
                  #:unwind? #t))
              (reverse active))
    (for-each (lambda (bucket)
                (for-each (lambda (e)
                            (with-exception-handler
                              (lambda (ex) (unless first-ex (set! first-ex ex)))
                              (lambda () (dispose-subcompose-entry! e))
                              #:unwind? #t))
                          (cdr bucket)))
              pools)
    (when first-ex (raise-exception first-ex)))
  #t)

(define (sync-host-children-from-active! sc)
  (let ((host (scs-host sc))
        (kids-rev '()))
    (for-each
     (lambda (e)
       (for-each
        (lambda (ch)
          (set-ln-parent! ch host)
          (set! kids-rev (cons ch kids-rev)))
        (layout-node-children (sce-sub-root e))))
     (scs-active-entries sc))
    (set-ln-children! host (reverse kids-rev))
    (refresh-node-subtree-caps! host)))

(define (subcompose-with-pass! sc thunk)
  (assert-subcompose-state 'subcompose-with-pass! sc)
  (when (scs-in-pass? sc)
    (raise-assertion-error 'subcompose-with-pass! "re-entrant subcompose pass forbidden"))
  (let ((host (scs-host sc))
        (ok? #f))
    (set-scs-in-pass?! sc #t)
    (hash-clear! (scs-pass-slot-ids-ht sc))
    (set-scs-pass-children-rev! sc '())
    (for-each (lambda (e) (set-sce-visited?! e #f)) (scs-active-entries sc))
    (call-with-eval-cleanup
      (lambda ()
        (set-scs-in-pass?! sc #f)
        (hash-clear! (scs-pass-slot-ids-ht sc))
        (unless ok?
          (set-scs-pass-children-rev! sc '())
          (let ((kept '())
                (dropped '()))
            (for-each (lambda (e)
                        (if (sce-visited? e)
                            (set! kept (cons e kept))
                            (set! dropped (cons e dropped))))
                      (scs-active-entries sc))
            (set-scs-active-entries! sc (reverse kept))
            (for-each (lambda (e)
                        (with-exception-handler
                          (lambda (_ex) #f)
                          (lambda () (deactivate-and-pool-entry! sc e))
                          #:unwind? #t))
                      dropped))
          (sync-host-children-from-active! sc)))
      (lambda ()
        (let ((res (thunk)))
          ;; Partition visited vs unvisited slots & update host children first.
          (let ((kept '())
                (dropped '())
                (first-ex #f))
            (for-each (lambda (e)
                        (if (sce-visited? e)
                            (set! kept (cons e kept))
                            (set! dropped (cons e dropped))))
                      (scs-active-entries sc))
            (set-scs-active-entries! sc (reverse kept))
            (set-ln-children! host (reverse (scs-pass-children-rev sc)))
            (set-scs-pass-children-rev! sc '())
            (refresh-node-subtree-caps! host)
            (set! ok? #t)
            (for-each (lambda (e)
                        (with-exception-handler
                          (lambda (ex) (unless first-ex (set! first-ex ex)))
                          (lambda () (deactivate-and-pool-entry! sc e))
                          #:unwind? #t))
                      dropped)
            (when first-ex (raise-exception first-ex)))
          res)))))

(define (run-isolated-subcomp host thunk)
  (let ((hfobs (layout-node-frame-observer host)))
    (if hfobs
        (frame-observer-without-observation hfobs thunk)
        (thunk))))

(define (subcompose-slot! sc slot-id content-type thunk)
  (assert-subcompose-state 'subcompose-slot! sc)
  (unless (scs-in-pass? sc)
    (raise-assertion-error 'subcompose-slot!
                           "subcompose-slot! called outside active SubcomposeLayout measure pass"))
  (unless (procedure? thunk)
    (raise-assertion-error 'subcompose-slot! "thunk must be a procedure"))
  (let ((seen-ht (scs-pass-slot-ids-ht sc)))
    (when (hash-ref seen-ht slot-id)
      (raise-assertion-error 'subcompose-slot!
                             (format #f "duplicate slot-id ~s in same subcompose pass" slot-id)))
    (hash-set! seen-ht slot-id #t)
    (let* ((host (scs-host sc))
           (host-attached? (layout-node-attached? host))
           (plocals (scs-parent-locals sc))
           (active-hit (find-active-entry-by-slot (scs-active-entries sc) slot-id))
           (entry
            (cond
             (active-hit
              (set-sce-visited?! active-hit #t)
              (let ((sub-comp (sce-composition active-hit)))
                (composition-set-parent-locals! sub-comp plocals)
                (if (eq? thunk (sce-thunk active-hit))
                    (when (composition-has-pending-work? sub-comp)
                      (run-isolated-subcomp host (lambda () (composition-recompose! sub-comp))))
                    (begin
                      (set-sce-thunk! active-hit thunk)
                      (run-isolated-subcomp host (lambda () (composition-set-content! sub-comp thunk))))))
              active-hit)
             ((pop-pooled-entry! sc content-type)
              => (lambda (reused)
                   (let ((sr (sce-sub-root reused))
                         (sub-comp (sce-composition reused))
                         (reuse-ok? #f))
                     (set-sce-slot-id! reused slot-id)
                     (set-sce-thunk! reused thunk)
                     (set-sce-visited?! reused #t)
                     (set-ln-virtual-host! sr host)
                     (when host-attached?
                       (layout-node-attach-subtree! sr (composition-frame-observer sub-comp) #f))
                     (for-each (lambda (ch) (set-ln-parent! ch host)) (layout-node-children sr))
                     (composition-set-parent-locals! sub-comp plocals)
                     (call-with-eval-cleanup
                       (lambda ()
                         (unless reuse-ok?
                           (if (composition-deactivated? sub-comp)
                               (begin
                                 (set-ln-virtual-host! sr #f)
                                 (for-each (lambda (ch) (set-ln-parent! ch sr))
                                           (layout-node-children sr))
                                 (layout-node-detach-subtree! sr #:clear-observers? #f #:dispose-subcompose? #f)
                                 (push-pooled-entry! sc reused))
                               (begin
                                 (set-sce-visited?! reused #f)
                                 (set-scs-active-entries! sc (cons reused (scs-active-entries sc)))))))
                       (lambda ()
                         (run-isolated-subcomp
                          host
                          (lambda () (composition-set-content-with-reuse! sub-comp thunk)))
                         (invalidate-recycled-subtree! sr)
                         (set-scs-active-entries! sc (cons reused (scs-active-entries sc)))
                         (set! reuse-ok? #t)))
                     reused)))
             (else
              (let* ((sr (make-layout-node #:tag 'subcompose-root #:attached? host-attached?))
                     (_ (set-ln-virtual-host! sr host))
                     (astate (make-layout-applier-state sr))
                     (sub-comp
                      (make-composition
                       #:applier %layout-node-applier
                       #:applier-state astate
                       #:on-dirty! (lambda (ph)
                                     (unless (and (eq? ph 'recompose) (scs-in-pass? sc))
                                       (if (eq? ph 'draw)
                                           (layout-node-mark-draw-dirty! host)
                                           (layout-node-mark-layout-dirty! host))))))
                     (fresh (%make-subcompose-entry slot-id content-type sub-comp astate sr thunk #t))
                     (mount-ok? #f))
                (set-ln-frame-observer! sr (composition-frame-observer sub-comp))
                (composition-set-parent-locals! sub-comp plocals)
                (call-with-eval-cleanup
                  (lambda ()
                    (unless mount-ok?
                      (dispose-subcompose-entry! fresh)))
                  (lambda ()
                    (run-isolated-subcomp
                     host
                     (lambda () (composition-set-content! sub-comp thunk)))
                    (set-scs-active-entries! sc (cons fresh (scs-active-entries sc)))
                    (set! mount-ok? #t)))
                fresh))))
           (sfobs (composition-frame-observer (sce-composition entry)))
           (kids (layout-node-children (sce-sub-root entry))))
      (for-each (lambda (ch)
                  (set-ln-parent! ch host)
                  (when (and host-attached? (not (layout-node-attached? ch)))
                    (layout-node-attach-subtree! ch sfobs #f)))
                kids)
      (set-scs-pass-children-rev! sc (append (reverse kids) (scs-pass-children-rev sc)))
      kids)))

;;; ============================================================================
;;; 5. Focus Manager, Two-Phase Key Routing & Invariant Verifier
;;; ============================================================================

(define-hot-record-type <focus-manager>
  (%make-focus-manager root raw-node raw-layout-node generation)
  focus-manager?
  (root            focus-manager-root    set-fm-root!)
  (raw-node        fm-raw-node           set-fm-raw-node!)
  (raw-layout-node fm-raw-layout-node    set-fm-raw-layout-node!)
  (generation      fm-generation         set-fm-generation!))

(define (assert-focus-manager who fm)
  (unless (focus-manager? fm)
    (raise-assertion-error who (format #f "expected <focus-manager>, got ~s" fm))))

(define* (make-focus-manager #:optional (root #f))
  (when root (assert-layout-node 'make-focus-manager root))
  (%make-focus-manager root #f #f 0))

(define (active-focused-pair? mn ln)
  (and mn ln
       (mn-attached? mn)
       (focus-node-enabled? mn)
       (focus-node-focused? mn)
       (layout-node-attached? ln)))

(define (focus-current-node fm)
  (assert-focus-manager 'focus-current-node fm)
  (let ((mn (fm-raw-node fm))
        (ln (fm-raw-layout-node fm)))
    (and (active-focused-pair? mn ln) mn)))

(define (focus-current-layout-node fm)
  (assert-focus-manager 'focus-current-layout-node fm)
  (let ((mn (fm-raw-node fm))
        (ln (fm-raw-layout-node fm)))
    (and (active-focused-pair? mn ln) ln)))

(define (set-focus-manager-root! fm root)
  (assert-focus-manager 'set-focus-manager-root! fm)
  (when root (assert-layout-node 'set-focus-manager-root! root))
  (set-fm-root! fm root)
  (focus-repair! fm))

(define (focus-current-id fm)
  (assert-focus-manager 'focus-current-id fm)
  (let ((n (focus-current-node fm)))
    (and n (focus-node-id n))))

(define (collect-focusable-targets root)
  ;; Prunes entire subtrees lacking CAP_FOCUS in O(1) via subtree-cap-mask.
  (if (not (and root (layout-node-attached? root)))
      '()
      (let ((acc '())
            (require-placed? (layout-node-measured? root)))
        (define (walk ln)
          (when (and ln
                     (layout-node-attached? ln)
                     (or (not require-placed?) (layout-node-placed? ln))
                     (not (= (logand (layout-node-subtree-cap-mask ln) CAP_FOCUS) 0)))
            (let ((chain (layout-node-modifier-chain ln)))
              (when (not (= (logand (modifier-chain-aggregate-mask chain) CAP_FOCUS) 0))
                (let lp ((mn (modifier-chain-head chain)))
                  (when mn
                    (if (and (focus-node? mn)
                             (mn-attached? mn)
                             (focus-node-enabled? mn))
                        ;; At most one primary focus-target per <layout-node>.
                        (set! acc (cons (cons mn ln) acc))
                        (lp (mn-next mn)))))))
            (for-each walk (layout-node-children ln))))
        (walk root)
        (reverse acc))))

(define (set-focus-pair! fm pair)
  (let ((old-n (fm-raw-node fm))
        (new-n (and pair (car pair)))
        (new-ln (and pair (cdr pair)))
        (gen (+ (fm-generation fm) 1)))
    (set-fm-generation! fm gen)
    (cond
     ((eq? old-n new-n)
      (set-fm-raw-layout-node! fm new-ln)
      (when (and new-n (not (focus-node-focused? new-n)))
        (set-focus-node-focused! new-n #t))
      (let ((cur (focus-current-node fm)))
        (and cur (focus-node-id cur))))
     (else
      (set-fm-raw-node! fm new-n)
      (set-fm-raw-layout-node! fm new-ln)
      (when (and old-n (focus-node-focused? old-n))
        (set-focus-node-focused! old-n #f))
      ;; Only focus new-n if old-n's blur callback did not re-entrantly change focus.
      (when (and new-n (= (fm-generation fm) gen))
        (set-focus-node-focused! new-n #t))
      (let ((cur (focus-current-node fm)))
        (and cur (focus-node-id cur)))))))

(define (clear-focus! fm)
  (assert-focus-manager 'clear-focus! fm)
  (set-focus-pair! fm #f)
  #t)

(define (focus-repair! fm)
  (assert-focus-manager 'focus-repair! fm)
  (let ((cur-n (fm-raw-node fm))
        (root (focus-manager-root fm)))
    (if (not cur-n)
        #f
        (let* ((targets (collect-focusable-targets root))
               (found (let lp ((ts targets))
                        (cond
                         ((null? ts) #f)
                         ((eq? (caar ts) cur-n) (car ts))
                         (else (lp (cdr ts)))))))
          (if found
              (set-focus-pair! fm found)
              (set-focus-pair! fm (and (pair? targets) (car targets))))
          (focus-current-node fm)))))

(define (request-focus! fm id-or-node)
  (assert-focus-manager 'request-focus! fm)
  (if (not id-or-node)
      #f
      (let ((targets (collect-focusable-targets (focus-manager-root fm))))
        (let lp ((ts targets))
          (if (null? ts)
              #f
              (let* ((p (car ts))
                     (mn (car p)))
                (if (or (eq? mn id-or-node)
                        (and (focus-node-id mn)
                             (equal? (focus-node-id mn) id-or-node)))
                    (begin
                      (set-focus-pair! fm p)
                      #t)
                    (lp (cdr ts)))))))))

(define (focus-step! fm delta)
  (let ((targets (collect-focusable-targets (focus-manager-root fm))))
    (if (null? targets)
        (begin (set-focus-pair! fm #f) #f)
        (let* ((len (length targets))
               (cur-n (focus-current-node fm))
               (cur-idx (let lp ((ts targets) (i 0))
                          (cond
                           ((null? ts) -1)
                           ((eq? (caar ts) cur-n) i)
                           (else (lp (cdr ts) (+ i 1))))))
               (next-idx (cond
                          ((< cur-idx 0) (if (> delta 0) 0 (- len 1)))
                          (else (modulo (+ cur-idx delta) len))))
               (target (list-ref targets next-idx)))
          (set-focus-pair! fm target)
          (car target)))))

(define (focus-next! fm)
  (assert-focus-manager 'focus-next! fm)
  (focus-step! fm 1))

(define (focus-prev! fm)
  (assert-focus-manager 'focus-prev! fm)
  (focus-step! fm -1))

(define (node-path-from-root root target)
  ;; Returns list of <layout-node>s ordered [root ... target].
  (let lp ((cur target) (acc '()))
    (if (not cur)
        #f
        (let ((next-acc (cons cur acc)))
          (if (eq? cur root)
              next-acc
              (lp (layout-node-parent cur) next-acc))))))

(define (dispatch-key-to-layout! root focus-mgr key-ev)
  (assert-layout-node 'dispatch-key-to-layout! root)
  (when focus-mgr (assert-focus-manager 'dispatch-key-to-layout! focus-mgr))
  (unless (key-event? key-ev)
    (raise-assertion-error 'dispatch-key-to-layout!
                           (format #f "expected <key-event>, got ~s" key-ev)))
  (if (not (layout-node-attached? root))
      #f
      (let* ((target (and focus-mgr
                          (begin
                            (focus-repair! focus-mgr)
                            (focus-current-layout-node focus-mgr))))
             (path (if target
                       (or (node-path-from-root root target) (list root))
                       (list root)))
             (consumed? #f))
        ;; Phase 1 (Capture / Preview): outer-to-inner [root -> target]
        (let outer-lp ((lns path))
          (unless (or consumed? (null? lns))
            (let ((ln (car lns)))
              (when (layout-node-attached? ln)
                (let ((chain (layout-node-modifier-chain ln)))
                  (when (not (= (logand (modifier-chain-aggregate-mask chain) CAP_KEY) 0))
                    (let mn-lp ((mn (modifier-chain-head chain)))
                      (unless (or consumed? (not mn))
                        (when (and (layout-node-attached? ln) (mn-attached? mn))
                          (let ((pfn (mn-preview-key-fn mn)))
                            (when (and pfn (pfn key-ev))
                              (set! consumed? #t))))
                        (mn-lp (mn-next mn))))))))
            (outer-lp (cdr lns))))
        ;; Phase 2 (Bubble): inner-to-outer [target -> root]
        (unless consumed?
          (let inner-lp ((lns (reverse path)))
            (unless (or consumed? (null? lns))
              (let ((ln (car lns)))
                (when (layout-node-attached? ln)
                  (let ((chain (layout-node-modifier-chain ln)))
                    (when (not (= (logand (modifier-chain-aggregate-mask chain) CAP_KEY) 0))
                      (let mn-lp ((mn (modifier-chain-tail chain)))
                        (unless (or consumed? (not mn))
                          (when (and (layout-node-attached? ln) (mn-attached? mn))
                            (let ((kfn (mn-key-fn mn)))
                              (when (and kfn (kfn key-ev))
                                (set! consumed? #t))))
                          (mn-lp (mn-prev mn))))))))
              (inner-lp (cdr lns)))))
        consumed?)))

(define (layout-node-check-invariants! root)
  (assert-layout-node 'layout-node-check-invariants! root)
  (define (check-node node expected-parent)
    (unless (eq? (layout-node-parent node) expected-parent)
      (raise-assertion-error 'layout-node-check-invariants!
                             (format #f "parent mismatch on node ~s #~a"
                                     (layout-node-tag node) (layout-node-id node))))
    (let ((chain (layout-node-modifier-chain node)))
      (modifier-chain-check-invariants! chain)
      (unless (eq? (modifier-chain-owner chain) node)
        (raise-assertion-error 'layout-node-check-invariants! "modifier chain owner mismatch"))
      (unless (eq? (modifier-chain-attached? chain) (layout-node-attached? node))
        (raise-assertion-error 'layout-node-check-invariants! "modifier chain attached? mismatch"))
      (when (layout-node-measured? node)
        (let ((c (layout-node-last-constraints node))
              (w (layout-node-width node))
              (h (layout-node-height node)))
          (unless (and (>= w (constraints-min-w c)) (<= w (constraints-max-w c))
                       (>= h (constraints-min-h c)) (<= h (constraints-max-h c)))
            (raise-assertion-error 'layout-node-check-invariants!
                                   (format #f "node ~s #~a size (~a,~a) violates constraints"
                                           (layout-node-tag node) (layout-node-id node) w h)))))
      (let ((sc (layout-node-subcompose-state node)))
        (when sc
          (when (scs-in-pass? sc)
            (raise-assertion-error 'layout-node-check-invariants! "idle subcompose-state still in pass"))
          (for-each
           (lambda (e)
             (let ((comp (sce-composition e))
                   (sr (sce-sub-root e)))
               (composition-check-invariants! comp)
               (when (composition-deactivated? comp)
                 (raise-assertion-error 'layout-node-check-invariants!
                                        "active subcompose entry is deactivated"))
               (unless (eq? (ln-virtual-host sr) node)
                 (raise-assertion-error 'layout-node-check-invariants!
                                        "active subcompose sub-root virtual-host mismatch"))))
           (scs-active-entries sc))
          (for-each
           (lambda (bucket)
             (when (> (length (cdr bucket)) (scs-max-pool-per-type sc))
               (raise-assertion-error 'layout-node-check-invariants!
                                      "subcompose reuse pool exceeded max-pool-per-type"))
             (for-each
              (lambda (e)
                (let ((comp (sce-composition e)))
                  (composition-check-invariants! comp)
                  (unless (composition-deactivated? comp)
                    (raise-assertion-error 'layout-node-check-invariants!
                                           "pooled subcompose entry is not deactivated"))))
              (cdr bucket)))
           (scs-pool-alist sc))))
      (let ((expected-caps (logior (modifier-chain-aggregate-mask chain)
                                   (if (layout-node-subcompose-state node)
                                       %cap-subcompose
                                       0))))
        (for-each
         (lambda (ch)
           (check-node ch node)
           (set! expected-caps (logior expected-caps (layout-node-subtree-cap-mask ch)))
           (when (and (or (not (layout-node-measured? node))
                          (layout-node-placed? ch))
                      (or (layout-node-layout-dirty? ch)
                          (layout-node-child-layout-dirty? ch))
                      (not (layout-node-layout-dirty? node))
                      (not (layout-node-child-layout-dirty? node)))
             (raise-assertion-error 'layout-node-check-invariants!
                                    (format #f "dirty child ~s #~a not reflected on parent ~s #~a"
                                            (layout-node-tag ch) (layout-node-id ch)
                                            (layout-node-tag node) (layout-node-id node))))
           (when (and (layout-node-placed? ch)
                      (or (layout-node-draw-dirty? ch)
                          (layout-node-child-draw-dirty? ch))
                      (not (layout-node-draw-dirty? node))
                      (not (layout-node-child-draw-dirty? node)))
             (raise-assertion-error 'layout-node-check-invariants!
                                    (format #f "draw-dirty child ~s #~a not reflected on parent ~s #~a"
                                            (layout-node-tag ch) (layout-node-id ch)
                                            (layout-node-tag node) (layout-node-id node)))))
         (layout-node-children node))
        (unless (= (layout-node-subtree-cap-mask node) expected-caps)
          (raise-assertion-error 'layout-node-check-invariants!
                                 (format #f "subtree-cap-mask mismatch on node ~s #~a"
                                         (layout-node-tag node) (layout-node-id node)))))))
  (check-node root #f)
  #t)
