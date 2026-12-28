;;; guixmacs --- Zero-Closure Packed ChangeList Opcode Queue (M2B)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Records deferred Phase-1 mutations in flat s32vector + #() arrays so
;;; Phase-1 recomposition is read-only and interruptible (INV-CMP2), while
;;; Phase-2 applies structural SlotWriter & Applier changes atomically.
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers (uses call-with-eval-cleanup)
;;;   - Hot-reload safe: define-hot-record-type

(define-module (guixmacs compose changelist)
  #:use-module (srfi srfi-4)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs compose slot-table)
  #:export (;; Opcode constants
            OP_ADVANCE_SLOTS
            OP_SEEK_ANCHOR
            OP_UPDATE_SLOT
            OP_UPDATE_AUX
            OP_UPDATE_NODE
            OP_INSERT_SLOTS
            OP_INSERT_NODE_FIXUP
            OP_REMOVE_GROUP
            OP_MOVE_GROUP
            OP_APPLIER_DOWN
            OP_UPS
            OP_SIDE_EFFECT
            ;; ChangeList record & lifecycle
            <change-list>
            change-list?
            make-change-list
            change-list-empty?
            change-list-op-count
            change-list-clear!
            ;; Emitters
            emit-advance-slots!
            emit-seek-anchor!
            emit-update-slot!
            emit-update-aux!
            emit-update-node!
            emit-insert-slots!
            emit-insert-node-fixup!
            emit-remove-group!
            emit-move-group!
            emit-applier-down!
            emit-ups!
            emit-side-effect!
            ;; Execution & introspection
            change-list-execute!
            change-list->ops-summary))

;;; ============================================================================
;;; 1. Opcodes & Packed Buffer Record
;;; ============================================================================

(define OP_ADVANCE_SLOTS     1)
(define OP_SEEK_ANCHOR       2)
(define OP_UPDATE_SLOT       3)
(define OP_UPDATE_AUX        4)
(define OP_UPDATE_NODE       5)
(define OP_INSERT_SLOTS      6)
(define OP_INSERT_NODE_FIXUP 7)
(define OP_REMOVE_GROUP      8)
(define OP_MOVE_GROUP        9)
(define OP_APPLIER_DOWN      10)
(define OP_UPS               11)
(define OP_SIDE_EFFECT       12)

;; 4 int32 words & 4 object operands per op.
(define %cl-int-stride 4)
(define %cl-obj-stride 4)

(define-hot-record-type <change-list>
  (%make-change-list op-count cap int-buf obj-buf)
  change-list?
  (op-count cl-op-count set-cl-op-count!)
  (cap      cl-cap      set-cl-cap!)
  (int-buf  cl-int-buf  set-cl-int-buf!)
  (obj-buf  cl-obj-buf  set-cl-obj-buf!))

(define (assert-change-list who x)
  (unless (change-list? x)
    (raise-assertion-error who (format #f "expected <change-list>, got ~s" x))))

(define* (make-change-list #:key (initial-cap 32))
  (unless (exact-pos-int? initial-cap)
    (raise-assertion-error 'make-change-list "initial-cap must be a positive exact integer"))
  (%make-change-list 0 initial-cap
                     (make-s32vector (* initial-cap %cl-int-stride) 0)
                     (make-vector (* initial-cap %cl-obj-stride) #f)))

(define (change-list-empty? cl)
  (assert-change-list 'change-list-empty? cl)
  (= (cl-op-count cl) 0))

(define (change-list-op-count cl)
  (assert-change-list 'change-list-op-count cl)
  (cl-op-count cl))

(define (change-list-clear! cl)
  ;; Recycles backing buffers while scrubbing all object references to #f for GC.
  (assert-change-list 'change-list-clear! cl)
  (let ((n (* (cl-op-count cl) %cl-obj-stride))
        (objs (cl-obj-buf cl)))
    (do ((i 0 (+ i 1))) ((>= i n))
      (vector-set! objs i #f))
    (set-cl-op-count! cl 0)
    #t))

(define (cl-ensure-space! cl)
  (let ((n (cl-op-count cl))
        (cap (cl-cap cl)))
    (when (>= n cap)
      (let* ((new-cap (* cap 2))
             (old-ib (cl-int-buf cl))
             (new-ib (make-s32vector (* new-cap %cl-int-stride) 0))
             (old-ob (cl-obj-buf cl))
             (new-ob (make-vector (* new-cap %cl-obj-stride) #f))
             (ic (* n %cl-int-stride))
             (oc (* n %cl-obj-stride)))
        (do ((i 0 (+ i 1))) ((>= i ic))
          (s32vector-set! new-ib i (s32vector-ref old-ib i)))
        (do ((i 0 (+ i 1))) ((>= i oc))
          (vector-set! new-ob i (vector-ref old-ob i)))
        (set-cl-cap! cl new-cap)
        (set-cl-int-buf! cl new-ib)
        (set-cl-obj-buf! cl new-ob)))))

(define (cl-push! cl op i0 i1 i2 o0 o1 o2 o3)
  (cl-ensure-space! cl)
  (let* ((idx (cl-op-count cl))
         (iw (* idx %cl-int-stride))
         (ow (* idx %cl-obj-stride))
         (ib (cl-int-buf cl))
         (ob (cl-obj-buf cl)))
    (s32vector-set! ib iw       op)
    (s32vector-set! ib (+ iw 1) i0)
    (s32vector-set! ib (+ iw 2) i1)
    (s32vector-set! ib (+ iw 3) i2)
    (vector-set! ob ow       o0)
    (vector-set! ob (+ ow 1) o1)
    (vector-set! ob (+ ow 2) o2)
    (vector-set! ob (+ ow 3) o3)
    (set-cl-op-count! cl (+ idx 1))
    idx))

;;; ============================================================================
;;; 2. Emitters (with OP_UPS Coalescing)
;;; ============================================================================

(define (emit-advance-slots! cl delta)
  (assert-change-list 'emit-advance-slots! cl)
  (unless (and (integer? delta) (exact? delta))
    (raise-assertion-error 'emit-advance-slots! "delta must be an exact integer"))
  (unless (= delta 0)
    (cl-push! cl OP_ADVANCE_SLOTS delta 0 0 #f #f #f #f)))

(define (emit-seek-anchor! cl anchor)
  (assert-change-list 'emit-seek-anchor! cl)
  (unless (slot-anchor? anchor)
    (raise-assertion-error 'emit-seek-anchor! "expected <slot-anchor>"))
  (cl-push! cl OP_SEEK_ANCHOR 0 0 0 anchor #f #f #f))

(define (emit-update-slot! cl group-anchor user-slot-idx new-val)
  (assert-change-list 'emit-update-slot! cl)
  (unless (slot-anchor? group-anchor)
    (raise-assertion-error 'emit-update-slot! "expected <slot-anchor>"))
  (unless (exact-nonneg-int? user-slot-idx)
    (raise-assertion-error 'emit-update-slot! "user-slot-idx must be a non-negative exact integer"))
  (cl-push! cl OP_UPDATE_SLOT user-slot-idx 0 0 group-anchor new-val #f #f))

(define (emit-update-aux! cl group-anchor new-aux)
  (assert-change-list 'emit-update-aux! cl)
  (unless (slot-anchor? group-anchor)
    (raise-assertion-error 'emit-update-aux! "expected <slot-anchor>"))
  (cl-push! cl OP_UPDATE_AUX 0 0 0 group-anchor new-aux #f #f))

(define* (emit-update-node! cl updater-proc new-val
                            #:key (group-anchor #f) (node #f) (node-box #f))
  ;; Applies `(updater-proc target-node new-val)` in Phase 2 (where target-node is
  ;; `(vector-ref node-box 0)` when `node-box` is provided, else `node`, else
  ;; `group-anchor`'s node, else `(current-node applier-state)`).
  ;; When `updater-proc` is #f and `group-anchor` is set, replaces the stored node slot.
  (assert-change-list 'emit-update-node! cl)
  (when (and updater-proc (not (procedure? updater-proc)))
    (raise-assertion-error 'emit-update-node! "updater-proc must be #f or procedure"))
  (when (and group-anchor (not (slot-anchor? group-anchor)))
    (raise-assertion-error 'emit-update-node! "group-anchor must be #f or <slot-anchor>"))
  (when (and node-box (not (and (vector? node-box) (= (vector-length node-box) 1))))
    (raise-assertion-error 'emit-update-node! "node-box must be #f or 1-element vector"))
  (cl-push! cl OP_UPDATE_NODE (if node-box 1 0) 0 0
            group-anchor updater-proc new-val (or node-box node)))

(define (emit-insert-slots! cl parent-anchor before-anchor src-table src-group-idx)
  (assert-change-list 'emit-insert-slots! cl)
  (when (and parent-anchor (not (slot-anchor? parent-anchor)))
    (raise-assertion-error 'emit-insert-slots! "parent-anchor must be #f or <slot-anchor>"))
  (when (and before-anchor (not (slot-anchor? before-anchor)))
    (raise-assertion-error 'emit-insert-slots! "before-anchor must be #f or <slot-anchor>"))
  (unless (slot-table? src-table)
    (raise-assertion-error 'emit-insert-slots! "expected <slot-table>"))
  (unless (exact-nonneg-int? src-group-idx)
    (raise-assertion-error 'emit-insert-slots! "src-group-idx must be non-negative exact integer"))
  (cl-push! cl OP_INSERT_SLOTS src-group-idx 0 0 parent-anchor before-anchor src-table #f))

(define* (emit-insert-node-fixup! cl index node
                                  #:key
                                  (bottom-up? #f)
                                  (descend? #f)
                                  (factory #f)
                                  (node-box #f)
                                  (target-table #f)
                                  (target-group-idx 0))
  ;; Phase 2 Applier node creation & insertion (F-07):
  ;;   bottom-up? = #f -> invokes `(factory)` if `factory` is set (storing result in
  ;;                      `node-box` and `target-table` group `target-group-idx`),
  ;;                      then calls `insert-top-down!` (and `down!` if `descend?`).
  ;;   bottom-up? = #t -> calls `insert-bottom-up!` with `(vector-ref node-box 0)` or `node`.
  (assert-change-list 'emit-insert-node-fixup! cl)
  (unless (exact-nonneg-int? index)
    (raise-assertion-error 'emit-insert-node-fixup! "index must be non-negative exact integer"))
  (when (and factory (not (procedure? factory)))
    (raise-assertion-error 'emit-insert-node-fixup! "factory must be #f or procedure"))
  (when (and node-box (not (and (vector? node-box) (= (vector-length node-box) 1))))
    (raise-assertion-error 'emit-insert-node-fixup! "node-box must be #f or 1-element vector"))
  (when (and target-table (not (slot-table? target-table)))
    (raise-assertion-error 'emit-insert-node-fixup! "target-table must be #f or <slot-table>"))
  (let ((flags (logior (if descend? 1 0) (if factory 2 0))))
    (cl-push! cl OP_INSERT_NODE_FIXUP index (if bottom-up? 1 0) flags
              (or factory node) node-box target-table target-group-idx)))

(define* (emit-remove-group! cl group-anchor #:key (applier-index -1) (applier-count 0))
  (assert-change-list 'emit-remove-group! cl)
  (unless (slot-anchor? group-anchor)
    (raise-assertion-error 'emit-remove-group! "expected <slot-anchor>"))
  (cl-push! cl OP_REMOVE_GROUP applier-index applier-count 0 group-anchor #f #f #f))

(define* (emit-move-group! cl parent-anchor before-anchor src-anchor
                           #:key (applier-from -1) (applier-to 0) (applier-count 0))
  (assert-change-list 'emit-move-group! cl)
  (unless (and (slot-anchor? parent-anchor) (slot-anchor? src-anchor))
    (raise-assertion-error 'emit-move-group! "parent-anchor and src-anchor must be <slot-anchor>"))
  (when (and before-anchor (not (slot-anchor? before-anchor)))
    (raise-assertion-error 'emit-move-group! "before-anchor must be #f or <slot-anchor>"))
  (cl-push! cl OP_MOVE_GROUP applier-from applier-to applier-count
            parent-anchor before-anchor src-anchor #f))

(define (emit-applier-down! cl node)
  (assert-change-list 'emit-applier-down! cl)
  (cl-push! cl OP_APPLIER_DOWN 0 0 0 node #f #f #f))

(define* (emit-ups! cl #:optional (count 1))
  ;; Cancels trailing OP_APPLIER_DOWN ops in place and coalesces consecutive OP_UPS ops (F-14).
  (assert-change-list 'emit-ups! cl)
  (unless (exact-nonneg-int? count)
    (raise-assertion-error 'emit-ups! "count must be a non-negative exact integer"))
  (let loop ((rem count))
    (when (> rem 0)
      (let ((n (cl-op-count cl)))
        (if (> n 0)
            (let* ((last-idx (- n 1))
                   (ib (cl-int-buf cl))
                   (last-op (s32vector-ref ib (* last-idx %cl-int-stride))))
              (cond
               ((= last-op OP_APPLIER_DOWN)
                ;; Cancel one down! against one up! and scrub node reference for GC.
                (vector-set! (cl-obj-buf cl) (* last-idx %cl-obj-stride) #f)
                (set-cl-op-count! cl last-idx)
                (loop (- rem 1)))
               ((= last-op OP_UPS)
                (let ((iw (+ (* last-idx %cl-int-stride) 1)))
                  (s32vector-set! ib iw (+ (s32vector-ref ib iw) rem))
                  last-idx))
               (else
                (cl-push! cl OP_UPS rem 0 0 #f #f #f #f))))
            (cl-push! cl OP_UPS rem 0 0 #f #f #f #f))))))

(define (emit-side-effect! cl thunk)
  (assert-change-list 'emit-side-effect! cl)
  (unless (procedure? thunk)
    (raise-assertion-error 'emit-side-effect! "expected procedure"))
  (cl-push! cl OP_SIDE_EFFECT 0 0 0 thunk #f #f #f))

;;; ============================================================================
;;; 3. Atomic Phase-2 Execution & Introspection
;;; ============================================================================

(define (change-list-execute! cl slot-table applier-impl applier-state)
  ;; Executes all queued ops atomically under SlotWriter + Applier on-begin/on-end-changes!.
  ;; Returns FIFO list of queued SideEffect thunks (caller runs them after RememberObservers).
  (assert-change-list 'change-list-execute! cl)
  (unless (slot-table? slot-table)
    (raise-assertion-error 'change-list-execute! "expected <slot-table>"))
  (unless (implementation? applier-impl)
    (raise-assertion-error 'change-list-execute! "expected applier <gm-implementation>"))
  (let* ((n (cl-op-count cl))
         (ib (cl-int-buf cl))
         (ob (cl-obj-buf cl))
         (current-node-fn     (contract-ref applier-impl 'current-node))
         (down-fn             (contract-ref applier-impl 'down!))
         (up-fn               (contract-ref applier-impl 'up!))
         (insert-top-down-fn  (contract-ref applier-impl 'insert-top-down!))
         (insert-bottom-up-fn (contract-ref applier-impl 'insert-bottom-up!))
         (remove-fn           (contract-ref applier-impl 'remove!))
         (move-fn             (contract-ref applier-impl 'move!))
         (on-begin-fn         (contract-ref applier-impl 'on-begin-changes!))
         (on-end-fn           (contract-ref applier-impl 'on-end-changes!))
         (side-effects-rev    '()))
    (when (> n 0)
      (call-with-slot-writer
       slot-table
       (lambda (writer)
         (on-begin-fn applier-state)
         (call-with-eval-cleanup
           (lambda () (on-end-fn applier-state))
           (lambda ()
             (let loop ((idx 0))
               (when (< idx n)
                 (let* ((iw (* idx %cl-int-stride))
                        (ow (* idx %cl-obj-stride))
                        (op (s32vector-ref ib iw))
                        (i0 (s32vector-ref ib (+ iw 1)))
                        (i1 (s32vector-ref ib (+ iw 2)))
                        (i2 (s32vector-ref ib (+ iw 3)))
                        (o0 (vector-ref ob ow))
                        (o1 (vector-ref ob (+ ow 1)))
                        (o2 (vector-ref ob (+ ow 2)))
                        (o3 (vector-ref ob (+ ow 3))))
                   (cond
                    ((= op OP_ADVANCE_SLOTS)
                     (writer-advance! writer i0))
                    ((= op OP_SEEK_ANCHOR)
                     (writer-seek-to-anchor! writer o0))
                    ((= op OP_UPDATE_SLOT)
                     (let ((g (slot-anchor->group-index slot-table o0)))
                       (writer-update-user-slot-at! writer g i0 o1)))
                    ((= op OP_UPDATE_AUX)
                     (let ((g (slot-anchor->group-index slot-table o0)))
                       (writer-update-aux-at! writer g o1)))
                    ((= op OP_UPDATE_NODE)
                     (if o1
                         (let ((target (cond
                                        ((= i0 1) (vector-ref o3 0))
                                        (o3 o3)
                                        (o0 (slot-table-group-node
                                             slot-table
                                             (slot-anchor->group-index slot-table o0)))
                                        (else (current-node-fn applier-state)))))
                           (o1 target o2))
                         (when o0
                           (let ((g (slot-anchor->group-index slot-table o0)))
                             (writer-update-node-at! writer g o2)))))
                    ((= op OP_INSERT_SLOTS)
                     (let* ((parent-g (if o0 (slot-anchor->group-index slot-table o0) -1))
                            (before-g (cond
                                       (o1 (slot-anchor->group-index slot-table o1))
                                       ((>= parent-g 0)
                                        (+ parent-g (slot-table-group-size slot-table parent-g)))
                                       (else (slot-table-group-count slot-table)))))
                       (writer-insert-from-table! writer parent-g before-g o2 i0)))
                    ((= op OP_INSERT_NODE_FIXUP)
                     (if (= i1 0)
                         (let ((created (if (= (logand i2 2) 2) (o0) o0)))
                           (when o1
                             (vector-set! o1 0 created))
                           (when o2
                             (slot-table-set-group-node-raw! o2 o3 created))
                           (insert-top-down-fn applier-state i0 created)
                           (when (= (logand i2 1) 1)
                             (down-fn applier-state created)))
                         (let ((created (if o1 (vector-ref o1 0) o0)))
                           (insert-bottom-up-fn applier-state i0 created))))
                    ((= op OP_REMOVE_GROUP)
                     (when (and (>= i0 0) (> i1 0))
                       (remove-fn applier-state i0 i1))
                     (when (slot-anchor-valid? slot-table o0)
                       (let ((g (slot-anchor->group-index slot-table o0)))
                         (writer-remove-group! writer g))))
                    ((= op OP_MOVE_GROUP)
                     (when (and (>= i0 0) (> i2 0) (not (= i0 i1)))
                       (move-fn applier-state i0 i1 i2))
                     (let* ((parent-g (slot-anchor->group-index slot-table o0))
                            (src-g (slot-anchor->group-index slot-table o2))
                            (before-g (if o1
                                          (slot-anchor->group-index slot-table o1)
                                          (+ parent-g (slot-table-group-size slot-table parent-g)))))
                       (writer-move-group! writer parent-g src-g before-g)))
                    ((= op OP_APPLIER_DOWN)
                     (down-fn applier-state o0))
                    ((= op OP_UPS)
                     (do ((k 0 (+ k 1))) ((>= k i0))
                       (up-fn applier-state)))
                    ((= op OP_SIDE_EFFECT)
                     (set! side-effects-rev (cons o0 side-effects-rev)))
                    (else
                     (raise-assertion-error 'change-list-execute!
                                            (format #f "unknown opcode ~s" op)))))
                 (loop (+ idx 1)))))))))
    (reverse side-effects-rev)))

(define (opcode->symbol op)
  (cond
   ((= op OP_ADVANCE_SLOTS)     'advance-slots)
   ((= op OP_SEEK_ANCHOR)       'seek-anchor)
   ((= op OP_UPDATE_SLOT)       'update-slot)
   ((= op OP_UPDATE_AUX)        'update-aux)
   ((= op OP_UPDATE_NODE)       'update-node)
   ((= op OP_INSERT_SLOTS)      'insert-slots)
   ((= op OP_INSERT_NODE_FIXUP) 'insert-node-fixup)
   ((= op OP_REMOVE_GROUP)      'remove-group)
   ((= op OP_MOVE_GROUP)        'move-group)
   ((= op OP_APPLIER_DOWN)      'applier-down)
   ((= op OP_UPS)               'ups)
   ((= op OP_SIDE_EFFECT)       'side-effect)
   (else                        'unknown)))

(define (change-list->ops-summary cl)
  (assert-change-list 'change-list->ops-summary cl)
  (let ((n (cl-op-count cl))
        (ib (cl-int-buf cl)))
    (let loop ((i 0) (acc '()))
      (if (>= i n)
          (reverse acc)
          (let* ((iw (* i %cl-int-stride))
                 (op (s32vector-ref ib iw))
                 (i0 (s32vector-ref ib (+ iw 1)))
                 (i1 (s32vector-ref ib (+ iw 2)))
                 (i2 (s32vector-ref ib (+ iw 3))))
            (loop (+ i 1)
                  (cons (list (opcode->symbol op) i0 i1 i2) acc)))))))
