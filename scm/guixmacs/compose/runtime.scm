;;; guixmacs --- Compose Runtime: Applier Contract, Composer, Effects & CompositionLocal (M2B)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements the core Compose runtime over M2A Snapshot MVCC & M2B SlotTable/ChangeList:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports (strictly #:autoload)
;;;   - INV-F1: Zero dynamic-wind barriers (VM-native fluids + call-with-eval-cleanup)
;;;   - INV-CMP2: Phase-1 read-only interruptible recomposition with atomic Phase-2 commit
;;;   - INV-CMP4: 0-byte allocation skip fast path on clean frames & unchanged RestartGroups
;;;   - Hot-reload safe: define-hot-record-type & define-once globals

(define-module (guixmacs compose runtime)
  #:use-module ((srfi srfi-1) #:select (filter))
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs sumtree)
  #:use-module (guixmacs compose snapshot)
  #:use-module (guixmacs compose slot-table)
  #:use-module (guixmacs compose changelist)
  ;; INV-B5: strictly lazy autoloads for Fibers primitives.
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers conditions) (make-condition signal-condition! wait-operation)
  #:autoload (fibers scheduler) (current-scheduler)
  #:export (;; Compile-time Applier contract & built-in TreeApplier
            %applier-contract
            <tree-node>
            tree-node?
            make-tree-node
            tree-node-tag
            tree-node-props
            set-tree-node-props!
            tree-node-prop
            set-tree-node-prop!
            tree-node-children
            set-tree-node-children!
            tree-node->sexp
            <tree-applier-state>
            tree-applier-state?
            make-tree-applier-state
            tree-applier-root
            tree-applier-begin-count
            tree-applier-end-count
            %tree-applier
            ;; Composition & RecomposeScope
            <composition>
            composition?
            make-composition
            composition-set-content!
            composition-set-content-with-reuse!
            composition-recompose!
            composition-has-pending-work?
            composition-peek-pending-work?
            composition-invalidate-all!
            composition-invalidate-groups-with-key!
            composition-deactivate!
            composition-deactivated?
            composition-dispose!
            composition-disposed?
            composition-parent-locals
            composition-set-parent-locals!
            composition-slot-table
            composition-frame-observer
            composition-composer
            composition-root
            composition-root-scope
            composition-stats
            composition-check-invariants!
            <recompose-scope>
            recompose-scope?
            recompose-scope-id
            recompose-scope-anchor
            recompose-scope-valid?
            recompose-scope-dirty?
            recompose-scope-invalidate!
            ;; Composer & runtime hooks
            <composer>
            composer?
            %current-composer-fluid
            current-composer
            composer-slot-table
            composer-change-list
            composer-composing?
            composer-inserting?
            composer-reusing?
            composer-skipping?
            composer-skip-count
            composer-start-restart-group!
            composable-procedure-key
            composer-escalate-arity-mismatch!
            composer-end-restart-group!
            composer-can-skip-restart-group?
            composer-skip-current-group!
            composer-changed?
            composer-init-param-slot!
            composer-read-next-slot!
            composer-update-current-param-slot!
            composer-check-params-gt30!
            composer-run-observed-scope!
            composer-start-replace-group!
            composer-end-replace-group!
            composer-with-movable-group!
            composer-emit-node!
            composer-update-node!
            call-with-composer-skip-benchmark
            ;; RememberObserver & Lifecycle Effects
            <remember-observer>
            remember-observer?
            make-remember-observer
            partition-same-pass-remember-holders
            composer-remember!
            disposable-effect!
            side-effect!
            <effect-cancel-token>
            effect-cancel-token?
            effect-cancelled?
            check-effect-cancelled!
            effect-cancel-operation
            launched-effect!
            ;; CompositionLocal backed by M1 <sumtree-map>
            <composition-local>
            composition-local?
            composition-local-id
            composition-local-name
            composition-local-static?
            composition-local-default-thunk
            make-composition-local
            make-static-composition-local
            composer-provide-locals!
            composer-current-local
            composer-capture-locals-snapshot))

;;; ============================================================================
;;; 1. Compile-Time %applier-contract & Built-In %tree-applier
;;; ============================================================================
;;;
;;; Applier contract semantics (M2B / M2D Mosaic TTY Applier):
;;;   - `move! (state from to count)` uses SYMMETRIC POST-REMOVAL SPLICE INDEXING:
;;;     0 <= from, to <= (- len count). Implementations MUST first excise the
;;;     contiguous slice `[from, from + count)` from the current node's child
;;;     sequence, then splice those `count` children at index `to` in the
;;;     remaining `(- len count)`-element sequence.
;;;     (Contrast with AndroidX `Applier.kt`, whose `to` is a pre-removal index
;;;     when `to > from`.) All ChangeList `OP_MOVE_GROUP` emitters produce
;;;     post-removal `to` indices matching `list-move-symmetric`.

(define-contract %applier-contract
  (current-node state)
  (down! state node)
  (up! state)
  (insert-top-down! state index node)
  (insert-bottom-up! state index node)
  (remove! state index count)
  (move! state from to count)
  (clear! state)
  (on-begin-changes! state)
  (on-end-changes! state))

(define-hot-record-type <tree-node>
  (%make-tree-node tag props children)
  tree-node?
  (tag      tree-node-tag)
  (props    tree-node-props    set-tree-node-props!)
  (children tree-node-children set-tree-node-children!))

(define* (make-tree-node tag #:optional (props '()))
  (%make-tree-node tag props '()))

(define* (tree-node-prop node key #:optional (default #f))
  (let ((p (assq key (tree-node-props node))))
    (if p (cdr p) default)))

(define (set-tree-node-prop! node key val)
  (let* ((ps (tree-node-props node))
         (cleaned (filter (lambda (p) (not (eq? (car p) key))) ps)))
    (set-tree-node-props! node (cons (cons key val) cleaned))
    node))

(define (tree-node->sexp node)
  (let ((sorted-props
         (sort (tree-node-props node)
               (lambda (a b)
                 (string<? (symbol->string (car a))
                           (symbol->string (car b)))))))
    (list (tree-node-tag node)
          sorted-props
          (map tree-node->sexp (tree-node-children node)))))

(define-hot-record-type <tree-applier-state>
  (%make-tree-applier-state root stack begin-count end-count)
  tree-applier-state?
  (root        tas-root)
  (stack       tas-stack       set-tas-stack!)
  (begin-count tas-begin-count set-tas-begin-count!)
  (end-count   tas-end-count   set-tas-end-count!))

(define* (make-tree-applier-state #:optional (root (make-tree-node 'root)))
  (unless (tree-node? root)
    (raise-assertion-error 'make-tree-applier-state
                           (format #f "expected <tree-node>, got ~s" root)))
  (%make-tree-applier-state root (list root) 0 0))

(define (tree-applier-root st)        (tas-root st))
(define (tree-applier-begin-count st) (tas-begin-count st))
(define (tree-applier-end-count st)   (tas-end-count st))

(define (list-insert-at xs index val)
  (let ((len (length xs)))
    (unless (and (integer? index) (exact? index) (>= index 0) (<= index len))
      (raise-assertion-error 'tree-applier-insert
                             (format #f "index ~s out of range [0, ~a]" index len)))
    (let loop ((rest xs) (i 0) (acc '()))
      (if (= i index)
          (append (reverse acc) (cons val rest))
          (loop (cdr rest) (+ i 1) (cons (car rest) acc))))))

(define (list-remove-range xs index count)
  (let ((len (length xs)))
    (unless (and (integer? index) (exact? index)
                 (integer? count) (exact? count)
                 (>= index 0) (>= count 0) (<= (+ index count) len))
      (raise-assertion-error 'tree-applier-remove
                             (format #f "remove range [~a, +~a) out of bounds (len=~a)"
                                     index count len)))
    (let loop ((rest xs) (i 0) (acc '()))
      (cond
       ((null? rest) (reverse acc))
       ((and (>= i index) (< i (+ index count)))
        (loop (cdr rest) (+ i 1) acc))
       (else
        (loop (cdr rest) (+ i 1) (cons (car rest) acc)))))))

(define (list-move-symmetric xs from to count)
  ;; Symmetric post-removal splice index: 0 <= from, to <= len - count.
  (let* ((len (length xs))
         (max-pos (- len count)))
    (unless (and (integer? count) (exact? count) (>= count 0) (<= count len)
                 (integer? from) (exact? from) (>= from 0) (<= from max-pos)
                 (integer? to) (exact? to) (>= to 0) (<= to max-pos))
      (raise-assertion-error 'tree-applier-move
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

(define-implementation %tree-applier %applier-contract
  ((current-node state)
    (car (tas-stack state)))
  ((down! state node)
    (set-tas-stack! state (cons node (tas-stack state)))
    node)
  ((up! state)
    (let ((st (tas-stack state)))
      (when (null? (cdr st))
        (raise-assertion-error 'tree-applier-up! "cannot ascend past root node"))
      (set-tas-stack! state (cdr st))
      (car (cdr st))))
  ((insert-top-down! _state _index _node)
    ;; %tree-applier attaches children bottom-up in insert-bottom-up!.
    #t)
  ((insert-bottom-up! state index node)
    (let ((parent (car (tas-stack state))))
      (set-tree-node-children! parent (list-insert-at (tree-node-children parent) index node))
      node))
  ((remove! state index count)
    (let ((parent (car (tas-stack state))))
      (set-tree-node-children! parent (list-remove-range (tree-node-children parent) index count))
      #t))
  ((move! state from to count)
    (let ((parent (car (tas-stack state))))
      (set-tree-node-children! parent (list-move-symmetric (tree-node-children parent) from to count))
      #t))
  ((clear! state)
    (set-tree-node-children! (tas-root state) '())
    (set-tas-stack! state (list (tas-root state)))
    #t)
  ((on-begin-changes! state)
    (set-tas-begin-count! state (+ (tas-begin-count state) 1))
    #t)
  ((on-end-changes! state)
    (set-tas-end-count! state (+ (tas-end-count state) 1))
    #t))

;;; ============================================================================
;;; 2. Hot Records, Fluids & Global IDs
;;; ============================================================================

(define-once %next-scope-id-box (make-atomic-box 0))
(define-once %next-local-id-box (make-atomic-box 0))
(define-once %current-composer-fluid (make-fluid #f))
(define-once %launched-effect-abort-tag (make-prompt-tag 'gm-launched-effect-cancel))
(define-once %empty-locals-map (make-sumtree-map <))
(define-once %remember-group-tag (list 'gm-remember-group))

(define-hot-record-type <remember-observer>
  (%make-remember-observer on-remembered on-forgotten on-abandoned)
  remember-observer?
  (on-remembered ro-on-remembered)
  (on-forgotten  ro-on-forgotten)
  (on-abandoned  ro-on-abandoned))

(define* (make-remember-observer #:key
                                 (on-remembered! #f)
                                 (on-forgotten! #f)
                                 (on-abandoned! #f))
  (when (and on-remembered! (not (procedure? on-remembered!)))
    (raise-assertion-error 'make-remember-observer "on-remembered! must be #f or procedure"))
  (when (and on-forgotten! (not (procedure? on-forgotten!)))
    (raise-assertion-error 'make-remember-observer "on-forgotten! must be #f or procedure"))
  (when (and on-abandoned! (not (procedure? on-abandoned!)))
    (raise-assertion-error 'make-remember-observer "on-abandoned! must be #f or procedure"))
  (%make-remember-observer on-remembered! on-forgotten! on-abandoned!))

;; Private wrapper written exclusively by composer-remember! so raw slot scans
;; never mistake parameter/key <remember-observer> values for owned lifecycle slots (F-03).
(define-hot-record-type <remember-holder>
  (%make-remember-holder observer)
  remember-holder?
  (observer rh-observer))

(define-hot-record-type <effect-cancel-token>
  (%make-effect-cancel-token cancelled-box cond-var)
  effect-cancel-token?
  (cancelled-box ect-cancelled-box)
  (cond-var      ect-cond-var))

(define-hot-record-type <composition-local>
  (%make-composition-local id name default-thunk static?)
  composition-local?
  (id            composition-local-id)
  (name          composition-local-name)
  (default-thunk composition-local-default-thunk)
  (static?       composition-local-static?))

(define-hot-record-type <local-cell>
  (%make-local-cell local value readers-ht)
  local-cell?
  (local      lc-local)
  (value      lc-value      set-lc-value!)
  (readers-ht lc-readers-ht))

;; Stores both the merged local scope map and this provider's own binding delta so
;; nested with-composition-locals always merge onto current prev-locals (F-04).
(define-hot-record-type <provider-frame>
  (%make-provider-frame merged-map own-map)
  provider-frame?
  (merged-map pf-merged-map)
  (own-map    pf-own-map))

(define (unwrap-provider-merged-map aux)
  (cond
   ((provider-frame? aux) (pf-merged-map aux))
   ((sumtree-map? aux) aux)
   (else #f)))

(define-hot-record-type <recompose-scope>
  (%make-recompose-scope id composition anchor dirty? valid? restart-fn local-deps)
  recompose-scope?
  (id          recompose-scope-id)
  (composition rs-composition)
  (anchor      recompose-scope-anchor set-rs-anchor!)
  (dirty?      recompose-scope-dirty? set-rs-dirty?!)
  (valid?      recompose-scope-valid? set-rs-valid?!)
  (restart-fn  rs-restart-fn          set-rs-restart-fn!)
  (local-deps  rs-local-deps          set-rs-local-deps!))

;; Virtual child entry used ONLY when a parent group enters reconcile mode (mismatch/reorder).
(define-hot-record-type <virt-entry>
  (%make-virt-entry old? group-idx anchor key has-objkey? objkey nodes claimed?)
  virt-entry?
  (old?        ve-old?)
  (group-idx   ve-group-idx)
  (anchor      ve-anchor)
  (key         ve-key)
  (has-objkey? ve-has-objkey?)
  (objkey      ve-objkey)
  (nodes       ve-nodes    set-ve-nodes!)
  (claimed?    ve-claimed? set-ve-claimed?!))

(define-hot-record-type <reconcile-frame>
  (%make-reconcile-frame parent-g parent-anchor base-node-idx virt cursor-pos old-end)
  reconcile-frame?
  (parent-g      rf-parent-g)
  (parent-anchor rf-parent-anchor)
  (base-node-idx rf-base-node-idx)
  (virt          rf-virt          set-rf-virt!)
  (cursor-pos    rf-cursor-pos    set-rf-cursor-pos!)
  (old-end       rf-old-end))

(define-hot-record-type <composer>
  (%make-composer composition slot-table change-list frame-observer
                  reader composing? inserting? insert-depth
                  insert-table insert-writer insert-parent-anchor insert-before-anchor insert-root-group
                  node-index node-index-stack
                  force-recompose? current-locals current-scope
                  dirty-ancestors-ht reconcile-stack
                  abandoned-on-fail forgotten-on-commit
                  new-scopes-on-fail removed-scopes-on-commit
                  local-overrides group-node-deltas pending-frame-scopes
                  recompose-count skip-count active-restart-group active-restart-anchor
                  active-restart-scope
                  active-scope-cells staged-local-deps midframe-dirtied-scopes
                  removed-scopes-ht reusing?)
  composer?
  (composition           comp-composition)
  (slot-table            composer-slot-table)
  (change-list           composer-change-list)
  (frame-observer        comp-frame-observer)
  (reader                comp-reader                set-comp-reader!)
  (composing?            composer-composing?        set-comp-composing?!)
  (inserting?            composer-inserting?        set-comp-inserting?!)
  (insert-depth          comp-insert-depth          set-comp-insert-depth!)
  (insert-table          comp-insert-table          set-comp-insert-table!)
  (insert-writer         comp-insert-writer         set-comp-insert-writer!)
  (insert-parent-anchor  comp-insert-parent-anchor  set-comp-insert-parent-anchor!)
  (insert-before-anchor  comp-insert-before-anchor  set-comp-insert-before-anchor!)
  (insert-root-group     comp-insert-root-group     set-comp-insert-root-group!)
  (node-index            comp-node-index            set-comp-node-index!)
  (node-index-stack      comp-node-index-stack      set-comp-node-index-stack!)
  (force-recompose?      comp-force-recompose?      set-comp-force-recompose?!)
  (current-locals        comp-current-locals        set-comp-current-locals!)
  (current-scope         comp-current-scope         set-comp-current-scope!)
  (dirty-ancestors-ht    comp-dirty-ancestors-ht    set-comp-dirty-ancestors-ht!)
  (reconcile-stack       comp-reconcile-stack       set-comp-reconcile-stack!)
  (abandoned-on-fail     comp-abandoned-on-fail     set-comp-abandoned-on-fail!)
  (forgotten-on-commit   comp-forgotten-on-commit   set-comp-forgotten-on-commit!)
  (new-scopes-on-fail    comp-new-scopes-on-fail    set-comp-new-scopes-on-fail!)
  (removed-scopes-on-commit comp-removed-scopes-on-commit set-comp-removed-scopes-on-commit!)
  (local-overrides       comp-local-overrides       set-comp-local-overrides!)
  (group-node-deltas     comp-group-node-deltas     set-comp-group-node-deltas!)
  (pending-frame-scopes  comp-pending-frame-scopes  set-comp-pending-frame-scopes!)
  (recompose-count       comp-recompose-count       set-comp-recompose-count!)
  (skip-count            composer-skip-count        set-comp-skip-count!)
  (active-restart-group  comp-active-restart-group  set-comp-active-restart-group!)
  (active-restart-anchor comp-active-restart-anchor set-comp-active-restart-anchor!)
  (active-restart-scope    comp-active-restart-scope  set-comp-active-restart-scope!)
  (active-scope-cells      comp-active-scope-cells    set-comp-active-scope-cells!)
  (staged-local-deps       comp-staged-local-deps     set-comp-staged-local-deps!)
  (midframe-dirtied-scopes comp-midframe-dirtied-scopes set-comp-midframe-dirtied-scopes!)
  (removed-scopes-ht       comp-removed-scopes-ht     set-comp-removed-scopes-ht!)
  (reusing?                comp-reusing?              set-comp-reusing?!))

(define-hot-record-type <composition>
  (%make-composition applier-impl applier-state slot-table change-list frame-observer
                     composer lock dirty-box content-thunk mounted? disposed? applying?
                     root-scope pending-scopes pending-ht
                     frame-count applied-ops-count
                     parent-locals deactivated? reactivating? on-dirty)
  composition?
  (applier-impl      cmp-applier-impl)
  (applier-state     cmp-applier-state)
  (slot-table        composition-slot-table)
  (change-list       cmp-change-list)
  (frame-observer    composition-frame-observer)
  (composer          composition-composer  set-cmp-composer!)
  (lock              cmp-lock)
  (dirty-box         cmp-dirty-box)
  (content-thunk     cmp-content-thunk     set-cmp-content-thunk!)
  (mounted?          cmp-mounted?          set-cmp-mounted?!)
  (disposed?         composition-disposed? set-cmp-disposed?!)
  (applying?         cmp-applying?         set-cmp-applying?!)
  (root-scope        composition-root-scope set-cmp-root-scope!)
  (pending-scopes    cmp-pending-scopes    set-cmp-pending-scopes!)
  (pending-ht        cmp-pending-ht)
  (frame-count       cmp-frame-count       set-cmp-frame-count!)
  (applied-ops-count cmp-applied-ops-count set-cmp-applied-ops-count!)
  (parent-locals     cmp-parent-locals     set-cmp-parent-locals!)
  (deactivated?      cmp-deactivated?      set-cmp-deactivated?!)
  (reactivating?     cmp-reactivating?     set-cmp-reactivating?!)
  (on-dirty          cmp-on-dirty))

(define (assert-composer who c)
  (unless (composer? c)
    (raise-assertion-error who (format #f "expected <composer>, got ~s" c)))
  (unless (composer-composing? c)
    (raise-assertion-error who "composer operation called outside active Phase-1 composition")))

(define (assert-live-composition who comp)
  (unless (composition? comp)
    (raise-assertion-error who (format #f "expected <composition>, got ~s" comp)))
  (when (composition-disposed? comp)
    (raise-assertion-error who "composition has already been disposed")))

(define (assert-not-reentrant-composition! who comp)
  (let ((c (composition-composer comp)))
    (when (and c (composer-composing? c))
      (raise-assertion-error who
                             "cannot invoke composition lifecycle operation re-entrantly during Phase-1 composition"))
    (when (cmp-applying? comp)
      (raise-assertion-error who
                             "cannot invoke composition lifecycle operation re-entrantly during Phase-2 commit"))))

(define (run-isolated-callbacks! items proc)
  ;; Invokes (proc item) for every item in `items`, isolating exceptions so remaining
  ;; items always execute. Returns the first raised exception or #f (F-09).
  (let ((first-ex #f))
    (for-each
     (lambda (item)
       (with-exception-handler
         (lambda (ex)
           (unless first-ex
             (set! first-ex ex)))
         (lambda ()
           (proc item))
         #:unwind? #t))
     items)
    first-ex))

(define (partition-same-pass-remember-holders raw-remembers raw-forgets)
  ;; If the exact same <remember-holder> instance is both remembered and forgotten
  ;; in the same pass, route it to on-abandoned! instead of on-remembered! + on-forgotten! (F-09).
  (if (or (null? raw-remembers) (null? raw-forgets))
      (values '() raw-forgets raw-remembers)
      (let ((same-abn (filter (lambda (h) (memq h raw-remembers)) raw-forgets))
            (forgets  (filter (lambda (h) (not (memq h raw-remembers))) raw-forgets))
            (rems     (filter (lambda (h) (not (memq h raw-forgets))) raw-remembers)))
        (values same-abn forgets rems))))

(define (current-composer)
  (or (fluid-ref %current-composer-fluid)
      (raise-assertion-error 'current-composer
                             "no active <composer> in current dynamic extent")))

(define (composer-reusing? c)
  (unless (composer? c)
    (raise-assertion-error 'composer-reusing? (format #f "expected <composer>, got ~s" c)))
  (and (composer-composing? c)
       (comp-reusing? c)))

(define (composition-deactivated? comp)
  (unless (composition? comp)
    (raise-assertion-error 'composition-deactivated? (format #f "expected <composition>, got ~s" comp)))
  (cmp-deactivated? comp))

(define (composition-parent-locals comp)
  (unless (composition? comp)
    (raise-assertion-error 'composition-parent-locals (format #f "expected <composition>, got ~s" comp)))
  (cmp-parent-locals comp))

(define (composer-skipping? c)
  (unless (composer? c)
    (raise-assertion-error 'composer-skipping? (format #f "expected <composer>, got ~s" c)))
  (and (composer-composing? c)
       (not (composer-inserting? c))
       (composer-can-skip-restart-group? c)))

;;; ============================================================================
;;; 3. Composition & RecomposeScope Lifecycle
;;; ============================================================================

(define (composition-enqueue-scope! comp scope)
  (let ((newly-dirty? #f))
    (with-nonblocking-lock (cmp-lock comp)
      (lambda ()
        (when (and (not (composition-disposed? comp))
                   (not (cmp-deactivated? comp))
                   (recompose-scope? scope)
                   (recompose-scope-valid? scope))
          (set-rs-dirty?! scope #t)
          (when (eq? (atomic-box-compare-and-swap! (cmp-dirty-box comp) #f #t) #f)
            (set! newly-dirty? #t))
          (unless (hashq-ref (cmp-pending-ht comp) scope)
            (hashq-set! (cmp-pending-ht comp) scope #t)
            (set-cmp-pending-scopes! comp (cons scope (cmp-pending-scopes comp)))))))
    (when newly-dirty?
      (let ((cb (cmp-on-dirty comp)))
        (when cb (cb 'recompose))))))

(define (recompose-scope-invalidate! scope)
  (unless (recompose-scope? scope)
    (raise-assertion-error 'recompose-scope-invalidate!
                           (format #f "expected <recompose-scope>, got ~s" scope)))
  (when (recompose-scope-valid? scope)
    (let ((comp (rs-composition scope)))
      (when comp
        (composition-enqueue-scope! comp scope))))
  #t)

(define* (make-composition #:key
                           (applier %tree-applier)
                           (applier-state #f)
                           (on-dirty! #f))
  (unless (implements? applier %applier-contract)
    (raise-assertion-error 'make-composition
                           (format #f "applier ~s does not implement %applier-contract" applier)))
  (when (and on-dirty! (not (procedure? on-dirty!)))
    (raise-assertion-error 'make-composition "on-dirty! must be #f or a procedure"))
  (let* ((astate (or applier-state
                     (if (eq? applier %tree-applier)
                         (make-tree-applier-state)
                         (raise-assertion-error 'make-composition
                                                "applier-state is required for custom applier"))))
         (tbl (make-slot-table))
         (cl (make-change-list))
         (dbox (make-atomic-box #f))
         (comp #f)
         (fobs (make-frame-snapshot-observer
                #:on-dirty! (lambda (ph)
                              (unless (and comp (or (composition-disposed? comp)
                                                    (cmp-deactivated? comp)))
                                (if (eq? ph 'recompose)
                                    (when (eq? (atomic-box-compare-and-swap! dbox #f #t) #f)
                                      (when on-dirty!
                                        (on-dirty! 'recompose)))
                                    (when on-dirty!
                                      (on-dirty! ph)))))))
         (new-comp (%make-composition applier astate tbl cl fobs
                                      #f (make-nonblocking-lock) dbox
                                      #f #f #f #f #f '() (make-hash-table 16)
                                      0 0
                                      %empty-locals-map #f #f on-dirty!))
         (c (%make-composer new-comp tbl cl fobs
                            #f #f #f 0
                            #f #f #f #f 0
                            0 '()
                            #f %empty-locals-map #f
                            #f '()
                            '() '()
                            '() '()
                            #f #f '()
                            0 0 -1 #f #f
                            '() '() '() #f #f)))
    (set! comp new-comp)
    (set-cmp-composer! comp c)
    (frame-observer-start! fobs)
    comp))

(define (composition-root comp)
  (assert-live-composition 'composition-root comp)
  (let ((cur-fn (contract-ref (cmp-applier-impl comp) 'current-node)))
    (cur-fn (cmp-applier-state comp))))

(define (composition-stats comp)
  (unless (composition? comp)
    (raise-assertion-error 'composition-stats (format #f "expected <composition>, got ~s" comp)))
  (let ((c (composition-composer comp)))
    `((frame-count . ,(cmp-frame-count comp))
      (recompose-count . ,(comp-recompose-count c))
      (skip-count . ,(composer-skip-count c))
      (applied-ops-count . ,(cmp-applied-ops-count comp)))))

(define (composition-peek-pending-work? comp)
  ;; Pure non-mutating check safe for (guixmacs inspect).
  (unless (composition? comp)
    (raise-assertion-error 'composition-peek-pending-work?
                           (format #f "expected <composition>, got ~s" comp)))
  (and (not (composition-disposed? comp))
       (not (cmp-deactivated? comp))
       (or (and (not (cmp-mounted? comp)) (procedure? (cmp-content-thunk comp)))
           (pair? (cmp-pending-scopes comp))
           (frame-observer-phase-dirty? (composition-frame-observer comp) 'recompose))))

(define (composition-has-pending-work? comp)
  (unless (composition? comp)
    (raise-assertion-error 'composition-has-pending-work?
                           (format #f "expected <composition>, got ~s" comp)))
  (if (or (composition-disposed? comp)
          (cmp-deactivated? comp))
      #f
      (begin
        (when (snapshot-has-pending-changes? (global-snapshot))
          (snapshot-send-apply-notifications!))
        (composition-peek-pending-work? comp))))

(define (composition-deactivate! comp)
  (assert-live-composition 'composition-deactivate! comp)
  (assert-not-reentrant-composition! 'composition-deactivate! comp)
  (if (cmp-deactivated? comp)
      #f
      (let* ((fobs (composition-frame-observer comp))
             (tbl (composition-slot-table comp))
             (holders '()))
        ;; F-14e: Stop & clear fobs BEFORE flushing pending global writes so
        ;; pending notifications never fire on-dirty! on a deactivating composition.
        (frame-observer-stop! fobs)
        (frame-observer-clear! fobs)
        (when (snapshot-has-pending-changes? (global-snapshot))
          (snapshot-send-apply-notifications!))
        (with-nonblocking-lock (cmp-lock comp)
          (lambda ()
            (set-cmp-pending-scopes! comp '())
            (hash-clear! (cmp-pending-ht comp))
            (atomic-box-set! (cmp-dirty-box comp) #f)))
        (unless (slot-table-empty? tbl)
          (let ((gc (slot-table-group-count tbl)))
            (do ((g 0 (+ g 1))) ((>= g gc))
              (let ((sc (slot-table-owned-recompose-scope-at tbl g)))
                (when sc
                  (set-rs-dirty?! sc #f)
                  (detach-scope-local-deps! sc)))
              (when (and (slot-table-group-has-aux? tbl g)
                         (eq? (slot-table-group-aux tbl g) %remember-group-tag))
                (let ((uc (slot-table-group-user-slot-count tbl g)))
                  (when (>= uc 2)
                    (let ((s1 (slot-table-group-user-slot-at tbl g 1)))
                      (when (remember-holder? s1)
                        (set! holders (cons s1 holders)))))
                  (when (>= uc 1)
                    (slot-table-set-group-user-slot-at! tbl g 0 %slot-empty))
                  (when (>= uc 2)
                    (slot-table-set-group-user-slot-at! tbl g 1 %slot-empty)))))))
        (set-cmp-reactivating?! comp #f)
        (set-cmp-deactivated?! comp #t)
        (let ((first-ex
               (run-isolated-callbacks!
                holders
                (lambda (h)
                  (let ((fn (ro-on-forgotten (rh-observer h))))
                    (when fn (fn)))))))
          (when first-ex
            (raise-exception first-ex)))
        #t)))

(define (composition-set-content! comp thunk)
  (assert-live-composition 'composition-set-content! comp)
  (assert-not-reentrant-composition! 'composition-set-content! comp)
  (unless (procedure? thunk)
    (raise-assertion-error 'composition-set-content!
                           (format #f "expected procedure, got ~s" thunk)))
  (if (not (cmp-deactivated? comp))
      (begin
        (set-cmp-content-thunk! comp thunk)
        (atomic-box-set! (cmp-dirty-box comp) #t)
        (when (cmp-mounted? comp)
          (let ((rs (composition-root-scope comp)))
            (when rs (recompose-scope-invalidate! rs))))
        (composition-recompose! comp))
      (let ((prev-thunk (cmp-content-thunk comp))
            (was-mounted? (cmp-mounted? comp))
            (fobs (composition-frame-observer comp)))
        (call-with-eval-cleanup
          (lambda ()
            (let ((phase2-committed? (if was-mounted?
                                         (not (cmp-reactivating? comp))
                                         (cmp-mounted? comp))))
              (unless phase2-committed?
                (set-cmp-reactivating?! comp #f)
                (set-cmp-deactivated?! comp #t)
                (set-cmp-content-thunk! comp prev-thunk)
                (frame-observer-stop! fobs)
                (frame-observer-clear! fobs)
                (with-nonblocking-lock (cmp-lock comp)
                  (lambda ()
                    (set-cmp-pending-scopes! comp '())
                    (hash-clear! (cmp-pending-ht comp))
                    (atomic-box-set! (cmp-dirty-box comp) #f)
                    (let ((rs (composition-root-scope comp)))
                      (when rs (set-rs-dirty?! rs #f))))))))
          (lambda ()
            (set-cmp-deactivated?! comp #f)
            (set-cmp-content-thunk! comp thunk)
            (frame-observer-start! fobs)
            (when was-mounted?
              (set-cmp-reactivating?! comp #t))
            (atomic-box-set! (cmp-dirty-box comp) #t)
            (when was-mounted?
              (let ((rs (composition-root-scope comp)))
                (when rs (recompose-scope-invalidate! rs))))
            (composition-recompose! comp))))))

(define (composition-set-content-with-reuse! comp thunk)
  (assert-live-composition 'composition-set-content-with-reuse! comp)
  (assert-not-reentrant-composition! 'composition-set-content-with-reuse! comp)
  (unless (procedure? thunk)
    (raise-assertion-error 'composition-set-content-with-reuse!
                           (format #f "expected procedure, got ~s" thunk)))
  (when (and (cmp-mounted? comp) (not (cmp-deactivated? comp)))
    (composition-deactivate! comp))
  (composition-set-content! comp thunk))

(define (slot-table-owned-recompose-scope-at tbl g)
  (and (slot-table-group-has-aux? tbl g)
       (let ((aux (slot-table-group-aux tbl g)))
         (and (recompose-scope? aux)
              (let ((anc (recompose-scope-anchor aux)))
                (and (slot-anchor-valid? tbl anc)
                     (= (slot-anchor->group-index tbl anc) g)
                     aux))))))

(define (collect-owned-lifecycle-in-subtree tbl g)
  ;; Returns (values pre-order-remember-holders pre-order-scopes) owned strictly by subtree [g, g+size).
  (let* ((end-g (+ g (slot-table-group-size tbl g)))
         (holders (slot-table-collect-slots-in-group tbl g remember-holder?)))
    (let loop ((cur g) (scs '()))
      (if (>= cur end-g)
          (values holders (reverse scs))
          (let ((sc (slot-table-owned-recompose-scope-at tbl cur)))
            (loop (+ cur 1) (if sc (cons sc scs) scs)))))))

(define (composable-procedure-key proc)
  (unless (procedure? proc)
    (raise-assertion-error 'composable-procedure-key
                           (format #f "expected procedure, got ~s" proc)))
  (procedure-property proc 'guixmacs-composable-key))

(define (composition-invalidate-all! comp)
  ;; Invalidates every live owned <recompose-scope> in SlotTable so all composables
  ;; re-execute on the next frame even when their call arguments are unchanged (F-05).
  (assert-live-composition 'composition-invalidate-all! comp)
  (let ((tbl (composition-slot-table comp))
        (rs (composition-root-scope comp)))
    (when rs
      (recompose-scope-invalidate! rs))
    (unless (slot-table-empty? tbl)
      (let ((gc (slot-table-group-count tbl)))
        (do ((g 0 (+ g 1))) ((>= g gc))
          (let ((sc (slot-table-owned-recompose-scope-at tbl g)))
            (when (and sc (recompose-scope-valid? sc))
              (recompose-scope-invalidate! sc)))))))
  #t)

(define (composition-invalidate-groups-with-key! comp key)
  ;; Invalidates the nearest owning <recompose-scope> for every group matching `key` (F-05).
  (assert-live-composition 'composition-invalidate-groups-with-key! comp)
  (unless (and (integer? key) (exact? key))
    (raise-assertion-error 'composition-invalidate-groups-with-key!
                           (format #f "expected exact integer key, got ~s" key)))
  (let ((tbl (composition-slot-table comp))
        (hit? #f))
    (unless (slot-table-empty? tbl)
      (let ((gc (slot-table-group-count tbl)))
        (do ((g 0 (+ g 1))) ((>= g gc))
          (when (= (slot-table-group-key tbl g) key)
            (let find-sc ((cur g))
              (when (>= cur 0)
                (let ((sc (slot-table-owned-recompose-scope-at tbl cur)))
                  (if (and sc (recompose-scope-valid? sc))
                      (begin
                        (set! hit? #t)
                        (recompose-scope-invalidate! sc))
                      (find-sc (slot-table-group-parent tbl cur))))))))))
    hit?))

(define (detach-scope-local-deps! scope)
  (let ((deps (rs-local-deps scope)))
    (when (pair? deps)
      (for-each (lambda (cell)
                  (hashq-remove! (lc-readers-ht cell) scope))
                deps)
      (set-rs-local-deps! scope '()))))

(define (composition-dispose! comp)
  (unless (composition? comp)
    (raise-assertion-error 'composition-dispose!
                           (format #f "expected <composition>, got ~s" comp)))
  (assert-not-reentrant-composition! 'composition-dispose! comp)
  (unless (composition-disposed? comp)
    (set-cmp-disposed?! comp #t)
    (let* ((fobs (composition-frame-observer comp))
           (tbl (composition-slot-table comp))
           (cl (cmp-change-list comp)))
      (frame-observer-stop! fobs)
      ;; Collect all owned <remember-holder>s & <recompose-scope>s in table before resetting (F-03/F-09).
      (let ((holders '())
            (scopes '())
            (first-ex #f))
        (unless (slot-table-empty? tbl)
          (let ((gc (slot-table-group-count tbl)))
            (let lp ((g 0))
              (when (< g gc)
                (call-with-values
                  (lambda () (collect-owned-lifecycle-in-subtree tbl g))
                  (lambda (h-list sc-list)
                    (for-each (lambda (h) (set! holders (cons h holders))) h-list)
                    (for-each (lambda (s) (set! scopes (cons s scopes))) sc-list)))
                (lp (+ g (slot-table-group-size tbl g)))))))
        (call-with-eval-cleanup
          (lambda ()
            (change-list-clear! cl)
            (slot-table-reset! tbl)
            (let ((clear-fn (contract-ref (cmp-applier-impl comp) 'clear!)))
              (clear-fn (cmp-applier-state comp)))
            (set-cmp-pending-scopes! comp '())
            (hash-clear! (cmp-pending-ht comp))
            (atomic-box-set! (cmp-dirty-box comp) #f)
            (set-cmp-root-scope! comp #f)
            (set-cmp-mounted?! comp #f)
            (set-cmp-deactivated?! comp #f)
            (set-cmp-reactivating?! comp #f)
            (set-cmp-parent-locals! comp %empty-locals-map))
          (lambda ()
            (for-each (lambda (sc)
                        (set-rs-valid?! sc #f)
                        (set-rs-dirty?! sc #f)
                        (detach-scope-local-deps! sc)
                        (frame-observer-clear-scope! fobs sc))
                      scopes)
            ;; Fire on-forgotten! in reverse LIFO order with per-observer exception isolation (F-09).
            (set! first-ex
                  (run-isolated-callbacks!
                   holders
                   (lambda (h)
                     (let ((fn (ro-on-forgotten (rh-observer h))))
                       (when fn (fn))))))))
        (when first-ex
          (raise-exception first-ex)))))
  #t)

;;; ============================================================================
;;; 4. Core Composer Tree Walk & Keyed Reconciler (Phase 1)
;;; ============================================================================

(define (record-group-node-delta! c g delta)
  ;; An is-node? group always contributes a constant 1 effective node to its parent
  ;; regardless of internal child additions/removals, so stop before recording on it (F-01).
  (when (and (not (= delta 0)) (>= g 0))
    (let ((tbl (composer-slot-table c)))
      (unless (slot-table-group-is-node? tbl g)
        (let ((ht (or (comp-group-node-deltas c)
                      (let ((t (make-hash-table 8)))
                        (set-comp-group-node-deltas! c t)
                        t))))
          (let loop ((cur g))
            (when (and (>= cur 0) (not (slot-table-group-is-node? tbl cur)))
              (hashv-set! ht cur (+ (or (hashv-ref ht cur) 0) delta))
              (loop (slot-table-group-parent tbl cur)))))))))

(define (virt-sum-nodes-before virt pos)
  (let loop ((xs virt) (i 0) (acc 0))
    (if (or (null? xs) (>= i pos))
        acc
        (loop (cdr xs) (+ i 1) (+ acc (ve-nodes (car xs)))))))

(define (virt-insert-at xs pos elem)
  (let loop ((rest xs) (i 0) (acc '()))
    (if (= i pos)
        (append (reverse acc) (cons elem rest))
        (loop (cdr rest) (+ i 1) (cons (car rest) acc)))))

(define (virt-move-entry xs from to)
  (if (= from to)
      xs
      (let ((target (list-ref xs from)))
        (let rm ((rest xs) (i 0) (acc '()))
          (if (null? rest)
              (virt-insert-at (reverse acc) to target)
              (rm (cdr rest) (+ i 1) (if (= i from) acc (cons (car rest) acc))))))))

(define (find-unclaimed-matching-virt tbl virt start-pos key has-objkey? objkey expected-user-slots)
  (let loop ((rest (list-tail virt start-pos)) (idx start-pos))
    (cond
     ((null? rest) #f)
     ((let ((e (car rest)))
        (and (ve-old? e)
             (not (ve-claimed? e))
             (= (ve-key e) key)
             (eq? (ve-has-objkey? e) has-objkey?)
             (or (not has-objkey?) (equal? (ve-objkey e) objkey))
             (or (not expected-user-slots)
                 (= (slot-table-group-user-slot-count tbl (ve-group-idx e))
                    expected-user-slots))))
      (cons idx (car rest)))
     (else (loop (cdr rest) (+ idx 1))))))

(define (queue-group-removal! c g applier-idx)
  ;; Phase 1 read-only scan of removed subtree g: collects owned RememberObservers &
  ;; RecomposeScopes, records removed scopes in removed-scopes-ht (F-02/F-03),
  ;; and emits OP_REMOVE_GROUP onto ChangeList.
  (let* ((tbl (composer-slot-table c))
         (cl (composer-change-list c))
         (anc (slot-table-anchor tbl g))
         (nodes (slot-table-group-effective-node-count tbl g))
         (d (let ((ht (comp-group-node-deltas c)))
              (if ht (or (hashv-ref ht g) 0) 0)))
         (eff-nodes (max 0 (+ nodes d))))
    (call-with-values
      (lambda () (collect-owned-lifecycle-in-subtree tbl g))
      (lambda (obs-list sc-list)
        (for-each
         (lambda (obs)
           (set-comp-forgotten-on-commit! c (cons obs (comp-forgotten-on-commit c))))
         obs-list)
        (when (pair? sc-list)
          (let ((rht (or (comp-removed-scopes-ht c)
                         (let ((t (make-hash-table 8)))
                           (set-comp-removed-scopes-ht! c t)
                           t))))
            (for-each
             (lambda (sc)
               (hashq-set! rht sc #t)
               (set-comp-removed-scopes-on-commit!
                c (cons sc (comp-removed-scopes-on-commit c))))
             sc-list)))))
    (emit-remove-group! cl anc
                        #:applier-index (if (> eff-nodes 0) applier-idx -1)
                        #:applier-count eff-nodes)
    eff-nodes))

(define (start-reconcile-frame-for-parent! c)
  ;; Builds a <reconcile-frame> over all remaining unread direct children of (reader-parent r).
  (let* ((r (comp-reader c))
         (tbl (composer-slot-table c))
         (p (reader-parent r))
         (g0 (reader-current-group r))
         (end-g (reader-current-end r))
         (p-anc (and (>= p 0) (slot-table-anchor tbl p)))
         (delta-ht (comp-group-node-deltas c))
         (entries
          (let loop ((g g0) (acc '()))
            (if (>= g end-g)
                (reverse acc)
                (let* ((sz (slot-table-group-size tbl g))
                       (k (slot-table-group-key tbl g))
                       (has-ok? (slot-table-group-has-object-key? tbl g))
                       (ok (and has-ok? (slot-table-group-object-key tbl g)))
                       (base-n (slot-table-group-effective-node-count tbl g))
                       (dn (if delta-ht (or (hashv-ref delta-ht g) 0) 0))
                       (anc (slot-table-anchor tbl g)))
                  (loop (+ g sz)
                        (cons (%make-virt-entry #t g anc k has-ok? ok (max 0 (+ base-n dn)) #f)
                              acc))))))
         (rf (%make-reconcile-frame p p-anc (comp-node-index c) entries 0 end-g)))
    (set-comp-reconcile-stack! c (cons rf (comp-reconcile-stack c)))
    rf))

(define (composer-enter-child-group! c key has-objkey? objkey is-node? node-factory has-aux? aux-val descend-applier? expected-user-slots)
  ;; Returns 'inserted, 'matched, or a 1-element node-box when inserting a node group (F-07).
  ;; Fast path when not inserting and not reconciling allocates 0 bytes!
  (if (composer-inserting? c)
      (let ((w (comp-insert-writer c)))
        (if is-node?
            (let ((itbl (comp-insert-table c))
                  (nbox (vector %slot-empty)))
              (writer-start-node-group! w %slot-empty
                                        #:key key
                                        #:object-key (if has-objkey? objkey %slot-empty)
                                        #:aux (if has-aux? aux-val %slot-empty))
              (emit-insert-node-fixup! (composer-change-list c)
                                       (comp-node-index c)
                                       #f
                                       #:bottom-up? #f
                                       #:descend? descend-applier?
                                       #:factory node-factory
                                       #:node-box nbox
                                       #:target-table itbl
                                       #:target-group-idx (writer-parent w))
              (when descend-applier?
                (set-comp-node-index-stack! c (cons (comp-node-index c) (comp-node-index-stack c)))
                (set-comp-node-index! c 0))
              (set-comp-insert-depth! c (+ (comp-insert-depth c) 1))
              nbox)
            (begin
              (writer-start-group! w key
                                   #:object-key (if has-objkey? objkey %slot-empty)
                                   #:aux (if has-aux? aux-val %slot-empty))
              (set-comp-insert-depth! c (+ (comp-insert-depth c) 1))
              'inserted)))
      (let* ((r (comp-reader c))
             (rs (comp-reconcile-stack c))
             (p (reader-parent r)))
        (if (and (pair? rs) (= (rf-parent-g (car rs)) p))
            ;; Already in reconcile mode for parent p.
            (composer-enter-reconcile-child! c (car rs) key has-objkey? objkey
                                             is-node? node-factory has-aux? aux-val
                                             descend-applier? expected-user-slots)
            ;; Fast path: check sequential in-order match at current reader position.
            (let ((g (reader-current-group r)))
              (if (and (< g (reader-current-end r))
                       (= (reader-group-key r g) key)
                       (eq? (reader-group-has-object-key? r g) has-objkey?)
                       (or (not has-objkey?)
                           (equal? (reader-group-object-key r g) objkey))
                       (or (not expected-user-slots)
                           (= (reader-user-slot-count r g) expected-user-slots)))
                  (begin
                    (reader-start-group! r)
                    (when (and is-node? descend-applier?)
                      (emit-applier-down! (composer-change-list c) (reader-group-node r g))
                      (set-comp-node-index-stack! c (cons (comp-node-index c) (comp-node-index-stack c)))
                      (set-comp-node-index! c 0))
                    'matched)
                  ;; Mismatch: enter reconcile mode for parent p!
                  (let ((rf (start-reconcile-frame-for-parent! c)))
                    (composer-enter-reconcile-child! c rf key has-objkey? objkey
                                                     is-node? node-factory has-aux? aux-val
                                                     descend-applier? expected-user-slots))))))))

(define (composer-enter-reconcile-child! c rf key has-objkey? objkey is-node? node-factory has-aux? aux-val descend-applier? expected-user-slots)
  (let* ((virt (rf-virt rf))
         (cpos (rf-cursor-pos rf))
         (hit (find-unclaimed-matching-virt (composer-slot-table c) virt cpos
                                            key has-objkey? objkey expected-user-slots)))
    (if hit
        ;; Claim matching old group (moving it into cursor-pos if out of order).
        (let* ((cur-pos (car hit))
               (entry (cdr hit))
               (base-ni (rf-base-node-idx rf))
               (to-ni (+ base-ni (virt-sum-nodes-before virt cpos))))
          (set-ve-claimed?! entry #t)
          (when (> cur-pos cpos)
            (let* ((from-ni (+ base-ni (virt-sum-nodes-before virt cur-pos)))
                   (cnt (ve-nodes entry))
                   (before-entry (list-ref virt cpos))
                   (before-anc (ve-anchor before-entry)))
              (emit-move-group! (composer-change-list c)
                                (rf-parent-anchor rf)
                                before-anc
                                (ve-anchor entry)
                                #:applier-from (if (> cnt 0) from-ni -1)
                                #:applier-to to-ni
                                #:applier-count cnt)
              (set-rf-virt! rf (virt-move-entry virt cur-pos cpos))))
          (set-comp-node-index! c to-ni)
          (let ((r (comp-reader c))
                (g (ve-group-idx entry)))
            (reader-reposition! r g)
            (reader-start-group! r)
            (when (and is-node? descend-applier?)
              (emit-applier-down! (composer-change-list c) (reader-group-node r g))
              (set-comp-node-index-stack! c (cons (comp-node-index c) (comp-node-index-stack c)))
              (set-comp-node-index! c 0)))
          'matched)
        ;; Unseen child: insert via scratch insert-table before virt[cpos] (or end of parent).
        (let* ((base-ni (rf-base-node-idx rf))
               (ins-ni (+ base-ni (virt-sum-nodes-before virt cpos)))
               (before-anc (if (< cpos (length virt))
                               (ve-anchor (list-ref virt cpos))
                               #f))
               (itbl (make-slot-table #:initial-groups 8 #:initial-slots 16))
               (iw (open-slot-writer itbl)))
          (set-comp-node-index! c ins-ni)
          (set-comp-inserting?! c #t)
          (set-comp-insert-depth! c 1)
          (set-comp-insert-table! c itbl)
          (set-comp-insert-writer! c iw)
          (set-comp-insert-parent-anchor! c (rf-parent-anchor rf))
          (set-comp-insert-before-anchor! c before-anc)
          (set-comp-insert-root-group! c 0)
          (if is-node?
              (let ((nbox (vector %slot-empty)))
                (writer-start-node-group! iw %slot-empty
                                          #:key key
                                          #:object-key (if has-objkey? objkey %slot-empty)
                                          #:aux (if has-aux? aux-val %slot-empty))
                (emit-insert-node-fixup! (composer-change-list c)
                                         ins-ni
                                         #f
                                         #:bottom-up? #f
                                         #:descend? descend-applier?
                                         #:factory node-factory
                                         #:node-box nbox
                                         #:target-table itbl
                                         #:target-group-idx (writer-parent iw))
                (when descend-applier?
                  (set-comp-node-index-stack! c (cons ins-ni (comp-node-index-stack c)))
                  (set-comp-node-index! c 0))
                nbox)
              (begin
                (writer-start-group! iw key
                                     #:object-key (if has-objkey? objkey %slot-empty)
                                     #:aux (if has-aux? aux-val %slot-empty))
                'inserted))))))

(define (finalize-parent-children-before-exit! c)
  ;; Removes any trailing or unclaimed old children of (reader-parent r).
  (let* ((r (comp-reader c))
         (p (reader-parent r))
         (rs (comp-reconcile-stack c)))
    (cond
     ((and (pair? rs) (= (rf-parent-g (car rs)) p))
      (let* ((rf (car rs))
             (virt (rf-virt rf))
             (cpos (rf-cursor-pos rf))
             (rem (list-tail virt cpos))
             (cur-ni (+ (rf-base-node-idx rf) (virt-sum-nodes-before virt cpos)))
             (removed-nodes 0))
        (set-comp-reconcile-stack! c (cdr rs))
        (for-each
         (lambda (e)
           (when (ve-old? e)
             (let ((rn (queue-group-removal! c (ve-group-idx e) cur-ni)))
               (set! removed-nodes (+ removed-nodes rn)))))
         rem)
        (when (and (>= p 0) (> removed-nodes 0))
          (record-group-node-delta! c p (- removed-nodes)))
        (set-comp-node-index! c cur-ni)
        ;; Restore reader to p's end so reader-end-group! exits p cleanly.
        (let ((end-g (rf-old-end rf)))
          (reader-reposition! r p)
          (reader-start-group! r)
          ;; Fast-forward reader to end-g without re-visiting children.
          (let skip-lp ()
            (when (< (reader-current-group r) end-g)
              (reader-skip-group! r)
              (skip-lp))))))
     ((and (>= p 0) (not (reader-at-group-end? r)))
      ;; Trailing unread children at the end of p (no prior mismatch).
      (let ((cur-ni (comp-node-index c))
            (removed-nodes 0))
        (let lp ()
          (unless (reader-at-group-end? r)
            (let* ((t (reader-current-group r))
                   (rn (queue-group-removal! c t cur-ni)))
              (set! removed-nodes (+ removed-nodes rn))
              (reader-skip-group! r)
              (lp))))
        (when (> removed-nodes 0)
          (record-group-node-delta! c p (- removed-nodes))))))))

(define (composer-exit-child-group! c is-node? node-box-or-node descended-applier? start-node-index)
  (if (composer-inserting? c)
      (let* ((iw (comp-insert-writer c))
             (eff-nodes (writer-end-group! iw))
             (depth (- (comp-insert-depth c) 1)))
        (when is-node?
          (let ((parent-ni (if descended-applier?
                               (let ((top (car (comp-node-index-stack c))))
                                 (set-comp-node-index-stack! c (cdr (comp-node-index-stack c)))
                                 (emit-ups! (composer-change-list c) 1)
                                 top)
                               (comp-node-index c))))
            (emit-insert-node-fixup! (composer-change-list c)
                                     parent-ni
                                     #f
                                     #:bottom-up? #t
                                     #:descend? #f
                                     #:node-box node-box-or-node)
            (set-comp-node-index! c (+ parent-ni 1))))
        (set-comp-insert-depth! c depth)
        (when (= depth 0)
          (let ((itbl (comp-insert-table c))
                (p-anc (comp-insert-parent-anchor c))
                (b-anc (comp-insert-before-anchor c))
                (rgrp (comp-insert-root-group c)))
            (close-slot-writer! iw)
            (emit-insert-slots! (composer-change-list c) p-anc b-anc itbl rgrp)
            (set-comp-inserting?! c #f)
            (set-comp-insert-table! c #f)
            (set-comp-insert-writer! c #f)
            (set-comp-insert-parent-anchor! c #f)
            (set-comp-insert-before-anchor! c #f)
            ;; If enclosing parent is in reconcile mode, record newly inserted entry in virt!
            (let ((rs (comp-reconcile-stack c))
                  (r (comp-reader c)))
              (when (and r (pair? rs) (= (rf-parent-g (car rs)) (reader-parent r)))
                (let* ((rf (car rs))
                       (cpos (rf-cursor-pos rf))
                       (new-e (%make-virt-entry #f -1 #f 0 #f #f eff-nodes #t)))
                  (set-rf-virt! rf (virt-insert-at (rf-virt rf) cpos new-e))
                  (set-rf-cursor-pos! rf (+ cpos 1))
                  (set-comp-node-index! c (+ (rf-base-node-idx rf)
                                             (virt-sum-nodes-before (rf-virt rf) (+ cpos 1)))))
                (when (and (> eff-nodes 0) (>= (rf-parent-g (car rs)) 0))
                  (record-group-node-delta! c (rf-parent-g (car rs)) eff-nodes)))))))
      ;; Update mode exit.
      (begin
        (finalize-parent-children-before-exit! c)
        (let* ((r (comp-reader c))
               (new-eff (if is-node?
                            1
                            (- (comp-node-index c) start-node-index))))
          (when is-node?
            (if descended-applier?
                (let ((parent-ni (car (comp-node-index-stack c))))
                  (set-comp-node-index-stack! c (cdr (comp-node-index-stack c)))
                  (emit-ups! (composer-change-list c) 1)
                  (set-comp-node-index! c (+ parent-ni 1)))
                (set-comp-node-index! c (+ (comp-node-index c) 1))))
          (reader-end-group! r)
          ;; If enclosing parent is in reconcile mode, advance cursor-pos & sync virt entry nodes!
          (let ((rs (comp-reconcile-stack c)))
            (when (and (pair? rs) (= (rf-parent-g (car rs)) (reader-parent r)))
              (let* ((rf (car rs))
                     (cpos (rf-cursor-pos rf))
                     (entry (list-ref (rf-virt rf) cpos)))
                (set-ve-nodes! entry new-eff)
                (set-rf-cursor-pos! rf (+ cpos 1))
                (set-comp-node-index! c (+ (rf-base-node-idx rf)
                                           (virt-sum-nodes-before (rf-virt rf) (+ cpos 1)))))))))))

;;; ============================================================================
;;; 5. RestartGroup, Skip Fast Path & Macro Runtime Hooks
;;; ============================================================================

(define composer-start-restart-group!
  (case-lambda
    ((c key)
     (composer-start-restart-group! c key #f))
    ((c key expected-arity)
     ;; Zero-allocation on matched update path!
     (if (composer-inserting? c)
         (let* ((comp (comp-composition c))
                (scope (%make-recompose-scope (atomic-next-id! %next-scope-id-box)
                                              comp #f #f #t #f '())))
           (composer-enter-child-group! c key #f #f #f #f #t scope #f expected-arity)
           (let* ((itbl (comp-insert-table c))
                  (ig (writer-parent (comp-insert-writer c)))
                  (anc (slot-table-anchor itbl ig)))
             (set-rs-anchor! scope anc)
             (set-comp-new-scopes-on-fail! c (cons scope (comp-new-scopes-on-fail c)))
             (set-comp-active-restart-group! c ig)
             (set-comp-active-restart-anchor! c anc)
             (set-comp-active-restart-scope! c scope)
             scope))
         (let ((status (composer-enter-child-group! c key #f #f #f #f #t #f #f expected-arity)))
           (if (eq? status 'inserted)
               ;; Mismatched inside update mode: entered fresh insert-table!
               (let* ((comp (comp-composition c))
                      (scope (%make-recompose-scope (atomic-next-id! %next-scope-id-box)
                                                    comp #f #f #t #f '()))
                      (itbl (comp-insert-table c))
                      (iw (comp-insert-writer c))
                      (ig (writer-parent iw))
                      (anc (slot-table-anchor itbl ig)))
                 (writer-update-aux-at! iw ig scope)
                 (set-rs-anchor! scope anc)
                 (set-comp-new-scopes-on-fail! c (cons scope (comp-new-scopes-on-fail c)))
                 (set-comp-active-restart-group! c ig)
                 (set-comp-active-restart-anchor! c anc)
                 (set-comp-active-restart-scope! c scope)
                 scope)
               ;; Matched in place (0 allocations!):
               (let* ((r (comp-reader c))
                      (g (reader-parent r))
                      (scope (reader-group-aux r g)))
                 (set-comp-active-restart-group! c g)
                 (set-comp-active-restart-anchor! c #f)
                 (set-comp-active-restart-scope! c scope)
                 scope)))))))

(define-inlinable (composer-init-param-slot! c val)
  (writer-append-slot! (comp-insert-writer c) val))

(define-inlinable (composer-read-next-slot! c)
  (reader-next-slot! (comp-reader c)))

(define (composer-update-current-param-slot! c param-idx new-val)
  (let* ((tbl (composer-slot-table c))
         (g (comp-active-restart-group c))
         (anc (or (comp-active-restart-anchor c)
                  (let ((a (slot-table-anchor tbl g)))
                    (set-comp-active-restart-anchor! c a)
                    a))))
    (emit-update-slot! (composer-change-list c) anc param-idx new-val)))

(define (composer-changed? c val)
  ;; General runtime helper comparing val against next user slot (used by manual callers).
  (assert-composer 'composer-changed? c)
  (if (composer-inserting? c)
      (begin
        (writer-append-slot! (comp-insert-writer c) val)
        #t)
      (let* ((r (comp-reader c))
             (g (reader-parent r))
             (user-idx (reader-current-user-slot-offset r)))
        (when (< user-idx 0)
          (raise-assertion-error 'composer-changed?
                                 "no remaining user slot in current group"))
        (let ((old (reader-next-slot! r)))
          (if (and (not (comp-reusing? c)) (equal? old val))
              #f
              (let* ((tbl (composer-slot-table c))
                     (anc (slot-table-anchor tbl g)))
                (unless (equal? old val)
                  (emit-update-slot! (composer-change-list c) anc user-idx val))
                #t))))))

(define (composer-check-params-gt30! c forced? params-vec)
  ;; Sequential fallback for define-composable with > 30 parameters (no bignums).
  (let ((n (vector-length params-vec)))
    (if (composer-inserting? c)
        (begin
          (do ((i 0 (+ i 1))) ((>= i n))
            (writer-append-slot! (comp-insert-writer c) (vector-ref params-vec i)))
          #t)
        (let ((changed? forced?))
          (do ((i 0 (+ i 1))) ((>= i n))
            (let ((v (vector-ref params-vec i))
                  (old (reader-next-slot! (comp-reader c))))
              (unless (equal? v old)
                (set! changed? #t)
                (composer-update-current-param-slot! c i v))))
          changed?))))

(define (subtree-has-pending-scope? tbl g scopes)
  (let ((end-g (+ g (slot-table-group-size tbl g))))
    (let lp ((xs scopes))
      (if (null? xs)
          #f
          (let* ((sc (car xs))
                 (anc (and (recompose-scope? sc) (recompose-scope-anchor sc))))
            (if (and anc
                     (slot-anchor-valid? tbl anc)
                     (let ((sg (slot-anchor->group-index tbl anc)))
                       (and (>= sg g) (< sg end-g))))
                #t
                (lp (cdr xs))))))))

(define (composer-can-skip-restart-group? c)
  ;; Zero-allocation skip predicate checked by define-composable preamble!
  (and (not (composer-inserting? c))
       (not (comp-force-recompose? c))
       (let ((sc (comp-active-restart-scope c)))
         (and (recompose-scope? sc)
              (not (recompose-scope-dirty? sc))
              (let ((ht (comp-dirty-ancestors-ht c)))
                (or (not ht)
                    (not (hashv-ref ht (comp-active-restart-group c)))))
              (or (null? (comp-reconcile-stack c))
                  (null? (comp-pending-frame-scopes c))
                  (not (subtree-has-pending-scope? (composer-slot-table c)
                                                   (comp-active-restart-group c)
                                                   (comp-pending-frame-scopes c))))))))

(define (composer-skip-current-group! c)
  ;; Zero-allocation O(1) subtree skip!
  (let* ((r (comp-reader c))
         (g (reader-parent r))
         (nodes (reader-group-node-count r g)))
    (set-comp-node-index! c (+ (comp-node-index c) nodes))
    (reader-end-group! r)
    (set-comp-skip-count! c (+ (composer-skip-count c) 1))
    ;; If enclosing parent is in reconcile mode, advance its cursor past this skipped child.
    (let ((rs (comp-reconcile-stack c)))
      (when (and (pair? rs) (= (rf-parent-g (car rs)) (reader-parent r)))
        (let* ((rf (car rs))
               (cpos (rf-cursor-pos rf)))
          (set-rf-cursor-pos! rf (+ cpos 1))
          (set-comp-node-index! c (+ (rf-base-node-idx rf)
                                     (virt-sum-nodes-before (rf-virt rf) (+ cpos 1)))))))
    #f))

(define (composer-run-observed-scope! c thunk)
  ;; Runs a RestartGroup body under M2A's F-02 isolated frame-observer-observe-recompose!
  ;; and stages dynamic CompositionLocal cell reads for atomic Phase-2 commit (F-04).
  (let* ((prev-scope (comp-current-scope c))
         (prev-cells (comp-active-scope-cells c))
         (sc (comp-active-restart-scope c))
         (fobs (comp-frame-observer c))
         (start-ni (comp-node-index c)))
    (set-comp-recompose-count! c (+ (comp-recompose-count c) 1))
    (set-rs-dirty?! sc #f)
    (set-comp-current-scope! c sc)
    (set-comp-active-scope-cells! c '())
    (call-with-eval-cleanup
      (lambda ()
        (set-comp-current-scope! c prev-scope)
        (set-comp-active-scope-cells! c prev-cells))
      (lambda ()
        (let ((res (frame-observer-observe-recompose! fobs sc thunk))
              (cells (comp-active-scope-cells c)))
          (set-comp-staged-local-deps!
           c (cons (cons sc cells) (comp-staged-local-deps c)))
          (values res start-ni sc))))))

(define (add-scope-ancestors-to-dirty-table! tbl ht sc)
  (let ((anc (recompose-scope-anchor sc)))
    (when (slot-anchor-valid? tbl anc)
      (let loop ((p (slot-table-group-parent tbl (slot-anchor->group-index tbl anc))))
        (when (>= p 0)
          (hashv-set! ht p #t)
          (loop (slot-table-group-parent tbl p)))))))

(define (ensure-composer-dirty-ancestors-ht! c)
  (or (comp-dirty-ancestors-ht c)
      (let ((ht (make-hash-table 16)))
        (set-comp-dirty-ancestors-ht! c ht)
        ht)))

(define (enqueue-midframe-dirty-scope! c sc)
  (let ((tbl (composer-slot-table c)))
    (when (and (recompose-scope? sc)
               (recompose-scope-valid? sc)
               (slot-anchor-valid? tbl (recompose-scope-anchor sc)))
      (unless (recompose-scope-dirty? sc)
        (set-rs-dirty?! sc #t)
        (set-comp-midframe-dirtied-scopes!
         c (cons sc (comp-midframe-dirtied-scopes c))))
      (unless (memq sc (comp-pending-frame-scopes c))
        (set-comp-pending-frame-scopes!
         c (cons sc (comp-pending-frame-scopes c)))))))

(define (composer-escalate-arity-mismatch! c scope)
  ;; Called when a standalone dirty child scope's hot-reloaded procedure changed arity (F-05).
  ;; Clears dirty? on `scope` and escalates immediately in the same frame to the nearest
  ;; enclosing valid <recompose-scope> so the parent recomposes and replaces the group.
  (assert-composer 'composer-escalate-arity-mismatch! c)
  (let ((tbl (composer-slot-table c))
        (anc (and (recompose-scope? scope) (recompose-scope-anchor scope))))
    (when (recompose-scope? scope)
      (set-rs-dirty?! scope #f))
    (unless (and anc (slot-anchor-valid? tbl anc))
      (raise-assertion-error 'composer-escalate-arity-mismatch!
                             "cannot escalate detached recompose-scope"))
    (let loop ((p (slot-table-group-parent tbl (slot-anchor->group-index tbl anc))))
      (if (< p 0)
          (raise-assertion-error 'composer-escalate-arity-mismatch!
                                 "no valid enclosing parent recompose-scope to escalate arity change")
          (let ((psc (slot-table-owned-recompose-scope-at tbl p)))
            (if (and psc (recompose-scope-valid? psc))
                (begin
                  (enqueue-midframe-dirty-scope! c psc)
                  (add-scope-ancestors-to-dirty-table!
                   tbl (ensure-composer-dirty-ancestors-ht! c) psc)
                  #f)
                (loop (slot-table-group-parent tbl p))))))))

(define (composer-end-restart-group! c start-ni scope restart-fn)
  (when (and (recompose-scope? scope) (procedure? restart-fn))
    (set-rs-restart-fn! scope restart-fn))
  (composer-exit-child-group! c #f #f #f start-ni))

(define (composer-start-replace-group! c key)
  (assert-composer 'composer-start-replace-group! c)
  (let ((start-ni (comp-node-index c)))
    (composer-enter-child-group! c key #f #f #f #f #f %slot-empty #f #f)
    start-ni))

(define (composer-end-replace-group! c start-ni)
  (assert-composer 'composer-end-replace-group! c)
  (composer-exit-child-group! c #f #f #f start-ni))

(define (composer-with-movable-group! c site-key obj-key body-thunk)
  (assert-composer 'composer-with-movable-group! c)
  (unless (procedure? body-thunk)
    (raise-assertion-error 'composer-with-movable-group! "body-thunk must be a procedure"))
  (let ((start-ni (comp-node-index c)))
    (composer-enter-child-group! c site-key #t obj-key #f #f #f %slot-empty #f #f)
    (let ((res (body-thunk)))
      (composer-exit-child-group! c #f #f #f start-ni)
      res)))

(define (composer-emit-node! c site-key factory-thunk prop-pairs child-thunk)
  ;; Phase-1 pure: factory-thunk is deferred to Phase 2 OP_INSERT_NODE_FIXUP (F-07).
  (assert-composer 'composer-emit-node! c)
  (unless (procedure? factory-thunk)
    (raise-assertion-error 'composer-emit-node! "factory-thunk must be a procedure"))
  (let* ((has-children? (procedure? child-thunk))
         (start-ni (comp-node-index c))
         (status (composer-enter-child-group! c site-key #f #f #t factory-thunk #f %slot-empty has-children? #f)))
    (if (not (eq? status 'matched))
        (let ((iw (comp-insert-writer c))
              (cl (composer-change-list c))
              (nbox status))
          (for-each
           (lambda (pair)
             (let ((updater (car pair))
                   (val (cdr pair)))
               (writer-append-slot! iw val)
               (emit-update-node! cl updater val #:node-box nbox)))
           prop-pairs)
          (when has-children?
            (child-thunk))
          (composer-exit-child-group! c #t nbox has-children? start-ni)
          #t)
        (let* ((r (comp-reader c))
               (g (reader-parent r))
               (node (reader-group-node r g))
               (tbl (composer-slot-table c))
               (cl (composer-change-list c))
               (anc #f))
          (let ((reusing? (comp-reusing? c)))
            (let loop ((ps prop-pairs) (idx 0))
              (unless (null? ps)
                (let* ((pair (car ps))
                       (updater (car pair))
                       (val (cdr pair))
                       (old (reader-next-slot! r))
                       (diff? (not (equal? old val))))
                  (when (or reusing? diff?)
                    (when diff?
                      (unless anc (set! anc (slot-table-anchor tbl g)))
                      (emit-update-slot! cl anc idx val))
                    (emit-update-node! cl updater val #:node node)))
                (loop (cdr ps) (+ idx 1)))))
          (when has-children?
            (child-thunk))
          (composer-exit-child-group! c #t node has-children? start-ni)
          #t))))

(define (composer-update-node! c updater-proc new-val)
  (assert-composer 'composer-update-node! c)
  (emit-update-node! (composer-change-list c) updater-proc new-val))

;;; ============================================================================
;;; 6. Remember, DisposableEffect, SideEffect & Fibers LaunchedEffect
;;; ============================================================================

(define (composer-remember! c site-key keys calc-thunk)
  ;; Stores [keys, value-or-holder] inside an inner replace-group keyed by site-key so
  ;; remember slots can freely appear before, between, and after child composables!
  ;; RememberObservers are wrapped in <remember-holder> so raw parameters never trigger
  ;; premature lifecycle events on unmount (F-03).
  (assert-composer 'composer-remember! c)
  (unless (procedure? calc-thunk)
    (raise-assertion-error 'composer-remember! "calc-thunk must be a procedure"))
  (let* ((start-ni (comp-node-index c))
         (status (composer-enter-child-group! c site-key #f #f #f #f #t %remember-group-tag #f #f)))
    (if (eq? status 'inserted)
        (let* ((iw (comp-insert-writer c))
               (val (calc-thunk))
               (stored (if (remember-observer? val) (%make-remember-holder val) val)))
          (writer-append-slot! iw keys)
          (writer-append-slot! iw stored)
          (when (remember-observer? val)
            (set-comp-abandoned-on-fail! c (cons stored (comp-abandoned-on-fail c))))
          (composer-exit-child-group! c #f #f #f start-ni)
          val)
        (let* ((r (comp-reader c))
               (g (reader-parent r))
               (old-keys (reader-next-slot! r))
               (old-slot (reader-next-slot! r))
               (hit? (and (not (comp-reusing? c))
                          (not (slot-empty? old-keys))
                          (or (eq? keys 'no-keys)
                              (equal? old-keys keys)))))
          (if hit?
              (begin
                (composer-exit-child-group! c #f #f #f start-ni)
                (if (remember-holder? old-slot) (rh-observer old-slot) old-slot))
              (let* ((new-val (calc-thunk))
                     (stored (if (remember-observer? new-val) (%make-remember-holder new-val) new-val))
                     (anc (slot-table-anchor (composer-slot-table c) g))
                     (cl (composer-change-list c)))
                (when (remember-holder? old-slot)
                  (set-comp-forgotten-on-commit! c (cons old-slot (comp-forgotten-on-commit c))))
                (emit-update-slot! cl anc 0 keys)
                (emit-update-slot! cl anc 1 stored)
                (when (remember-observer? new-val)
                  (set-comp-abandoned-on-fail! c (cons stored (comp-abandoned-on-fail c))))
                (composer-exit-child-group! c #f #f #f start-ni)
                new-val))))))

(define (disposable-effect! c site-key keys effect-thunk)
  (assert-composer 'disposable-effect! c)
  (unless (procedure? effect-thunk)
    (raise-assertion-error 'disposable-effect! "effect-thunk must be a procedure"))
  (composer-remember!
   c site-key keys
   (lambda ()
     (let ((cleanup-fn #f))
       (make-remember-observer
        #:on-remembered!
        (lambda ()
          (let ((ret (effect-thunk)))
            (when (procedure? ret)
              (set! cleanup-fn ret))))
        #:on-forgotten!
        (lambda ()
          (let ((fn cleanup-fn))
            (set! cleanup-fn #f)
            (when fn (fn))))
        #:on-abandoned!
        (lambda ()
          (set! cleanup-fn #f)))))))

(define (side-effect! c thunk)
  (assert-composer 'side-effect! c)
  (unless (procedure? thunk)
    (raise-assertion-error 'side-effect! "thunk must be a procedure"))
  (emit-side-effect! (composer-change-list c) thunk))

(define (effect-cancelled? tok)
  (unless (effect-cancel-token? tok)
    (raise-assertion-error 'effect-cancelled?
                           (format #f "expected <effect-cancel-token>, got ~s" tok)))
  (atomic-box-ref (ect-cancelled-box tok)))

(define (check-effect-cancelled! tok)
  (when (effect-cancelled? tok)
    (abort-to-prompt %launched-effect-abort-tag 'cancelled)))

(define (effect-cancel-operation tok)
  (unless (effect-cancel-token? tok)
    (raise-assertion-error 'effect-cancel-operation
                           (format #f "expected <effect-cancel-token>, got ~s" tok)))
  (let ((cv (ect-cond-var tok)))
    (unless cv
      (raise-assertion-error 'effect-cancel-operation
                             "effect-cancel-operation requires an active Fibers scheduler"))
    (wait-operation cv)))

(define (cancel-effect-token! tok)
  (when (eq? (atomic-box-compare-and-swap! (ect-cancelled-box tok) #f #t) #f)
    (let ((cv (ect-cond-var tok)))
      (when cv
        (signal-condition! cv)))))

(define (launched-effect! c site-key keys proc)
  (assert-composer 'launched-effect! c)
  (unless (procedure? proc)
    (raise-assertion-error 'launched-effect! "proc must be a 1-arg procedure (lambda (cancel-tok) ...)"))
  (composer-remember!
   c site-key keys
   (lambda ()
     (let* ((cv (and (current-scheduler) (make-condition)))
            (tok (%make-effect-cancel-token (make-atomic-box #f) cv)))
       (make-remember-observer
        #:on-remembered!
        (lambda ()
          (require-fibers-scheduler 'launched-effect!)
          (spawn-fiber
           (lambda ()
             (call-with-prompt %launched-effect-abort-tag
               (lambda ()
                 (unless (effect-cancelled? tok)
                   (proc tok)))
               (lambda (_k _v) #f)))))
        #:on-forgotten!
        (lambda () (cancel-effect-token! tok))
        #:on-abandoned!
        (lambda () (cancel-effect-token! tok)))))))

;;; ============================================================================
;;; 7. CompositionLocal Backed by M1 <sumtree-map>
;;; ============================================================================

(define* (make-composition-local default-thunk #:key (name 'anonymous))
  (unless (procedure? default-thunk)
    (raise-assertion-error 'make-composition-local "default-thunk must be a procedure"))
  (%make-composition-local (atomic-next-id! %next-local-id-box) name default-thunk #f))

(define* (make-static-composition-local default-thunk #:key (name 'anonymous))
  (unless (procedure? default-thunk)
    (raise-assertion-error 'make-static-composition-local "default-thunk must be a procedure"))
  (%make-composition-local (atomic-next-id! %next-local-id-box) name default-thunk #t))

(define (composer-current-local c loc)
  (assert-composer 'composer-current-local c)
  (unless (composition-local? loc)
    (raise-assertion-error 'composer-current-local
                           (format #f "expected <composition-local>, got ~s" loc)))
  (let* ((lmap (comp-current-locals c))
         (entry (sumtree-map-ref lmap (composition-local-id loc) %slot-empty)))
    (cond
     ((slot-empty? entry)
      ((composition-local-default-thunk loc)))
     ((local-cell? entry)
      ;; Dynamic local: stage subscription in Phase 1 (committed atomically in Phase 2, F-04).
      (let ((sc (comp-current-scope c)))
        (when (and (recompose-scope? sc)
                   (not (memq entry (comp-active-scope-cells c))))
          (set-comp-active-scope-cells! c (cons entry (comp-active-scope-cells c)))))
      (let ((ov (comp-local-overrides c)))
        (if (and ov (hashq-ref ov entry))
            (car (hashq-ref ov entry))
            (lc-value entry))))
     (else
      ;; Static local value stored directly in <sumtree-map>.
      entry))))

(define (composer-capture-locals-snapshot c)
  (assert-composer 'composer-capture-locals-snapshot c)
  (let ((lmap (comp-current-locals c)))
    (if (sumtree-map-empty? lmap)
        %empty-locals-map
        (let* ((entries (sumtree-map->alist lmap))
               (had-cell? #f)
               (resolved
                (let lp ((es entries) (acc '()))
                  (if (null? es)
                      (reverse acc)
                      (let* ((pair (car es))
                             (lid (car pair))
                             (entry (cdr pair)))
                        (if (local-cell? entry)
                            (begin
                              (set! had-cell? #t)
                              (lp (cdr es)
                                  (cons (cons lid (composer-current-local c (lc-local entry))) acc)))
                            (lp (cdr es) (cons pair acc))))))))
          (if (not had-cell?)
              lmap
              (let lp ((rs resolved) (m %empty-locals-map))
                (if (null? rs)
                    m
                    (lp (cdr rs) (sumtree-map-insert m (caar rs) (cdar rs))))))))))

(define (composition-set-parent-locals! comp locals-map)
  (assert-live-composition 'composition-set-parent-locals! comp)
  (assert-not-reentrant-composition! 'composition-set-parent-locals! comp)
  (unless (sumtree-map? locals-map)
    (raise-assertion-error 'composition-set-parent-locals!
                           (format #f "expected <sumtree-map>, got ~s" locals-map)))
  (let ((old (cmp-parent-locals comp)))
    (unless (eq? old locals-map)
      (let ((changed? (sumtree-map-entries-differ? old locals-map)))
        (set-cmp-parent-locals! comp locals-map)
        (when (and changed? (cmp-mounted? comp) (not (cmp-deactivated? comp)))
          (composition-invalidate-all! comp)))))
  #t)

(define (record-phase1-local-override! c cell new-val)
  (let ((ov (or (comp-local-overrides c)
                (let ((t (make-hash-table 8)))
                  (set-comp-local-overrides! c t)
                  t))))
    ;; Wrap in pair so #f values are distinguishable from absent!
    (hashq-set! ov cell (cons new-val #t))))

(define (mark-cell-readers-dirty-this-frame! c cell)
  (hash-for-each
   (lambda (sc _flag)
     (enqueue-midframe-dirty-scope! c sc))
   (lc-readers-ht cell)))

(define (sumtree-map-entries-differ? m1 m2)
  (let lp ((a (sumtree-map->alist m1))
           (b (sumtree-map->alist m2)))
    (cond
     ((and (null? a) (null? b)) #f)
     ((or (null? a) (null? b)) #t)
     (else
      (let* ((p1 (car a)) (p2 (car b))
             (k1 (car p1)) (v1 (cdr p1))
             (k2 (car p2)) (v2 (cdr p2)))
        (if (and (= k1 k2)
                 (if (or (local-cell? v1) (local-cell? v2))
                     (eq? v1 v2)
                     (equal? v1 v2)))
            (lp (cdr a) (cdr b))
            #t))))))

(define (static-locals-differ? m1 m2)
  (let ((diff? #f))
    (for-each
     (lambda (pair)
       (let ((k (car pair))
             (v1 (cdr pair)))
         (unless (local-cell? v1)
           (let ((v2 (sumtree-map-ref m2 k %slot-empty)))
             (when (or (slot-empty? v2) (local-cell? v2) (not (equal? v1 v2)))
               (set! diff? #t))))))
     (sumtree-map->alist m1))
    (unless diff?
      (for-each
       (lambda (pair)
         (let ((k (car pair))
               (v2 (cdr pair)))
           (unless (local-cell? v2)
             (let ((v1 (sumtree-map-ref m1 k %slot-empty)))
               (when (or (slot-empty? v1) (local-cell? v1) (not (equal? v1 v2)))
                 (set! diff? #t))))))
       (sumtree-map->alist m2)))
    diff?))

(define (composer-provide-locals! c _site-key bindings body-thunk)
  ;; Provides ((loc . val) ...) using a %provider-group-key (-202) group whose aux slot
  ;; stores a <provider-frame> containing (merged-map, own-map) backed by M1 <sumtree-map>.
  ;; Merging own-map onto prev-locals guarantees outer updates always flow through (F-04).
  (assert-composer 'composer-provide-locals! c)
  (unless (procedure? body-thunk)
    (raise-assertion-error 'composer-provide-locals! "body-thunk must be a procedure"))
  (let* ((prev-locals (comp-current-locals c))
         (prev-force? (comp-force-recompose? c))
         (start-ni (comp-node-index c))
         (status (composer-enter-child-group! c %provider-group-key #f #f #f #f #t prev-locals #f #f)))
    (if (eq? status 'inserted)
        (let* ((iw (comp-insert-writer c))
               (ig (writer-parent iw))
               (own-and-merged
                (let lp ((bs bindings) (own %empty-locals-map) (merged prev-locals))
                  (if (null? bs)
                      (cons own merged)
                      (let* ((loc (caar bs))
                             (val (cdar bs))
                             (lid (composition-local-id loc))
                             (entry (if (composition-local-static? loc)
                                        val
                                        (%make-local-cell loc val (make-hash-table 8)))))
                        (lp (cdr bs)
                            (sumtree-map-insert own lid entry)
                            (sumtree-map-insert merged lid entry))))))
               (own-map (car own-and-merged))
               (next-map (cdr own-and-merged)))
          (writer-update-aux-at! iw ig (%make-provider-frame next-map own-map))
          (set-comp-current-locals! c next-map)
          (call-with-eval-cleanup
            (lambda ()
              (set-comp-current-locals! c prev-locals)
              (set-comp-force-recompose?! c prev-force?))
            (lambda ()
              (let ((res (body-thunk)))
                (composer-exit-child-group! c #f #f #f start-ni)
                res))))
        (let* ((r (comp-reader c))
               (g (reader-parent r))
               (raw-aux (reader-group-aux r g))
               (old-merged (or (unwrap-provider-merged-map raw-aux) prev-locals))
               (old-own (if (provider-frame? raw-aux) (pf-own-map raw-aux) %empty-locals-map))
               (next-own
                (let lp ((bs bindings) (m %empty-locals-map))
                  (if (null? bs)
                      m
                      (let* ((loc (caar bs))
                             (val (cdar bs))
                             (lid (composition-local-id loc)))
                        (if (composition-local-static? loc)
                            (lp (cdr bs) (sumtree-map-insert m lid val))
                            (let ((existing (sumtree-map-ref old-own lid %slot-empty)))
                              (if (local-cell? existing)
                                  (let* ((ov (comp-local-overrides c))
                                         (cur-val (if (and ov (hashq-ref ov existing))
                                                      (car (hashq-ref ov existing))
                                                      (lc-value existing))))
                                    (unless (equal? cur-val val)
                                      ;; Phase-1 safe: stage override & mark ONLY reader scopes dirty!
                                      (record-phase1-local-override! c existing val)
                                      (mark-cell-readers-dirty-this-frame! c existing))
                                    (lp (cdr bs) (sumtree-map-insert m lid existing)))
                                  (begin
                                    (let ((old-m (sumtree-map-ref old-merged lid %slot-empty)))
                                      (when (local-cell? old-m)
                                        (mark-cell-readers-dirty-this-frame! c old-m)))
                                    (lp (cdr bs)
                                        (sumtree-map-insert
                                         m lid (%make-local-cell loc val (make-hash-table 8)))))))))))))
          ;; Notify readers of any dynamic cell dropped or replaced in this provider's own map.
          (for-each
           (lambda (pair)
             (let ((lid (car pair))
                   (old-v (cdr pair)))
               (when (and (local-cell? old-v)
                          (not (eq? (sumtree-map-ref next-own lid %slot-empty) old-v)))
                 (mark-cell-readers-dirty-this-frame! c old-v))))
           (sumtree-map->alist old-own))
          (let* ((next-merged
                  (let lp ((es (sumtree-map->alist next-own)) (m prev-locals))
                    (if (null? es)
                        m
                        (lp (cdr es) (sumtree-map-insert m (caar es) (cdar es))))))
                 (static-changed? (static-locals-differ? old-merged next-merged))
                 (aux-changed? (or (not (provider-frame? raw-aux))
                                   (sumtree-map-entries-differ? old-own next-own)
                                   (sumtree-map-entries-differ? old-merged next-merged))))
            (when aux-changed?
              (emit-update-aux! (composer-change-list c)
                                (slot-table-anchor (composer-slot-table c) g)
                                (%make-provider-frame next-merged next-own)))
            (set-comp-current-locals! c next-merged)
            (when static-changed?
              (set-comp-force-recompose?! c #t))
            (call-with-eval-cleanup
              (lambda ()
                (set-comp-current-locals! c prev-locals)
                (set-comp-force-recompose?! c prev-force?))
              (lambda ()
                (let ((res (body-thunk)))
                  (composer-exit-child-group! c #f #f #f start-ni)
                  res))))))))

;;; ============================================================================
;;; 8. Phase-1 / Phase-2 Orchestrator (`composition-recompose!`)
;;; ============================================================================

(define (take-composition-dirty-scopes! comp)
  ;; Atomically drains frame-observer + pending-scopes/pending-ht under cmp-lock
  ;; so invalidations arriving during Phase 1 are recorded into a fresh table
  ;; and never overwritten in Phase 2 (F-06).
  (let* ((fobs (composition-frame-observer comp))
         (from-obs (frame-observer-drain-recompose! fobs)))
    (with-nonblocking-lock (cmp-lock comp)
      (lambda ()
        (for-each
         (lambda (sc)
           (when (and (recompose-scope? sc) (recompose-scope-valid? sc))
             (unless (hashq-ref (cmp-pending-ht comp) sc)
               (hashq-set! (cmp-pending-ht comp) sc #t)
               (set-cmp-pending-scopes! comp (cons sc (cmp-pending-scopes comp))))))
         from-obs)
        (let ((taken (cmp-pending-scopes comp)))
          (set-cmp-pending-scopes! comp '())
          (hash-clear! (cmp-pending-ht comp))
          (for-each
           (lambda (sc)
             (when (and (recompose-scope? sc) (recompose-scope-valid? sc))
               (set-rs-dirty?! sc #t)))
           taken)
          taken)))))

(define (restore-composition-dirty-scopes! comp scopes)
  (with-nonblocking-lock (cmp-lock comp)
    (lambda ()
      (unless (composition-disposed? comp)
        (for-each
         (lambda (sc)
           (when (and (recompose-scope? sc) (recompose-scope-valid? sc))
             (set-rs-dirty?! sc #t)
             (unless (hashq-ref (cmp-pending-ht comp) sc)
               (hashq-set! (cmp-pending-ht comp) sc #t)
               (set-cmp-pending-scopes! comp (cons sc (cmp-pending-scopes comp))))))
         scopes)
        (when (pair? (cmp-pending-scopes comp))
          (atomic-box-set! (cmp-dirty-box comp) #t))))))

(define (build-dirty-ancestors-table tbl scopes)
  (if (null? scopes)
      #f
      (let ((ht (make-hash-table 16)))
        (for-each (lambda (sc) (add-scope-ancestors-to-dirty-table! tbl ht sc)) scopes)
        ht)))

(define (clear-composer-phase1-scratch! c)
  (set-comp-composing?! c #f)
  (set-comp-inserting?! c #f)
  (set-comp-insert-depth! c 0)
  (let ((iw (comp-insert-writer c)))
    (when iw
      (false-if-exception (close-slot-writer! iw))
      (set-comp-insert-writer! c #f)))
  (set-comp-insert-table! c #f)
  (set-comp-insert-parent-anchor! c #f)
  (set-comp-insert-before-anchor! c #f)
  (let ((r (comp-reader c)))
    (when r
      (close-slot-reader! r)
      (set-comp-reader! c #f)))
  (set-comp-node-index! c 0)
  (set-comp-node-index-stack! c '())
  (set-comp-force-recompose?! c #f)
  (set-comp-reusing?! c #f)
  (set-comp-current-locals! c %empty-locals-map)
  (set-comp-current-scope! c #f)
  (set-comp-dirty-ancestors-ht! c #f)
  (set-comp-reconcile-stack! c '())
  (set-comp-abandoned-on-fail! c '())
  (set-comp-forgotten-on-commit! c '())
  (set-comp-new-scopes-on-fail! c '())
  (set-comp-removed-scopes-on-commit! c '())
  (set-comp-local-overrides! c #f)
  (set-comp-group-node-deltas! c #f)
  (set-comp-pending-frame-scopes! c '())
  (set-comp-active-restart-group! c -1)
  (set-comp-active-restart-anchor! c #f)
  (set-comp-active-restart-scope! c #f)
  (set-comp-active-scope-cells! c '())
  (set-comp-staged-local-deps! c '())
  (set-comp-midframe-dirtied-scopes! c '())
  (set-comp-removed-scopes-ht! c #f))

(define (composition-recompose! comp)
  (assert-live-composition 'composition-recompose! comp)
  (assert-not-reentrant-composition! 'composition-recompose! comp)
  (if (cmp-deactivated? comp)
      #f
      (begin
        ;; Flush bare global MVCC writes so fobs sees them immediately (0 B when empty!).
        (when (snapshot-has-pending-changes? (global-snapshot))
          (snapshot-send-apply-notifications!))
        ;; Zero-allocation clean-frame fast path (Gate 4A): lock-free atomic dirty flag!
        (if (and (cmp-mounted? comp)
                 (not (atomic-box-ref (cmp-dirty-box comp))))
            #f
            (let* ((_ (atomic-box-set! (cmp-dirty-box comp) #f))
                   (initial-mount? (not (cmp-mounted? comp)))
                   (reactivating? (cmp-reactivating? comp))
                   (content (cmp-content-thunk comp))
                   (pending (if initial-mount? '() (take-composition-dirty-scopes! comp))))
        (if (and (not initial-mount?) (null? pending))
            #f
            (let* ((c (composition-composer comp))
                   (tbl (composition-slot-table comp))
                   (cl (cmp-change-list comp))
                   (fobs (composition-frame-observer comp))
                   (phase1-ok? #f)
                   (committed-remembers '())
                   (committed-forgets '())
                   (committed-removed-scopes '())
                   (committed-overrides #f)
                   (committed-local-deps '()))
              (change-list-clear! cl)
              (call-with-eval-cleanup
                (lambda ()
                  (unless phase1-ok?
                    ;; Phase-1 aborted (exception or M0.5 :cancel prompt):
                    ;; Leave live SlotTable & Applier 100% untouched, restore dirty scopes,
                    ;; clear abandoned uncommitted scopes from fobs, and fire on-abandoned! LIFO
                    ;; with per-observer exception isolation (F-06/F-09).
                    (let ((abandoned (comp-abandoned-on-fail c))
                          (new-scs (comp-new-scopes-on-fail c))
                          (mid-dirtied (comp-midframe-dirtied-scopes c)))
                      (clear-composer-phase1-scratch! c)
                      (change-list-clear! cl)
                      (for-each (lambda (sc)
                                  (set-rs-dirty?! sc #f))
                                mid-dirtied)
                      (for-each (lambda (sc)
                                  (set-rs-valid?! sc #f)
                                  (detach-scope-local-deps! sc)
                                  (frame-observer-clear-scope! fobs sc))
                                new-scs)
                      (if initial-mount?
                          (atomic-box-set! (cmp-dirty-box comp) #t)
                          (restore-composition-dirty-scopes! comp pending))
                      (let ((abn-ex (run-isolated-callbacks!
                                     abandoned
                                     (lambda (h)
                                       (let ((fn (ro-on-abandoned (rh-observer h))))
                                         (when fn (fn)))))))
                        (when abn-ex
                          (raise-exception abn-ex))))))
                (lambda ()
                  (call-with-snapshot
                   (lambda ()
                     (with-fluid* %current-composer-fluid c
                       (lambda ()
                         (set-comp-composing?! c #t)
                         (set-comp-abandoned-on-fail! c '())
                         (set-comp-forgotten-on-commit! c '())
                         (set-comp-new-scopes-on-fail! c '())
                         (set-comp-removed-scopes-on-commit! c '())
                         (set-comp-local-overrides! c #f)
                         (set-comp-group-node-deltas! c #f)
                         (set-comp-pending-frame-scopes! c '())
                         (set-comp-active-scope-cells! c '())
                         (set-comp-staged-local-deps! c '())
                         (set-comp-midframe-dirtied-scopes! c '())
                         (set-comp-removed-scopes-ht! c #f)
                         (set-comp-reusing?! c reactivating?)
                         (set-comp-force-recompose?! c reactivating?)
                         (set-comp-current-locals! c (cmp-parent-locals comp))
                         (set-comp-node-index! c 0)
                         (set-comp-node-index-stack! c '())
                         (set-comp-reconcile-stack! c '())
                         (if initial-mount?
                             ;; Initial mount into fresh scratch insert-table (SlotTable untouched until Phase 2!).
                             (let* ((itbl (make-slot-table #:initial-groups 16 #:initial-slots 32))
                                    (iw (open-slot-writer itbl))
                                    (root-sc (%make-recompose-scope
                                              (atomic-next-id! %next-scope-id-box)
                                              comp #f #f #t #f '())))
                               (set-comp-inserting?! c #t)
                               (set-comp-insert-depth! c 1)
                               (set-comp-insert-table! c itbl)
                               (set-comp-insert-writer! c iw)
                               (set-comp-insert-parent-anchor! c #f)
                               (set-comp-insert-before-anchor! c #f)
                               (set-comp-insert-root-group! c 0)
                               (writer-start-group! iw %root-group-key #:aux root-sc)
                               (let ((ranc (slot-table-anchor itbl 0)))
                                 (set-rs-anchor! root-sc ranc)
                                 (set-rs-restart-fn!
                                  root-sc
                                  (lambda (_cc)
                                    (let ((fn (cmp-content-thunk comp)))
                                      (when fn (fn)))))
                                 (set-comp-new-scopes-on-fail! c (cons root-sc (comp-new-scopes-on-fail c)))
                                 (set-comp-active-restart-scope! c root-sc)
                                 (call-with-values
                                   (lambda () (composer-run-observed-scope! c content))
                                   (lambda (_res start-ni _sc)
                                     (composer-exit-child-group! c #f #f #f start-ni))))
                               (set-cmp-root-scope! comp root-sc))
                             ;; Incremental targeted recomposition over live SlotReader!
                             (let ((r (open-slot-reader tbl)))
                               (set-comp-reader! c r)
                               (set-comp-dirty-ancestors-ht! c (build-dirty-ancestors-table tbl pending))
                               (let ((queue (list-copy pending)))
                                 (let next-scope ()
                                   ;; Merge any scopes dirtied mid-frame (e.g. dynamic CompositionLocal).
                                   (when (pair? (comp-pending-frame-scopes c))
                                     (for-each (lambda (s)
                                                 (unless (memq s queue)
                                                   (set! queue (cons s queue))))
                                               (comp-pending-frame-scopes c))
                                     (set-comp-pending-frame-scopes! c '())
                                     (set-comp-dirty-ancestors-ht!
                                      c (build-dirty-ancestors-table tbl queue)))
                                   ;; Pick valid dirty scope with minimum group index, skipping any
                                   ;; scope whose subtree was removed earlier this frame (F-02)!
                                   (let* ((rht (comp-removed-scopes-ht c))
                                          (live (filter
                                                 (lambda (s)
                                                   (and (recompose-scope-valid? s)
                                                        (recompose-scope-dirty? s)
                                                        (not (and rht (hashq-ref rht s)))
                                                        (slot-anchor-valid? tbl (recompose-scope-anchor s))))
                                                 queue)))
                                     (when (pair? live)
                                       (let* ((sorted (sort live
                                                            (lambda (a b)
                                                              (< (slot-anchor->group-index tbl (recompose-scope-anchor a))
                                                                 (slot-anchor->group-index tbl (recompose-scope-anchor b))))))
                                              (sc (car sorted))
                                              (g (slot-anchor->group-index tbl (recompose-scope-anchor sc)))
                                              (rfn (rs-restart-fn sc)))
                                         (set! queue (cdr sorted))
                                         (when rfn
                                           (set-comp-force-recompose?! c reactivating?)
                                           ;; Restore active CompositionLocal <sumtree-map> from enclosing provider!
                                           (let* ((raw-aux (slot-table-find-ancestor-aux tbl g %provider-group-key))
                                                  (lmap (or (unwrap-provider-merged-map raw-aux)
                                                            (cmp-parent-locals comp))))
                                             (set-comp-current-locals! c lmap))
                                           ;; Navigate Applier down enclosing node ancestors to g's exact node-index!
                                           (call-with-values
                                             (lambda () (slot-table-applier-context tbl g (comp-group-node-deltas c)))
                                             (lambda (node-path start-ni)
                                               (for-each (lambda (nd) (emit-applier-down! cl nd)) node-path)
                                               (set-comp-node-index! c start-ni)
                                               (set-comp-node-index-stack! c '())
                                               (set-comp-reconcile-stack! c '())
                                               (reader-reposition! r g)
                                               (if (= (slot-table-group-key tbl g) %root-group-key)
                                                   ;; Root scope recomposes directly inside %root-group-key!
                                                   (begin
                                                     (reader-start-group! r)
                                                     (set-comp-active-restart-group! c g)
                                                     (set-comp-active-restart-scope! c sc)
                                                     (call-with-values
                                                       (lambda () (composer-run-observed-scope! c (lambda () (rfn c))))
                                                       (lambda (_res _sni _sc)
                                                         (composer-exit-child-group! c #f #f #f start-ni))))
                                                   ;; Non-root define-composable scope: restart-fn invokes (name c p1..pn 1)!
                                                   (rfn c))
                                               (when (pair? node-path)
                                                 (emit-ups! cl (length node-path))))))
                                         (next-scope))))))))
                         ;; Phase 1 succeeded cleanly! Snapshot Phase-2 commit lists before clearing scratch.
                         (set! committed-remembers (reverse (comp-abandoned-on-fail c)))
                         (set! committed-forgets (comp-forgotten-on-commit c))
                         (set! committed-removed-scopes (comp-removed-scopes-on-commit c))
                         (set! committed-overrides (comp-local-overrides c))
                         (set! committed-local-deps (reverse (comp-staged-local-deps c)))
                         (set! phase1-ok? #t)
                         (clear-composer-phase1-scratch! c)))))))
              ;; Phase 2: Atomic Commit (runs ONLY if Phase 1 completed cleanly!).
              (when phase1-ok?
                (set-cmp-applying?! comp #t)
                (call-with-eval-cleanup
                  (lambda () (set-cmp-applying?! comp #f))
                  (lambda ()
                    (when (pair? committed-removed-scopes)
                      (with-nonblocking-lock (cmp-lock comp)
                        (lambda ()
                          (for-each (lambda (sc) (hashq-remove! (cmp-pending-ht comp) sc))
                                    committed-removed-scopes)
                          (set-cmp-pending-scopes!
                           comp (filter (lambda (sc) (hashq-ref (cmp-pending-ht comp) sc))
                                        (cmp-pending-scopes comp))))))
                    (when committed-overrides
                      (hash-for-each (lambda (cell pair)
                                       (set-lc-value! cell (car pair)))
                                     committed-overrides))
                    (for-each (lambda (sc)
                                (set-rs-valid?! sc #f)
                                (set-rs-dirty?! sc #f)
                                (detach-scope-local-deps! sc)
                                (frame-observer-clear-scope! fobs sc))
                              committed-removed-scopes)
                    ;; Commit dynamic CompositionLocal subscriptions atomically in Phase 2 (F-04).
                    (for-each (lambda (pair)
                                (let ((sc (car pair))
                                      (cells (cdr pair)))
                                  (when (and (recompose-scope? sc) (recompose-scope-valid? sc))
                                    (detach-scope-local-deps! sc)
                                    (for-each (lambda (cell)
                                                (hashq-set! (lc-readers-ht cell) sc #t))
                                              cells)
                                    (set-rs-local-deps! sc cells))))
                              committed-local-deps)
                    (let* ((op-n (change-list-op-count cl))
                           (side-effects (change-list-execute! cl tbl
                                                               (cmp-applier-impl comp)
                                                               (cmp-applier-state comp))))
                      (change-list-clear! cl)
                      (set-cmp-mounted?! comp #t)
                      (set-cmp-reactivating?! comp #f)
                      (set-cmp-frame-count! comp (+ (cmp-frame-count comp) 1))
                      (set-cmp-applied-ops-count! comp (+ (cmp-applied-ops-count comp) op-n))
                      ;; Exact lifecycle ordering with same-pass abandon routing & exception isolation (F-09):
                      ;;   same-pass on-abandoned! -> on-forgotten! (LIFO) -> on-remembered! (FIFO) -> SideEffect (FIFO).
                      (call-with-values
                        (lambda ()
                          (partition-same-pass-remember-holders committed-remembers committed-forgets))
                        (lambda (same-pass-abandoned final-forgets final-remembers)
                          (let* ((ex0 (run-isolated-callbacks!
                                       same-pass-abandoned
                                       (lambda (h)
                                         (let ((fn (ro-on-abandoned (rh-observer h))))
                                           (when fn (fn))))))
                                 (ex1 (run-isolated-callbacks!
                                       final-forgets
                                       (lambda (h)
                                         (let ((fn (ro-on-forgotten (rh-observer h))))
                                           (when fn (fn))))))
                                 (ex2 (run-isolated-callbacks!
                                       final-remembers
                                       (lambda (h)
                                         (let ((fn (ro-on-remembered (rh-observer h))))
                                           (when fn (fn))))))
                                 (ex3 (run-isolated-callbacks!
                                       side-effects
                                       (lambda (fn) (fn))))
                                 (first-ex (or ex0 ex1 ex2 ex3)))
                            (when first-ex
                              (raise-exception first-ex)))))))))
              #t)))))))

(define (composition-check-invariants! comp)
  ;; Deep end-to-end invariant verifier across <composition>, <slot-table>,
  ;; <change-list>, <recompose-scope> anchors/local-deps, and %tree-applier (F-15).
  (unless (composition? comp)
    (raise-assertion-error 'composition-check-invariants!
                           (format #f "expected <composition>, got ~s" comp)))
  (let ((c (composition-composer comp))
        (tbl (composition-slot-table comp))
        (cl (cmp-change-list comp)))
    (when (or (composer-composing? c) (cmp-applying? comp))
      (raise-assertion-error 'composition-check-invariants!
                             "cannot check invariants during active composition or apply"))
    (unless (change-list-empty? cl)
      (raise-assertion-error 'composition-check-invariants!
                             (format #f "idle composition retained ~a pending change-list ops"
                                     (change-list-op-count cl))))
    (unless (and (= (slot-table-active-readers tbl) 0)
                 (not (slot-table-has-writer? tbl)))
      (raise-assertion-error 'composition-check-invariants!
                             "idle composition slot table has active reader or writer"))
    (slot-table-check-invariants! tbl)
    (if (composition-disposed? comp)
        (begin
          (when (cmp-mounted? comp)
            (raise-assertion-error 'composition-check-invariants!
                                   "disposed composition still marked mounted"))
          (when (or (cmp-deactivated? comp) (cmp-reactivating? comp))
            (raise-assertion-error 'composition-check-invariants!
                                   "disposed composition still marked deactivated or reactivating"))
          (unless (slot-table-empty? tbl)
            (raise-assertion-error 'composition-check-invariants!
                                   "disposed composition slot table is not empty"))
          (when (composition-root-scope comp)
            (raise-assertion-error 'composition-check-invariants!
                                   "disposed composition retained root-scope"))
          (unless (and (null? (cmp-pending-scopes comp))
                       (= (hash-count (const #t) (cmp-pending-ht comp)) 0)
                       (not (atomic-box-ref (cmp-dirty-box comp))))
            (raise-assertion-error 'composition-check-invariants!
                                   "disposed composition retained pending scopes or dirty flag")))
        (begin
          (when (cmp-reactivating? comp)
            (raise-assertion-error 'composition-check-invariants!
                                   "idle composition still marked reactivating"))
          (unless (sumtree-map? (cmp-parent-locals comp))
            (raise-assertion-error 'composition-check-invariants!
                                   "composition parent-locals is not a <sumtree-map>"))
          (when (cmp-deactivated? comp)
            (let ((fobs (composition-frame-observer comp)))
              (when (frame-observer-running? fobs)
                (raise-assertion-error 'composition-check-invariants!
                                       "deactivated composition frame-observer is still running"))
              (unless (null? (frame-observer-dirty-phases fobs))
                (raise-assertion-error 'composition-check-invariants!
                                       "deactivated composition frame-observer retained dirty phases"))
              (unless (and (null? (cmp-pending-scopes comp))
                           (= (hash-count (const #t) (cmp-pending-ht comp)) 0)
                           (not (atomic-box-ref (cmp-dirty-box comp))))
                (raise-assertion-error 'composition-check-invariants!
                                       "deactivated composition retained pending scopes or dirty flag"))
              (when (cmp-mounted? comp)
                (unless (null? (slot-table-collect-slots-in-group tbl 0 remember-holder?))
                  (raise-assertion-error 'composition-check-invariants!
                                         "deactivated composition retained <remember-holder> slots"))
                (let ((gc (slot-table-group-count tbl)))
                  (do ((g 0 (+ g 1))) ((>= g gc))
                    (when (and (slot-table-group-has-aux? tbl g)
                               (eq? (slot-table-group-aux tbl g) %remember-group-tag))
                      (let ((uc (slot-table-group-user-slot-count tbl g)))
                        (do ((i 0 (+ i 1))) ((>= i uc))
                          (unless (slot-empty? (slot-table-group-user-slot-at tbl g i))
                            (raise-assertion-error
                             'composition-check-invariants!
                             (format #f "deactivated composition remember group ~a slot ~a not scrubbed" g i))))))
                    (let ((sc (slot-table-owned-recompose-scope-at tbl g)))
                      (when sc
                        (when (recompose-scope-dirty? sc)
                          (raise-assertion-error 'composition-check-invariants!
                                                 (format #f "deactivated composition scope at group ~a still dirty" g)))
                        (unless (null? (rs-local-deps sc))
                          (raise-assertion-error 'composition-check-invariants!
                                                 (format #f "deactivated composition scope at group ~a retained local-deps" g))))))))))
          ;; Pending scope queue <-> hash table bijection.
          (with-nonblocking-lock (cmp-lock comp)
            (lambda ()
              (let ((ps (cmp-pending-scopes comp))
                    (pht (cmp-pending-ht comp)))
                (unless (= (length ps) (hash-count (const #t) pht))
                  (raise-assertion-error 'composition-check-invariants!
                                         "pending-scopes list length != pending-ht count"))
                (when (and (pair? ps) (not (atomic-box-ref (cmp-dirty-box comp))))
                  (raise-assertion-error 'composition-check-invariants!
                                         "pending-scopes non-empty while dirty-box is #f"))
                (for-each
                 (lambda (sc)
                   (unless (and (recompose-scope? sc)
                                (hashq-ref pht sc)
                                (recompose-scope-valid? sc)
                                (recompose-scope-dirty? sc)
                                (eq? (rs-composition sc) comp))
                     (raise-assertion-error 'composition-check-invariants!
                                            (format #f "invalid pending recompose-scope ~s" sc))))
                 ps))))
          (when (cmp-mounted? comp)
            (when (slot-table-empty? tbl)
              (raise-assertion-error 'composition-check-invariants!
                                     "mounted composition has empty slot table"))
            (let ((rs (composition-root-scope comp)))
              (unless (and (recompose-scope? rs)
                           (eq? rs (slot-table-owned-recompose-scope-at tbl 0)))
                (raise-assertion-error 'composition-check-invariants!
                                       "mounted composition root-scope does not own group 0")))
            ;; Every aux-slot <recompose-scope> must own its exact group and hold valid local-deps.
            (let ((gc (slot-table-group-count tbl)))
              (do ((g 0 (+ g 1))) ((>= g gc))
                (when (slot-table-group-has-aux? tbl g)
                  (let ((aux (slot-table-group-aux tbl g)))
                    (when (recompose-scope? aux)
                      (let ((anc (recompose-scope-anchor aux)))
                        (unless (and (recompose-scope-valid? aux)
                                     (eq? (rs-composition aux) comp)
                                     (procedure? (rs-restart-fn aux))
                                     (slot-anchor-valid? tbl anc)
                                     (= (slot-anchor->group-index tbl anc) g))
                          (raise-assertion-error 'composition-check-invariants!
                                                 (format #f "recompose-scope invariant violation at group ~a" g)))
                        (for-each
                         (lambda (cell)
                           (unless (and (local-cell? cell)
                                        (hashq-ref (lc-readers-ht cell) aux))
                             (raise-assertion-error 'composition-check-invariants!
                                                    (format #f "local-dep backlink broken for scope at group ~a" g))))
                         (rs-local-deps aux)))))))
              ;; Exact recursive eq? node-for-node structural match against %tree-applier.
              (when (eq? (cmp-applier-impl comp) %tree-applier)
                (let ((st (cmp-applier-state comp)))
                  (define (lists-eq? xs ys)
                    (cond
                     ((and (null? xs) (null? ys)) #t)
                     ((or (null? xs) (null? ys)) #f)
                     ((eq? (car xs) (car ys)) (lists-eq? (cdr xs) (cdr ys)))
                     (else #f)))
                  (define (collect-projected-nodes start-g limit-g)
                    (let loop ((g start-g) (acc '()))
                      (if (>= g limit-g)
                          (reverse acc)
                          (let* ((sz (slot-table-group-size tbl g))
                                 (end-g (+ g sz)))
                            (if (slot-table-group-is-node? tbl g)
                                (let ((node (slot-table-group-node tbl g))
                                      (expected-kids (collect-projected-nodes (+ g 1) end-g)))
                                  (unless (and (tree-node? node)
                                               (lists-eq? (tree-node-children node) expected-kids))
                                    (raise-assertion-error
                                     'composition-check-invariants!
                                     (format #f "tree-applier children mismatch at node group ~a" g)))
                                  (loop end-g (cons node acc)))
                                (let ((kids (collect-projected-nodes (+ g 1) end-g)))
                                  (loop end-g (append (reverse kids) acc))))))))
                  (unless (= (tree-applier-begin-count st) (tree-applier-end-count st))
                    (raise-assertion-error 'composition-check-invariants!
                                           "tree-applier begin-count != end-count"))
                  (unless (equal? (tas-stack st) (list (tree-applier-root st)))
                    (raise-assertion-error 'composition-check-invariants!
                                           "tree-applier stack did not return to root"))
                  (let ((top-nodes (collect-projected-nodes 0 gc))
                        (root-kids (tree-node-children (tree-applier-root st))))
                    (unless (lists-eq? root-kids top-nodes)
                      (raise-assertion-error
                       'composition-check-invariants!
                       (format #f "tree-applier root children count/identity mismatch (got ~a, expected ~a)"
                               (length root-kids) (length top-nodes)))))))))))
    #t))

(define (call-with-composer-skip-benchmark comp group-idx proc)
  ;; Runs `proc` as `(proc composer)` inside an active read-only <composer> pass
  ;; repeatedly repositioning to `group-idx` (for compiled 100k zero-alloc skip gate 4B).
  (assert-live-composition 'call-with-composer-skip-benchmark comp)
  (let* ((c (composition-composer comp))
         (tbl (composition-slot-table comp))
         (r (open-slot-reader tbl)))
    (set-comp-reader! c r)
    (set-comp-composing?! c #t)
    (set-comp-inserting?! c #f)
    (set-comp-force-recompose?! c #f)
    (set-comp-dirty-ancestors-ht! c #f)
    (set-comp-reconcile-stack! c '())
    (call-with-eval-cleanup
      (lambda ()
        (clear-composer-phase1-scratch! c))
      (lambda ()
        (with-fluid* %current-composer-fluid c
          (lambda ()
            (proc c (lambda ()
                      (set-comp-node-index! c 0)
                      (reader-reposition! r group-idx)))))))))
