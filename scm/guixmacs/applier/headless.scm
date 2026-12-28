;;; guixmacs --- Headless Layout Applier & 3-Phase Frame Session (M2D Step 1)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements %headless-applier (%applier-contract) and <headless-session>,
;;; coupling M2B Compose recomposition, M2C-2 single-pass <layout-node>
;;; measure/place/draw + <focus-manager>, and M2C-1 <text-surface> /
;;; <ansi-encoder> / <tty-input-parser> into a deterministic, 0-byte clean-frame
;;; headless terminal UI driver.
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers (uses call-with-eval-cleanup)
;;;   - INV-CMP4: 0-byte compiled steady-state clean-frame render fast path
;;;   - INV-LAY2: Single-pass measure/place with strict 3-phase dirty isolation
;;;   - INV-TTY3: Synchronized DEC Mode 2026 ANSI delta emission
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs applier headless)
  #:use-module (rnrs bytevectors)
  #:use-module (guixmacs result)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs util)
  #:use-module (guixmacs compose snapshot)
  #:use-module (guixmacs compose runtime)
  #:use-module (guixmacs compose macros)
  #:use-module (guixmacs ui design)
  #:use-module (guixmacs tty surface)
  #:use-module (guixmacs tty ansi)
  #:use-module (guixmacs tty input)
  #:use-module (guixmacs ui layout)
  #:export (%headless-applier
            <headless-session>
            headless-session?
            make-headless-session
            headless-dispose!
            headless-session-disposed?
            headless-width
            headless-height
            headless-root
            headless-composition
            headless-surface
            headless-encoder
            headless-focus-manager
            headless-input-parser
            headless-theme
            headless-set-theme!
            headless-tab-focus-navigation?
            set-headless-tab-focus-navigation?!
            headless-stats
            headless-needs-frame?
            headless-render-frame!
            headless-resize!
            headless-dispatch-event!
            headless-send-key!
            headless-feed-bytes!
            headless-flush-escape-timeout!
            headless-lines
            headless-row-style-spans
            headless-cursor
            headless-snapshot-sexp
            headless-session-check-invariants!))

;;; ============================================================================
;;; 1. Constants & %headless-applier (%applier-contract)
;;; ============================================================================

(define-once %empty-frame-bv #vu8())

(define %layout-current-node    (contract-ref %layout-node-applier 'current-node))
(define %layout-down!           (contract-ref %layout-node-applier 'down!))
(define %layout-up!             (contract-ref %layout-node-applier 'up!))
(define %layout-insert-top!     (contract-ref %layout-node-applier 'insert-top-down!))
(define %layout-insert-bot!     (contract-ref %layout-node-applier 'insert-bottom-up!))
(define %layout-remove!         (contract-ref %layout-node-applier 'remove!))
(define %layout-move!           (contract-ref %layout-node-applier 'move!))
(define %layout-clear!          (contract-ref %layout-node-applier 'clear!))
(define %layout-begin-changes!  (contract-ref %layout-node-applier 'on-begin-changes!))
(define %layout-end-changes!    (contract-ref %layout-node-applier 'on-end-changes!))

(define-implementation %headless-applier %applier-contract
  ((current-node state)
    (%layout-current-node state))
  ((down! state node)
    (%layout-down! state node))
  ((up! state)
    (%layout-up! state))
  ((insert-top-down! state index node)
    (%layout-insert-top! state index node))
  ((insert-bottom-up! state index node)
    (%layout-insert-bot! state index node))
  ((remove! state index count)
    (%layout-remove! state index count))
  ((move! state from to count)
    (%layout-move! state from to count))
  ((clear! state)
    (%layout-clear! state))
  ((on-begin-changes! state)
    (%layout-begin-changes! state))
  ((on-end-changes! state)
    (%layout-end-changes! state)))

;;; ============================================================================
;;; 2. <headless-session> Record, Validation & Lifecycle
;;; ============================================================================

(define-hot-record-type <headless-session>
  (%make-headless-session disposed?
                          width
                          height
                          size-dirty?
                          root
                          applier-state
                          composition
                          surface
                          encoder
                          focus-manager
                          input-parser
                          theme-state
                          tab-focus-navigation?
                          on-event
                          on-dirty!
                          total-frames
                          recompose-frames
                          layout-frames
                          draw-frames
                          ansi-frames
                          last-ansi-bytes)
  headless-session?
  (disposed?             headless-session-disposed?     set-hs-disposed?!)
  (width                 headless-width                 set-hs-width!)
  (height                headless-height                set-hs-height!)
  (size-dirty?           hs-size-dirty?                 set-hs-size-dirty?!)
  (root                  headless-root)
  (applier-state         hs-applier-state)
  (composition           headless-composition)
  (surface               headless-surface)
  (encoder               headless-encoder)
  (focus-manager         headless-focus-manager)
  (input-parser          headless-input-parser)
  (theme-state           hs-theme-state)
  (tab-focus-navigation? headless-tab-focus-navigation? %set-hs-tab-focus-nav?!)
  (on-event              hs-on-event)
  (on-dirty!             hs-on-dirty!)
  (total-frames          hs-total-frames                set-hs-total-frames!)
  (recompose-frames      hs-recompose-frames            set-hs-recompose-frames!)
  (layout-frames         hs-layout-frames               set-hs-layout-frames!)
  (draw-frames           hs-draw-frames                 set-hs-draw-frames!)
  (ansi-frames           hs-ansi-frames                 set-hs-ansi-frames!)
  (last-ansi-bytes       hs-last-ansi-bytes             set-hs-last-ansi-bytes!))

(define (assert-headless-session who sess)
  (unless (headless-session? sess)
    (raise-assertion-error who (format #f "expected <headless-session>, got ~s" sess))))

(define (assert-live-headless-session who sess)
  (assert-headless-session who sess)
  (when (headless-session-disposed? sess)
    (raise-assertion-error who "headless session is disposed")))

(define (assert-session-dim who name val)
  (unless (and (integer? val) (exact? val) (>= val 1) (<= val %max-constraint-dim))
    (raise-assertion-error
     who
     (format #f "~a must be an exact integer in [1, ~a], got ~s"
             name %max-constraint-dim val))))

(define* (make-headless-session content-thunk
                                #:key
                                (width 80)
                                (height 24)
                                (color-mode 'truecolor)
                                (sync-output? #t)
                                (theme %dark-theme)
                                (tab-focus-navigation? #t)
                                (on-event #f)
                                (on-dirty! #f))
  (unless (procedure? content-thunk)
    (raise-assertion-error 'make-headless-session
                           (format #f "expected procedure content-thunk, got ~s" content-thunk)))
  (assert-session-dim 'make-headless-session "width" width)
  (assert-session-dim 'make-headless-session "height" height)
  (unless (ui-theme? theme)
    (raise-assertion-error 'make-headless-session
                           (format #f "expected <ui-theme>, got ~s" theme)))
  (unless (boolean? sync-output?)
    (raise-assertion-error 'make-headless-session
                           (format #f "sync-output? must be boolean, got ~s" sync-output?)))
  (unless (boolean? tab-focus-navigation?)
    (raise-assertion-error 'make-headless-session
                           (format #f "tab-focus-navigation? must be boolean, got ~s"
                                   tab-focus-navigation?)))
  (when (and on-event (not (procedure? on-event)))
    (raise-assertion-error 'make-headless-session
                           (format #f "on-event must be #f or procedure, got ~s" on-event)))
  (when (and on-dirty! (not (procedure? on-dirty!)))
    (raise-assertion-error 'make-headless-session
                           (format #f "on-dirty! must be #f or procedure, got ~s" on-dirty!)))
  (let* ((enc (make-ansi-encoder #:color-mode color-mode #:sync-output? sync-output?))
         (surf (make-text-surface height width))
         (root (make-layout-node #:tag 'root
                                 #:measure-policy (make-box-measure-policy)
                                 #:attached? #t))
         (app-state (make-layout-applier-state root))
         (comp (make-composition #:applier %headless-applier
                                 #:applier-state app-state
                                 #:on-dirty! on-dirty!))
         (fm (make-focus-manager root))
         (parser (make-tty-input-parser))
         (theme-st (make-state theme))
         (mounted? #f))
    (call-with-eval-cleanup
      (lambda ()
        (unless mounted?
          (clear-focus! fm)
          (unless (composition-disposed? comp)
            (composition-dispose! comp))
          (layout-node-dispose-subtree! root)))
      (lambda ()
        (layout-node-attach-subtree! root (composition-frame-observer comp) on-dirty!)
        (composition-set-content!
         comp
         (lambda ()
           (with-composition-locals ((%local-theme (state-ref theme-st)))
             (content-thunk))))
        (let ((sess (%make-headless-session
                     #f
                     width
                     height
                     #t
                     root
                     app-state
                     comp
                     surf
                     enc
                     fm
                     parser
                     theme-st
                     tab-focus-navigation?
                     on-event
                     on-dirty!
                     0
                     1
                     0
                     0
                     0
                     0)))
          (set! mounted? #t)
          sess)))))

(define (headless-dispose! sess)
  (assert-headless-session 'headless-dispose! sess)
  (unless (headless-session-disposed? sess)
    (set-hs-disposed?! sess #t)
    (clear-focus! (headless-focus-manager sess))
    (let ((comp (headless-composition sess)))
      (unless (composition-disposed? comp)
        (composition-dispose! comp)))
    (layout-node-dispose-subtree! (headless-root sess)))
  #t)

(define (set-headless-tab-focus-navigation?! sess enabled?)
  (assert-live-headless-session 'set-headless-tab-focus-navigation?! sess)
  (unless (boolean? enabled?)
    (raise-assertion-error 'set-headless-tab-focus-navigation?!
                           (format #f "expected boolean, got ~s" enabled?)))
  (%set-hs-tab-focus-nav?! sess enabled?)
  #t)

(define (headless-theme sess)
  (assert-headless-session 'headless-theme sess)
  (without-read-observation
   (lambda () (state-peek (hs-theme-state sess)))))

(define (headless-set-theme! sess new-theme)
  (assert-live-headless-session 'headless-set-theme! sess)
  (unless (ui-theme? new-theme)
    (raise-assertion-error 'headless-set-theme!
                           (format #f "expected <ui-theme>, got ~s" new-theme)))
  (unless (eq? new-theme (headless-theme sess))
    (call-with-mutable-snapshot
     (lambda () (state-set! (hs-theme-state sess) new-theme)))
    (layout-node-mark-draw-dirty! (headless-root sess)))
  #t)

(define (headless-stats sess)
  (assert-headless-session 'headless-stats sess)
  `((total-frames . ,(hs-total-frames sess))
    (recompose-frames . ,(hs-recompose-frames sess))
    (layout-frames . ,(hs-layout-frames sess))
    (draw-frames . ,(hs-draw-frames sess))
    (ansi-frames . ,(hs-ansi-frames sess))
    (last-ansi-bytes . ,(hs-last-ansi-bytes sess))))

;;; ============================================================================
;;; 3. 3-Phase Coalesced Frame Engine (0 B Clean-Frame Fast Path)
;;; ============================================================================

(define-inlinable (root-needs-layout-now? root)
  (or (not (layout-node-measured? root))
      (layout-node-layout-dirty? root)
      (layout-node-child-layout-dirty? root)))

(define-inlinable (root-needs-draw-now? root surf)
  (or (not (surface-front-valid? surf))
      (layout-node-draw-dirty? root)
      (layout-node-child-draw-dirty? root)))

(define (headless-needs-frame? sess)
  (assert-live-headless-session 'headless-needs-frame? sess)
  (let ((root (headless-root sess))
        (comp (headless-composition sess))
        (surf (headless-surface sess)))
    (layout-tree-drain-dirty! root)
    (or (hs-size-dirty? sess)
        (composition-peek-pending-work? comp)
        (root-needs-layout-now? root)
        (root-needs-draw-now? root surf))))

(define (headless-render-dirty-frame! sess comp root surf)
  (let ((fm (headless-focus-manager sess))
        (enc (headless-encoder sess)))
    ;; Bounded convergence (at most 2 passes) so post-layout focus-repair! callbacks
    ;; that mutate reactive state settle before Phase 3 Draw in the exact same frame.
    (let converge ((pass 0) (force-draw? (hs-size-dirty? sess)))
      (when (snapshot-has-pending-changes? (global-snapshot))
        (snapshot-send-apply-notifications!))
      (let ((did-recomp?
             (if (composition-peek-pending-work? comp)
                 (begin
                   (composition-recompose! comp)
                   (set-hs-recompose-frames! sess (+ (hs-recompose-frames sess) 1))
                   #t)
                 #f)))
        (layout-tree-drain-dirty! root)
        (let* ((was-size-dirty? (hs-size-dirty? sess))
               (next-force-draw? (or force-draw? was-size-dirty?))
               (did-layout?
                (if (or was-size-dirty? (root-needs-layout-now? root))
                    (begin
                      (layout-tree-measure!
                       root
                       (tight-constraints (headless-width sess)
                                          (headless-height sess)))
                      (when was-size-dirty?
                        (set-hs-size-dirty?! sess #f))
                      (set-hs-layout-frames! sess (+ (hs-layout-frames sess) 1))
                      #t)
                    #f)))
          (when (or did-recomp? did-layout?)
            (focus-repair! fm)
            (when (snapshot-has-pending-changes? (global-snapshot))
              (snapshot-send-apply-notifications!))
            (layout-tree-drain-dirty! root))
          (if (and (< pass 1)
                   (or did-recomp? did-layout?)
                   (or (composition-peek-pending-work? comp)
                       (hs-size-dirty? sess)
                       (root-needs-layout-now? root)))
              (converge (+ pass 1) next-force-draw?)
              (begin
                (layout-tree-drain-dirty! root)
                (if (or next-force-draw? (root-needs-draw-now? root surf))
                    (begin
                      ;; Clear stale cursor from previous frame so unmounted prompts leave zero ghost cursor.
                      (surface-set-cursor! surf 0 0 #:visible? #f)
                      (surface-clear! surf (theme-face (headless-theme sess) 'default))
                      (layout-tree-draw! root surf #:clear? #f)
                      (set-hs-draw-frames! sess (+ (hs-draw-frames sess) 1))
                      (let* ((bv (ansi-present-surface! enc surf))
                             (n (bytevector-length bv)))
                        (set-hs-last-ansi-bytes! sess n)
                        (when (> n 0)
                          (set-hs-ansi-frames! sess (+ (hs-ansi-frames sess) 1)))
                        bv))
                    (begin
                      (when (not (= (hs-last-ansi-bytes sess) 0))
                        (set-hs-last-ansi-bytes! sess 0))
                      %empty-frame-bv)))))))))

(define (headless-render-frame! sess)
  ;; Zero-allocation clean-frame fast path (INV-CMP4): no local set! boxes or closures.
  (assert-live-headless-session 'headless-render-frame! sess)
  (set-hs-total-frames! sess (+ (hs-total-frames sess) 1))
  (let ((comp (headless-composition sess))
        (root (headless-root sess))
        (surf (headless-surface sess)))
    (layout-tree-drain-dirty! root)
    (if (and (not (hs-size-dirty? sess))
             (not (composition-peek-pending-work? comp))
             (not (root-needs-layout-now? root))
             (not (root-needs-draw-now? root surf)))
        (begin
          (when (not (= (hs-last-ansi-bytes sess) 0))
            (set-hs-last-ansi-bytes! sess 0))
          %empty-frame-bv)
        (headless-render-dirty-frame! sess comp root surf))))

;;; ============================================================================
;;; 4. Viewport Resize & Streaming Input / Focus Routing
;;; ============================================================================

(define (headless-resize! sess width height)
  (assert-live-headless-session 'headless-resize! sess)
  (assert-session-dim 'headless-resize! "width" width)
  (assert-session-dim 'headless-resize! "height" height)
  (unless (and (= width (headless-width sess))
               (= height (headless-height sess)))
    (set-hs-width! sess width)
    (set-hs-height! sess height)
    (surface-resize! (headless-surface sess) height width)
    (set-hs-size-dirty?! sess #t)
    (let ((root (headless-root sess)))
      (layout-node-mark-layout-dirty! root)
      (layout-node-mark-draw-dirty! root)))
  #t)

(define (invoke-event-fallback sess ev)
  (let ((cb (hs-on-event sess)))
    (and cb (and (cb ev) #t))))

(define (headless-dispatch-event! sess ev)
  (assert-live-headless-session 'headless-dispatch-event! sess)
  (cond
   ((key-event? ev)
    (let ((root (headless-root sess))
          (fm (headless-focus-manager sess)))
      (cond
       ((dispatch-key-to-layout! root fm ev) #t)
       ((and (headless-tab-focus-navigation? sess)
             (not (eq? (key-event-kind ev) 'release))
             (eq? (key-event-key ev) 'tab))
        (let ((mods (key-event-mods ev)))
          (cond
           ((= mods MOD_NONE)
            (if (focus-next! fm) #t (invoke-event-fallback sess ev)))
           ((= mods MOD_SHIFT)
            (if (focus-prev! fm) #t (invoke-event-fallback sess ev)))
           (else
            (invoke-event-fallback sess ev)))))
       (else
        (invoke-event-fallback sess ev)))))
   ((capability-event? ev)
    (when (and (eq? (capability-event-kind ev) 'decrpm)
               (pair? (capability-event-value ev))
               (equal? (car (capability-event-value ev)) 2026))
      (let ((ps (cdr (capability-event-value ev))))
        (cond
         ((memv ps '(1 2 3))
          (set-ansi-encoder-sync-output?! (headless-encoder sess) #t))
         ((memv ps '(0 4))
          (set-ansi-encoder-sync-output?! (headless-encoder sess) #f)))))
    (invoke-event-fallback sess ev))
   ((or (paste-event? ev) (mouse-event? ev) (focus-event? ev))
    (invoke-event-fallback sess ev))
   (else
    (raise-assertion-error 'headless-dispatch-event!
                           (format #f "expected terminal input event, got ~s" ev)))))

(define* (headless-send-key! sess key #:optional (mods MOD_NONE) (kind 'press))
  (assert-live-headless-session 'headless-send-key! sess)
  (headless-dispatch-event! sess (make-key-event key mods kind)))

(define* (headless-feed-bytes! sess bv #:optional (start 0) (count #f))
  (assert-live-headless-session 'headless-feed-bytes! sess)
  (let ((evs (tty-input-feed! (headless-input-parser sess) bv start count)))
    (for-each (lambda (ev) (headless-dispatch-event! sess ev)) evs)
    evs))

(define (headless-flush-escape-timeout! sess)
  (assert-live-headless-session 'headless-flush-escape-timeout! sess)
  (let ((evs (tty-input-flush-timeout! (headless-input-parser sess))))
    (for-each (lambda (ev) (headless-dispatch-event! sess ev)) evs)
    evs))

;;; ============================================================================
;;; 5. Golden Snapshot & Invariant Verification API
;;; ============================================================================

(define* (headless-lines sess #:key (buffer 'back) (trim-trailing? #t))
  (assert-live-headless-session 'headless-lines sess)
  (surface->lines (headless-surface sess)
                  #:buffer buffer
                  #:trim-trailing? trim-trailing?))

(define* (headless-row-style-spans sess row #:key (buffer 'back))
  (assert-live-headless-session 'headless-row-style-spans sess)
  (surface-row-style-spans (headless-surface sess) row #:buffer buffer))

(define* (headless-cursor sess #:key (buffer 'back))
  (assert-live-headless-session 'headless-cursor sess)
  (let ((surf (headless-surface sess)))
    (cond
     ((eq? buffer 'back)
      `((visible? . ,(surface-cursor-visible? surf))
        (row . ,(surface-cursor-row surf))
        (col . ,(surface-cursor-col surf))
        (shape . ,(surface-cursor-shape surf))))
     ((eq? buffer 'front)
      `((visible? . ,(surface-front-cursor-visible? surf))
        (row . ,(surface-front-cursor-row surf))
        (col . ,(surface-front-cursor-col surf))
        (shape . ,(surface-front-cursor-shape surf))))
     (else
      (raise-assertion-error 'headless-cursor
                             (format #f "buffer must be 'back or 'front, got ~s" buffer))))))

(define* (headless-snapshot-sexp sess #:key (trim-trailing? #t))
  (assert-live-headless-session 'headless-snapshot-sexp sess)
  (unless (boolean? trim-trailing?)
    (raise-assertion-error 'headless-snapshot-sexp
                           (format #f "trim-trailing? must be boolean, got ~s" trim-trailing?)))
  `((width . ,(headless-width sess))
    (height . ,(headless-height sess))
    (theme . ,(ui-theme-name (headless-theme sess)))
    (focused-id . ,(focus-current-id (headless-focus-manager sess)))
    (cursor . ,(headless-cursor sess))
    (stats . ,(headless-stats sess))
    (lines . ,(headless-lines sess #:trim-trailing? trim-trailing?))))

(define (headless-session-check-invariants! sess)
  (assert-headless-session 'headless-session-check-invariants! sess)
  (let ((comp (headless-composition sess))
        (root (headless-root sess))
        (surf (headless-surface sess))
        (fm (headless-focus-manager sess)))
    (if (headless-session-disposed? sess)
        (begin
          (unless (composition-disposed? comp)
            (raise-assertion-error 'headless-session-check-invariants!
                                   "disposed session has live composition"))
          (when (layout-node-attached? root)
            (raise-assertion-error 'headless-session-check-invariants!
                                   "disposed session root is still attached"))
          (when (focus-current-node fm)
            (raise-assertion-error 'headless-session-check-invariants!
                                   "disposed session retained active focus")))
        (begin
          (unless (and (= (surface-rows surf) (headless-height sess))
                       (= (surface-cols surf) (headless-width sess)))
            (raise-assertion-error 'headless-session-check-invariants!
                                   "surface dimensions disagree with headless session"))
          (unless (eq? (focus-manager-root fm) root)
            (raise-assertion-error 'headless-session-check-invariants!
                                   "focus-manager root disagrees with headless session root"))
          (composition-check-invariants! comp)
          (layout-node-check-invariants! root)
          (text-surface-check-invariants! surf)
          (when (and (layout-node-measured? root)
                     (not (hs-size-dirty? sess)))
            (unless (and (= (layout-node-width root) (headless-width sess))
                         (= (layout-node-height root) (headless-height sess)))
              (raise-assertion-error
               'headless-session-check-invariants!
               (format #f "measured root ~ax~a disagrees with viewport ~ax~a"
                       (layout-node-width root) (layout-node-height root)
                       (headless-width sess) (headless-height sess)))))))
    #t))
