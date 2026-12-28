;;; guixmacs --- Golden Layout, 3-Phase Isolation, 0-Alloc & Fuzzer Suite (M2D Step 1)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (srfi srfi-64)
             (rnrs bytevectors)
             (system base compile)
             (system vm program)
             (guixmacs result)
             (guixmacs util)
             (guixmacs compose snapshot)
             (guixmacs compose runtime)
             (guixmacs compose macros)
             (guixmacs ui design)
             (guixmacs tty surface)
             (guixmacs tty ansi)
             (guixmacs tty input)
             (guixmacs ui modifier)
             (guixmacs ui layout)
             (guixmacs ui foundation)
             (guixmacs applier headless))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-layout-golden.scm"))
                "/test-support.scm"))

(define (compiled-proc? proc suffix)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file)
                     (string-suffix? suffix file)))))))

(define %headless-compiled?
  (and (compiled-proc? headless-render-frame! "headless.scm")
       (compiled-proc? layout-tree-measure! "layout.scm")
       (compiled-proc? measure-and-wrap-text "foundation.scm")))

(define (raises-assertion? thunk)
  (let ((caught #f))
    (with-exception-handler
      (lambda (ex) (set! caught (assertion-failure? ex)))
      thunk
      #:unwind? #t)
    caught))

(define (bv-prefix? bv prefix-bv)
  (let ((n (bytevector-length bv))
        (m (bytevector-length prefix-bv)))
    (and (>= n m)
         (let lp ((i 0))
           (cond
            ((>= i m) #t)
            ((= (bytevector-u8-ref bv i) (bytevector-u8-ref prefix-bv i))
             (lp (+ i 1)))
            (else #f))))))

(define (bv-suffix? bv suffix-bv)
  (let ((n (bytevector-length bv))
        (m (bytevector-length suffix-bv)))
    (and (>= n m)
         (let ((off (- n m)))
           (let lp ((i 0))
             (cond
              ((>= i m) #t)
              ((= (bytevector-u8-ref bv (+ off i)) (bytevector-u8-ref suffix-bv i))
               (lp (+ i 1)))
              (else #f)))))))

(define %sync-begin-bv (string->utf8 "\x1b[?2026h"))
(define %sync-end-bv   (string->utf8 "\x1b[?2026l"))

(test-begin "guixmacs-layout-golden")

;;; ============================================================================
;;; Group 1: Multi-Pane Golden Workspace, Virtualized Subcompose, Overlay,
;;;          Cursor Reset & DEC 2026 Synchronized ANSI Output
;;; ============================================================================

(test-group "golden-multi-pane-workspace-and-ansi-sync"
  (let* ((scroll-top (make-state 0))
         (show-modal? (make-state #f))
         (status-msg (make-state "READY"))
         (sidebar-keys '())
         (main-keys '())
         (fallback-events '())
         (dirty-phases '())
         (sidebar-mod
          (modifier (fill-max-size)
                    (focus-target #:id 'sidebar)
                    (on-key-event
                     (lambda (ev)
                       (if (eq? (key-event-key ev) #\s)
                           (begin
                             (set! sidebar-keys (cons (key-event-key ev) sidebar-keys))
                             #t)
                           #f)))))
         (main-mod
          (modifier (fill-max-size)
                    (focus-target #:id 'main)
                    (on-key-event
                     (lambda (ev)
                       (cond
                        ((eq? (key-event-key ev) #\j)
                         (set! main-keys (cons #\j main-keys))
                         (call-with-mutable-snapshot
                          (lambda () (state-set! scroll-top (+ (state-ref scroll-top) 1))))
                         #t)
                        ((eq? (key-event-key ev) #\k)
                         (set! main-keys (cons #\k main-keys))
                         (call-with-mutable-snapshot
                          (lambda () (state-set! scroll-top (max 0 (- (state-ref scroll-top) 1)))))
                         #t)
                        (else #f))))))
         (subcompose-measure
          (lambda (_node constraints subcompose!)
            (let* ((top (state-ref scroll-top))
                   (w (if (constraints-has-bounded-w? constraints)
                          (constraints-max-w constraints)
                          25))
                   (h (if (constraints-has-bounded-h? constraints)
                          (constraints-max-h constraints)
                          7)))
              (do ((i 0 (+ i 1))) ((>= i h))
                (let* ((idx (+ top i))
                       (nodes
                        (subcompose! idx 'line-row
                                     (lambda ()
                                       (Text (format #f "Line ~3,'0d: body" idx)
                                             #:modifier (modifier (fill-max-width) (height 1))
                                             #:overflow 'ellipsis)))))
                  (when (pair? nodes)
                    (let ((n (car nodes)))
                      (measure-layout-node! n (tight-constraints w 1))
                      (place-layout-node! n 0 i)))))
              (pack-size w h))))
         (modal-box-mod
          (modifier (size 18 3)
                    (background (theme-face %dark-theme 'status-bar-active))
                    (border #:style (theme-face %dark-theme 'border))
                    (focus-target #:id 'modal)
                    (draw-behind
                     (lambda (surf x y _w _h)
                       ;; Place terminal cursor inside the modal prompt input area
                       (surface-set-cursor! surf (+ y 1) (+ x 9)
                                            #:visible? #t #:shape 'bar)))))
         (sess
          (make-headless-session
           (lambda ()
             (Column
              #:modifier (fill-max-size)
              #:content
              (lambda ()
                ;; Row 0: Header bar
                (Row #:modifier (modifier (fill-max-width) (height 1))
                     #:content
                     (lambda ()
                       (Text "Guixmacs" #:style 'keyword)
                       (Spacer #:modifier (weight 1.0))
                       (Text "漢字" #:style 'status-bar-active)))
                ;; Row 1: Horizontal divider
                (Divider)
                ;; Rows 2..8: SplitPane (ratio=0.35 on 40 cols -> 14 | 1 | 25)
                (SplitPane
                 (lambda ()
                   (Column #:modifier sidebar-mod
                           #:content
                           (lambda ()
                             (Text "Files" #:style 'keyword)
                             (Text "a.scm")
                             (Text "b.scm"))))
                 (lambda ()
                   (SubcomposeLayout subcompose-measure
                                     #:modifier main-mod
                                     #:pool-capacity 8))
                 #:modifier (modifier (fill-max-width) (weight 1.0))
                 #:ratio 0.35)
                ;; Row 9: Status bar
                (Row #:modifier (modifier (fill-max-width) (height 1))
                     #:content
                     (lambda ()
                       (Text (string-append "STATUS: " (state-ref status-msg))
                             #:style 'status-bar)))))
             ;; Conditional modal overlay (z-index 100)
             (when (state-ref show-modal?)
               (Overlay
                #:z-index 100
                #:content-alignment 'center
                #:content
                (lambda ()
                  (Box #:modifier modal-box-mod
                       #:content-alignment 'center-start
                       #:content
                       (lambda ()
                         (Text " Prompt:")))))))
           #:width 40
           #:height 10
           #:color-mode 'truecolor
           #:sync-output? #t
           #:theme %dark-theme
           #:on-event (lambda (ev)
                        (set! fallback-events (cons ev fallback-events))
                        #t)
           #:on-dirty! (lambda (ph)
                         (set! dirty-phases (cons ph dirty-phases))))))

    (test-assert "initial session needs frame" (headless-needs-frame? sess))
    (let ((bv1 (headless-render-frame! sess)))
      (test-assert "frame 1 emits non-empty ANSI bytes" (> (bytevector-length bv1) 0))
      (test-assert "frame 1 starts with DEC 2026 sync begin" (bv-prefix? bv1 %sync-begin-bv))
      (test-assert "frame 1 ends with DEC 2026 sync end" (bv-suffix? bv1 %sync-end-bv))
      (test-assert "frame 1 invariants pass" (headless-session-check-invariants! sess))
      (test-equal "post-frame-1 needs-frame? is #f" #f (headless-needs-frame? sess))
      (test-equal "post-frame-1 cursor hidden"
                  #f (assq-ref (headless-cursor sess) 'visible?))

      ;; Exact golden 40x10 frame verification
      (let ((lines (headless-lines sess #:trim-trailing? #t)))
        (test-equal "golden line count is 10" 10 (length lines))
        (test-equal "golden row 0 header with CJK right-align"
                    (string-append "Guixmacs" (make-string 28 #\space) "漢字")
                    (list-ref lines 0))
        (test-equal "golden row 1 full-width divider"
                    (make-string 40 #\─)
                    (list-ref lines 1))
        (test-equal "golden row 2 split pane sidebar+body"
                    "Files         │Line 000: body"
                    (list-ref lines 2))
        (test-equal "golden row 3 split pane sidebar+body"
                    "a.scm         │Line 001: body"
                    (list-ref lines 3))
        (test-equal "golden row 4 split pane sidebar+body"
                    "b.scm         │Line 002: body"
                    (list-ref lines 4))
        (test-equal "golden row 8 split pane empty sidebar+body"
                    "              │Line 006: body"
                    (list-ref lines 8))
        (test-equal "golden row 9 status bar"
                    "STATUS: READY"
                    (list-ref lines 9)))

      ;; Style span verification against active %dark-theme
      (let ((r0-spans (headless-row-style-spans sess 0)))
        (test-equal "row 0 col 0..8 has dark keyword face"
                    (list 0 8 (theme-face %dark-theme 'keyword))
                    (car r0-spans))
        (test-equal "row 0 col 36..40 has dark status-bar-active face"
                    (list 36 40 (theme-face %dark-theme 'status-bar-active))
                    (last r0-spans)))

      ;; Deterministic snapshot sexp structure
      (let ((snap (headless-snapshot-sexp sess)))
        (test-equal "snapshot width" 40 (assq-ref snap 'width))
        (test-equal "snapshot height" 10 (assq-ref snap 'height))
        (test-equal "snapshot theme" 'dark (assq-ref snap 'theme))
        (test-equal "snapshot lines count" 10 (length (assq-ref snap 'lines)))))

    ;; Show modal overlay -> renders centered box + sets visible bar cursor
    (call-with-mutable-snapshot (lambda () (state-set! show-modal? #t)))
    (let ((bv-modal (headless-render-frame! sess)))
      (test-assert "modal frame emits delta bytes" (> (bytevector-length bv-modal) 0))
      (test-assert "modal frame invariants pass" (headless-session-check-invariants! sess))
      (let ((cur (headless-cursor sess))
            (lines (headless-lines sess #:trim-trailing? #t)))
        (test-equal "modal cursor visible?" #t (assq-ref cur 'visible?))
        (test-equal "modal cursor shape is bar" 'bar (assq-ref cur 'shape))
        (test-assert "modal text painted on center row"
                     (any (lambda (ln) (string-contains ln "Prompt:")) lines))))

    ;; Focus modal, then close modal -> cursor MUST reset to hidden (no ghost cursor!)
    ;; and focus repairs cleanly to first focusable ('sidebar)
    (test-equal "request focus on modal" #t (request-focus! (headless-focus-manager sess) 'modal))
    (test-equal "focused id is modal" 'modal (focus-current-id (headless-focus-manager sess)))
    (call-with-mutable-snapshot (lambda () (state-set! show-modal? #f)))
    (let ((bv-close (headless-render-frame! sess)))
      (test-assert "modal-close frame emits delta bytes" (> (bytevector-length bv-close) 0))
      (test-equal "modal-close clears ghost cursor (back)"
                  #f (assq-ref (headless-cursor sess #:buffer 'back) 'visible?))
      (test-equal "modal-close clears ghost cursor (front)"
                  #f (assq-ref (headless-cursor sess #:buffer 'front) 'visible?))
      (test-equal "modal-close repaired focus to sidebar"
                  'sidebar (focus-current-id (headless-focus-manager sess)))
      (test-equal "modal-close restores row 4 split pane text"
                  "b.scm         │Line 002: body"
                  (list-ref (headless-lines sess) 4)))

    ;; DECRPM Mode 2026 capability reply auto-toggles encoder sync-output?
    (let ((evs-off (headless-feed-bytes! sess (string->utf8 "\x1b[?2026;4$y"))))
      (test-equal "DECRPM 2026;4 parsed 1 capability event" 1 (length evs-off))
      (test-equal "DECRPM 2026;4 disables sync-output?"
                  #f (ansi-encoder-sync-output? (headless-encoder sess)))
      (call-with-mutable-snapshot (lambda () (state-set! status-msg "NO-SYNC")))
      (let ((bv-nosync (headless-render-frame! sess)))
        (test-assert "no-sync dirty frame emits bytes" (> (bytevector-length bv-nosync) 0))
        (test-assert "no-sync frame omits DEC 2026 begin" (not (bv-prefix? bv-nosync %sync-begin-bv)))
        (test-assert "no-sync frame omits DEC 2026 end" (not (bv-suffix? bv-nosync %sync-end-bv)))))
    (headless-feed-bytes! sess (string->utf8 "\x1b[?2026;1$y"))
    (test-equal "DECRPM 2026;1 re-enables sync-output?"
                #t (ansi-encoder-sync-output? (headless-encoder sess)))

    ;; Validation errors & disposal invariants
    (test-assert "invalid width raises assertion"
                 (raises-assertion? (lambda () (make-headless-session (lambda () #f) #:width 0))))
    (test-assert "invalid resize height raises assertion"
                 (raises-assertion? (lambda () (headless-resize! sess 40 0))))
    (test-assert "invalid event object raises assertion"
                 (raises-assertion? (lambda () (headless-dispatch-event! sess 'bogus))))
    (headless-dispose! sess)
    (test-equal "disposed? is #t" #t (headless-session-disposed? sess))
    (test-assert "disposed session invariants pass" (headless-session-check-invariants! sess))
    (test-equal "double dispose is idempotent" #t (headless-dispose! sess))
    (test-assert "render on disposed session raises assertion"
                 (raises-assertion? (lambda () (headless-render-frame! sess))))))

;;; ============================================================================
;;; Group 2: Strict 3-Phase Frame Counter Isolation, Theme Switching,
;;;          Resize, Streaming Input & Same-Frame Focus-Repair Convergence
;;; ============================================================================

(test-group "three-phase-isolation-theme-resize-and-input"
  (let* ((recomp-text (make-state "Alpha"))
         (layout-dx (make-state 0))
         (draw-hi? (make-state #f))
         (scroll-top (make-state 0))
         (show-modal? (make-state #t))
         (sidebar-focused? (make-state #f))
         (preview-caught '())
         (fallback-keys '())
         ;; Stable closures (eq? preserved across recompositions) for phase isolation
         (offset-fn (lambda () (pack-offset (state-ref layout-dx) 0)))
         (draw-style-fn
          (lambda ()
            (theme-face %dark-theme (if (state-ref draw-hi?) 'error 'keyword))))
         (root-preview-mod
          (modifier (fill-max-size)
                    (on-preview-key-event
                     (lambda (ev)
                       (if (and (eq? (key-event-key ev) #\g)
                                (= (key-event-mods ev) MOD_CTRL))
                           (begin
                             (set! preview-caught (cons ev preview-caught))
                             #t)
                           #f)))))
         (sidebar-focus-mod
          (modifier (focus-target
                     #:id 'sidebar
                     #:on-focus-change
                     (lambda (f?)
                       (call-with-mutable-snapshot
                        (lambda () (state-set! sidebar-focused? f?)))))))
         (main-focus-mod
          (modifier (focus-target #:id 'main)
                    (on-key-event
                     (lambda (ev)
                       (if (eq? (key-event-key ev) #\j)
                           (begin
                             (call-with-mutable-snapshot
                              (lambda () (state-set! scroll-top (+ (state-ref scroll-top) 5))))
                             #t)
                           #f)))))
         (modal-focus-mod
          (modifier (size 10 3) (focus-target #:id 'modal)))
         (offset-mod (offset offset-fn))
         (sess
          (make-headless-session
           (lambda ()
             (Column
              #:modifier root-preview-mod
              #:content
              (lambda ()
                (Text (state-ref recomp-text)
                      #:modifier offset-mod
                      #:style draw-style-fn)
                (Text "ThemeLabel" #:style 'keyword)
                (Text (if (state-ref sidebar-focused?) "[SIDEBAR*]" "[sidebar]")
                      #:modifier sidebar-focus-mod)
                (Text (format #f "Scroll=~a" (state-ref scroll-top))
                      #:modifier main-focus-mod)))
             (when (state-ref show-modal?)
               (Overlay #:z-index 50
                        #:content
                        (lambda ()
                          (Box #:modifier modal-focus-mod
                               #:content (lambda () (Text "MODAL")))))))
           #:width 40
           #:height 10
           #:theme %dark-theme
           #:on-event (lambda (ev)
                        (set! fallback-keys (cons ev fallback-keys))
                        #t))))

    ;; Frame 1: initial layout + draw
    (headless-render-frame! sess)
    (let ((s1 (headless-stats sess)))
      (test-equal "after frame 1 stats (recomp layout draw)"
                  '(1 1 1)
                  (list (assq-ref s1 'recompose-frames)
                        (assq-ref s1 'layout-frames)
                        (assq-ref s1 'draw-frames))))

    ;; 1. Clean idle frame -> +0/+0/+0 and 0 bytes
    (let ((s0 (headless-stats sess))
          (bv (headless-render-frame! sess))
          (s1 (headless-stats sess)))
      (test-equal "clean frame emits 0 bytes" 0 (bytevector-length bv))
      (test-equal "clean frame delta (+0 recomp, +0 layout, +0 draw)"
                  '(0 0 0)
                  (list (- (assq-ref s1 'recompose-frames) (assq-ref s0 'recompose-frames))
                        (- (assq-ref s1 'layout-frames) (assq-ref s0 'layout-frames))
                        (- (assq-ref s1 'draw-frames) (assq-ref s0 'draw-frames)))))

    ;; 2. Draw-only state mutation -> +0 recompose, +0 layout, +1 draw
    (let ((s0 (headless-stats sess)))
      (call-with-mutable-snapshot (lambda () (state-set! draw-hi? #t)))
      (let* ((bv (headless-render-frame! sess))
             (s1 (headless-stats sess)))
        (test-assert "draw-only mutation emits ANSI bytes" (> (bytevector-length bv) 0))
        (test-equal "draw-only mutation deltas (+0 recomp, +0 layout, +1 draw)"
                    '(0 0 1)
                    (list (- (assq-ref s1 'recompose-frames) (assq-ref s0 'recompose-frames))
                          (- (assq-ref s1 'layout-frames) (assq-ref s0 'layout-frames))
                          (- (assq-ref s1 'draw-frames) (assq-ref s0 'draw-frames))))
        (test-equal "row 0 col 0 updated to dark error face"
                    (theme-face %dark-theme 'error)
                    (surface-cell-style (headless-surface sess) 0 0))))

    ;; 3. Layout-only state mutation (offset lambda) -> +0 recompose, +1 layout, +1 draw
    (let ((s0 (headless-stats sess)))
      (call-with-mutable-snapshot (lambda () (state-set! layout-dx 3)))
      (let* ((bv (headless-render-frame! sess))
             (s1 (headless-stats sess)))
        (test-assert "layout-only mutation emits ANSI bytes" (> (bytevector-length bv) 0))
        (test-equal "layout-only mutation deltas (+0 recomp, +1 layout, +1 draw)"
                    '(0 1 1)
                    (list (- (assq-ref s1 'recompose-frames) (assq-ref s0 'recompose-frames))
                          (- (assq-ref s1 'layout-frames) (assq-ref s0 'layout-frames))
                          (- (assq-ref s1 'draw-frames) (assq-ref s0 'draw-frames))))
        (test-equal "row 0 shifted right by 3 columns"
                    "   Alpha"
                    (list-ref (headless-lines sess) 0))))

    ;; 4. Live theme switch (%dark-theme -> %light-theme) -> +1 recompose, +0 layout, +1 draw
    (let ((s0 (headless-stats sess)))
      (headless-set-theme! sess %light-theme)
      (let* ((bv (headless-render-frame! sess))
             (s1 (headless-stats sess)))
        (test-assert "theme switch emits ANSI bytes" (> (bytevector-length bv) 0))
        (test-equal "theme switch deltas (+1 recomp, +0 layout, +1 draw)"
                    '(1 0 1)
                    (list (- (assq-ref s1 'recompose-frames) (assq-ref s0 'recompose-frames))
                          (- (assq-ref s1 'layout-frames) (assq-ref s0 'layout-frames))
                          (- (assq-ref s1 'draw-frames) (assq-ref s0 'draw-frames))))
        (test-equal "headless-theme is now %light-theme" %light-theme (headless-theme sess))
        (test-equal "row 1 ThemeLabel uses light keyword face"
                    (theme-face %light-theme 'keyword)
                    (surface-cell-style (headless-surface sess) 1 0))))

    ;; 5. Structural text width mutation -> +1 recompose, +1 layout, +1 draw
    (let ((s0 (headless-stats sess)))
      (call-with-mutable-snapshot (lambda () (state-set! recomp-text "AlphaBeta")))
      (let* ((bv (headless-render-frame! sess))
             (s1 (headless-stats sess)))
        (test-assert "structural mutation emits ANSI bytes" (> (bytevector-length bv) 0))
        (test-equal "structural mutation deltas (+1 recomp, +1 layout, +1 draw)"
                    '(1 1 1)
                    (list (- (assq-ref s1 'recompose-frames) (assq-ref s0 'recompose-frames))
                          (- (assq-ref s1 'layout-frames) (assq-ref s0 'layout-frames))
                          (- (assq-ref s1 'draw-frames) (assq-ref s0 'draw-frames))))
        (test-equal "row 0 updated with shifted new text"
                    "   AlphaBeta"
                    (list-ref (headless-lines sess) 0))))

    ;; 6. Same-frame post-layout focus-repair! convergence on modal unmount
    (test-equal "focus modal before closing"
                #t (request-focus! (headless-focus-manager sess) 'modal))
    (test-equal "sidebar-focused? is #f while modal focused" #f (state-peek sidebar-focused?))
    (call-with-mutable-snapshot (lambda () (state-set! show-modal? #f)))
    (headless-render-frame! sess)
    (test-equal "single render-frame! repaired focus to sidebar"
                'sidebar (focus-current-id (headless-focus-manager sess)))
    (test-equal "sidebar on-focus-change updated state to #t"
                #t (state-peek sidebar-focused?))
    (test-equal "single render-frame! already painted converged [SIDEBAR*]"
                "[SIDEBAR*]" (list-ref (headless-lines sess) 2))
    (test-equal "no residual dirty work after convergence" #f (headless-needs-frame? sess))

    ;; 7. Streaming input: Tab / Shift+Tab, Kitty CSI-u, Preview Capture Ctrl-G, Lone ESC timeout
    (headless-feed-bytes! sess (string->utf8 "\t"))
    (test-equal "Tab cycles focus sidebar -> main"
                'main (focus-current-id (headless-focus-manager sess)))
    ;; Split Kitty CSI-u "\x1b[106;1u" (#\j press) across 1-byte chunks!
    (let ((kitty-j (string->utf8 "\x1b[106;1u")))
      (do ((i 0 (+ i 1))) ((>= i (bytevector-length kitty-j)))
        (headless-feed-bytes! sess kitty-j i 1)))
    (headless-render-frame! sess)
    (test-equal "1-byte chunked Kitty CSI-u 'j' scrolled main by +5"
                "Scroll=5" (list-ref (headless-lines sess) 3))
    ;; Shift+Tab (ESC [ Z) cycles focus backwards main -> sidebar
    (headless-feed-bytes! sess (string->utf8 "\x1b[Z"))
    (test-equal "Shift+Tab cycles focus main -> sidebar"
                'sidebar (focus-current-id (headless-focus-manager sess)))
    ;; Preview capture on root intercepts Ctrl+G (#vu8(7)) before child/fallback
    (let ((fb-before (length fallback-keys)))
      (headless-feed-bytes! sess #vu8(7))
      (test-equal "root on-preview-key-event captured Ctrl+G" 1 (length preview-caught))
      (test-equal "Ctrl+G did not leak to fallback on-event" fb-before (length fallback-keys)))
    ;; Lone ESC stays pending until headless-flush-escape-timeout!
    (test-equal "lone ESC returns empty event list immediately"
                '() (headless-feed-bytes! sess #vu8(27)))
    (test-equal "parser reports pending-escape? #t"
                #t (tty-input-pending-escape? (headless-input-parser sess)))
    (let ((esc-evs (headless-flush-escape-timeout! sess)))
      (test-assert "flush-escape-timeout! emits list with escape key-event"
                   (and (= (length esc-evs) 1)
                        (key-event? (car esc-evs))
                        (eq? (key-event-key (car esc-evs)) 'escape)))
      (test-assert "unhandled escape reached fallback on-event"
                   (and (pair? fallback-keys)
                        (key-event? (car fallback-keys))
                        (eq? (key-event-key (car fallback-keys)) 'escape))))

    ;; 8. Viewport resize cycle & invariants
    (for-each
     (lambda (dims)
       (let ((w (car dims)) (h (cdr dims)))
         (headless-resize! sess w h)
         (test-assert "resize marks needs-frame?" (headless-needs-frame? sess))
         (let ((bv (headless-render-frame! sess)))
           (test-assert "post-resize frame emits ANSI bytes" (> (bytevector-length bv) 0))
           (test-equal "resize updates width" w (headless-width sess))
           (test-equal "resize updates height" h (headless-height sess))
           (test-equal "resize updates surface rows" h (surface-rows (headless-surface sess)))
           (test-equal "resize updates surface cols" w (surface-cols (headless-surface sess)))
           (test-assert "post-resize invariants hold" (headless-session-check-invariants! sess)))))
     '((24 . 8) (60 . 16) (40 . 10)))

    (headless-dispose! sess)))

;;; ============================================================================
;;; Group 3: Compiled 0-Byte Clean-Frame Steady-State Gate (INV-CMP4)
;;; ============================================================================

(test-group "compiled-zero-allocation-clean-frame-gate"
  (when %headless-compiled?
    (let* ((scroll-top (make-state 0))
           (sub-measure
            (lambda (_node c subcompose!)
              (let ((top (state-ref scroll-top))
                    (w (constraints-max-w c))
                    (h (constraints-max-h c)))
                (do ((i 0 (+ i 1))) ((>= i (min h 4)))
                  (let ((nodes (subcompose! (+ top i) 'item
                                            (lambda () (Text "SteadyItem")))))
                    (when (pair? nodes)
                      (measure-layout-node! (car nodes) (tight-constraints w 1))
                      (place-layout-node! (car nodes) 0 i))))
                (pack-size w h))))
           (sess
            (make-headless-session
             (lambda ()
               (Column
                #:modifier (fill-max-size)
                #:content
                (lambda ()
                  (Row #:modifier (modifier (fill-max-width) (height 1))
                       #:content
                       (lambda ()
                         (Text "Header" #:style 'keyword)
                         (Spacer #:modifier (weight 1.0))
                         (Text "OK")))
                  (Divider)
                  (SplitPane
                   (lambda () (Text "Nav" #:modifier (focus-target #:id 'nav)))
                   (lambda () (SubcomposeLayout sub-measure #:modifier (fill-max-size)))
                   #:modifier (modifier (fill-max-width) (weight 1.0))
                   #:ratio 0.3))))
             #:width 60
             #:height 16)))
      ;; Render initial frame so all 3 phases & front grid are completely clean.
      (headless-render-frame! sess)
      (test-equal "steady-state needs-frame? is #f" #f (headless-needs-frame? sess))
      (let* ((s-before (headless-stats sess))
             (bench-fn
              (compile
               '(lambda (s warmup n)
                  (define (run-loop count)
                    (let lp ((i 0))
                      (when (< i count)
                        (headless-render-frame! s)
                        (lp (+ i 1)))))
                  (when (> warmup 0) (run-loop warmup))
                  (define (ms count)
                    (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                           (_  (run-loop count))
                           (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                      (- x1 x0)))
                  (let* ((s1 (ms 1)) (l1 (ms n))
                         (s2 (ms 1)) (l2 (ms n))
                         (s3 (ms 1)) (l3 (ms n)))
                    (min (abs (- l1 s1)) (abs (- l2 s2)) (abs (- l3 s3)))))
               #:env (current-module)
               #:to 'value
               #:optimization-level 2))
             (delta (bench-fn sess 2000 10000))
             (s-after (headless-stats sess)))
        (format #t "  [M2D Step 1 0-alloc] 10k clean headless-render-frame! delta=~a B~%" delta)
        (test-equal "10k clean headless-render-frame! delta=0 B" 0 delta)
        (test-equal "recompose-frames unchanged during 10k clean frames"
                    (assq-ref s-before 'recompose-frames)
                    (assq-ref s-after 'recompose-frames))
        (test-equal "layout-frames unchanged during 10k clean frames"
                    (assq-ref s-before 'layout-frames)
                    (assq-ref s-after 'layout-frames))
        (test-equal "draw-frames unchanged during 10k clean frames"
                    (assq-ref s-before 'draw-frames)
                    (assq-ref s-after 'draw-frames))
        (test-equal "ansi-frames unchanged during 10k clean frames"
                    (assq-ref s-before 'ansi-frames)
                    (assq-ref s-after 'ansi-frames))
        (test-assert "session invariants hold after 10k clean frames"
                     (headless-session-check-invariants! sess)))
      (headless-dispose! sess))))

;;; ============================================================================
;;; Group 4: Seeded ddmin-Shrunk Headless Session Fuzzer
;;; ============================================================================

(define %fuzz-strings
  #("ASCII"
    "漢字テスト"
    "👨‍👩‍👧‍👦 family"
    "e\u0301 combining"
    "Line1\nLine2\nLine3"
    ""))

(define %fuzz-dims
  #((3 . 3) (5 . 4) (17 . 9) (32 . 10) (48 . 14) (80 . 24)))

(define %fuzz-inputs
  (vector (string->utf8 "\t")
          (string->utf8 "\x1b[Z")
          (string->utf8 "\x1b[106;1u")
          (string->utf8 "\x1b[A")
          #vu8(27)
          (string->utf8 "\x1b[?2026;4$y")
          (string->utf8 "\x1b[?2026;1$y")))

(define (generate-fuzz-ops seed count)
  (let ((rng (make-prng seed)))
    (let lp ((i 0) (acc '()))
      (if (>= i count)
          (reverse acc)
          (let ((k (rng 10)))
            (lp (+ i 1)
                (cons
                 (case k
                   ((0) (list 'set-text (rng (vector-length %fuzz-strings))))
                   ((1) (list 'set-offset (- (rng 7) 2)))
                   ((2) (list 'toggle-draw-hi))
                   ((3) (list 'toggle-modal))
                   ((4) (list 'set-scroll (rng 40)))
                   ((5) (list 'toggle-theme))
                   ((6) (list 'resize (rng (vector-length %fuzz-dims))))
                   ((7) (list 'feed-bytes (rng (vector-length %fuzz-inputs))))
                   ((8) (list 'flush-esc))
                   (else (list 'render)))
                 acc)))))))

(define (run-fuzz-op-sequence ops)
  (let* ((txt-st (make-state "init"))
         (dx-st (make-state 0))
         (hi-st (make-state #f))
         (modal-st (make-state #f))
         (scroll-st (make-state 0))
         (offset-fn (lambda () (pack-offset (state-ref dx-st) 0)))
         (style-fn (lambda ()
                     (theme-face %dark-theme (if (state-ref hi-st) 'error 'default))))
         (offset-mod (offset offset-fn))
         (side-mod (modifier (fill-max-size) (focus-target #:id 'side)))
         (body-mod (modifier (fill-max-size) (focus-target #:id 'body)))
         (sub-fn
          (lambda (_node c subcompose!)
            (let ((top (state-ref scroll-st))
                  (w (if (constraints-has-bounded-w? c) (constraints-max-w c) 10))
                  (h (if (constraints-has-bounded-h? c) (constraints-max-h c) 4)))
              (do ((i 0 (+ i 1))) ((>= i (min h 6)))
                (let* ((idx (+ top i))
                       (nodes
                        (subcompose! idx 'f-row
                                     (lambda ()
                                       (Text (format #f "R~a 漢字" idx)
                                             #:overflow 'ellipsis)))))
                  (when (pair? nodes)
                    (measure-layout-node! (car nodes) (tight-constraints w 1))
                    (place-layout-node! (car nodes) 0 i))))
              (pack-size w h))))
         (sess
          (make-headless-session
           (lambda ()
             (Column
              #:modifier (fill-max-size)
              #:content
              (lambda ()
                (Text (state-ref txt-st)
                      #:modifier offset-mod
                      #:style style-fn
                      #:overflow 'ellipsis
                      #:max-lines 2)
                (Divider)
                (SplitPane
                 (lambda () (Box #:modifier side-mod #:content (lambda () (Text "Nav"))))
                 (lambda () (SubcomposeLayout sub-fn #:modifier body-mod #:pool-capacity 6))
                 #:modifier (modifier (fill-max-width) (weight 1.0))
                 #:ratio 0.4)))
             (when (state-ref modal-st)
               (Overlay #:z-index 100
                        #:content
                        (lambda ()
                          (Box #:modifier (modifier (size 6 2) (focus-target #:id 'modal))
                               #:content (lambda () (Text "OK" #:overflow 'ellipsis)))))))
           #:width 32
           #:height 10)))
    (call-with-eval-cleanup
      (lambda () (headless-dispose! sess))
      (lambda ()
        (headless-render-frame! sess)
        (headless-session-check-invariants! sess)
        (for-each
         (lambda (op)
           (case (car op)
             ((set-text)
              (call-with-mutable-snapshot
               (lambda () (state-set! txt-st (vector-ref %fuzz-strings (cadr op))))))
             ((set-offset)
              (call-with-mutable-snapshot
               (lambda () (state-set! dx-st (cadr op)))))
             ((toggle-draw-hi)
              (call-with-mutable-snapshot
               (lambda () (state-set! hi-st (not (state-ref hi-st))))))
             ((toggle-modal)
              (call-with-mutable-snapshot
               (lambda () (state-set! modal-st (not (state-ref modal-st))))))
             ((set-scroll)
              (call-with-mutable-snapshot
               (lambda () (state-set! scroll-st (cadr op)))))
             ((toggle-theme)
              (headless-set-theme! sess
                                   (if (eq? (headless-theme sess) %dark-theme)
                                       %light-theme
                                       %dark-theme)))
             ((resize)
              (let ((d (vector-ref %fuzz-dims (cadr op))))
                (headless-resize! sess (car d) (cdr d))))
             ((feed-bytes)
              (headless-feed-bytes! sess (vector-ref %fuzz-inputs (cadr op))))
             ((flush-esc)
              (headless-flush-escape-timeout! sess))
             ((render)
              (headless-render-frame! sess)
              (headless-session-check-invariants! sess)
              ;; Clean second render MUST be idempotent (0 ANSI bytes, needs-frame? #f).
              (let ((bv2 (headless-render-frame! sess)))
                (unless (= (bytevector-length bv2) 0)
                  (raise-assertion-error 'fuzz-render
                                         (format #f "second clean frame emitted ~a bytes"
                                                 (bytevector-length bv2))))
                (when (headless-needs-frame? sess)
                  (raise-assertion-error 'fuzz-render
                                         "session still needs-frame? after clean render"))))))
         ops)
        (headless-render-frame! sess)
        (headless-session-check-invariants! sess)
        (let ((bv-final (headless-render-frame! sess)))
          (unless (= (bytevector-length bv-final) 0)
            (raise-assertion-error 'fuzz-final "final clean render was non-empty")))
        #t))))

(test-group "seeded-ddmin-headless-session-fuzzer"
  (let ((n-ops (test-operations 120)))
    (call-with-seed-iterations
     "headless-session-fuzzer"
     (lambda (seed _iter)
       (let* ((ops (generate-fuzz-ops seed n-ops))
              (ok?
               (with-exception-handler
                 (lambda (ex)
                   (let ((shrunk
                          (shrink-failing-ops
                           ops
                           (lambda (cand)
                             (with-exception-handler
                               (lambda (_e) #t)
                               (lambda () (run-fuzz-op-sequence cand) #f)
                               #:unwind? #t)))))
                     (report-shrunk-ops! "headless-session-fuzzer" seed (length ops) shrunk))
                   (raise-exception ex))
                 (lambda () (run-fuzz-op-sequence ops))
                 #:unwind? #t)))
         (test-assert "fuzz sequence invariants & idempotence hold" ok?)))
     #:min-iterations 3)))

(finish-test-suite! "guixmacs-layout-golden")
