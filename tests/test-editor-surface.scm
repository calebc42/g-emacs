;;; guixmacs --- EditorSurface 3-Phase Isolation, 5-Stage DisplayMap, T1 PTY Parity,
;;;              0-Alloc & Seeded ddmin Fuzzer Suite (M2D Step 4)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 format)
             (system base compile)
             (system vm program)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs env)
             (guixmacs util)
             (guixmacs sumtree)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs buffer)
             (guixmacs display-map)
             (guixmacs compose snapshot)
             (guixmacs compose runtime)
             (guixmacs ui design)
             (guixmacs tty surface)
             (guixmacs tty ansi)
             (guixmacs tty input)
             (guixmacs ui modifier)
             (guixmacs ui layout)
             (guixmacs ui foundation)
             (guixmacs ui editor-surface)
             (guixmacs applier headless)
             (guixmacs kernel pty)
             (guixmacs applier tty)
             ((fibers operations)
              #:select (choice-operation wrap-operation perform-operation))
             ((fibers timers)
              #:select ((sleep-operation . fibers-sleep-operation))))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-editor-surface.scm"))
                "/test-support.scm"))

;;; ============================================================================
;;; Helpers
;;; ============================================================================

(define (compiled-proc? proc suffix)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file)
                     (string-suffix? suffix file)))))))

(define %editor-compiled?
  (and (compiled-proc? headless-render-frame! "headless.scm")
       (compiled-proc? EditorSurface "editor-surface.scm")
       (compiled-proc? surface-draw-string! "surface.scm")
       (compiled-proc? ansi-present-surface! "ansi.scm")))

(define (stat-delta s0 s1)
  (list (- (assq-ref s1 'recompose-frames) (assq-ref s0 'recompose-frames))
        (- (assq-ref s1 'layout-frames)    (assq-ref s0 'layout-frames))
        (- (assq-ref s1 'draw-frames)      (assq-ref s0 'draw-frames))))

(define (measure-frame-delta! sess thunk)
  (let ((s0 (headless-stats sess)))
    (thunk)
    (let ((bv (headless-render-frame! sess)))
      (values (stat-delta s0 (headless-stats sess)) bv))))

(define (load-lang-or-false name)
  (let ((res (ts-load-language name)))
    (and (ok? res) (ok-value res))))

(define %scheme-lang (load-lang-or-false 'scheme))
(define %c-lang      (load-lang-or-false 'c))

(define (find-layout-nodes-by-tag root tag)
  (let lp ((node root) (acc '()))
    (let* ((acc1 (if (eq? (layout-node-tag node) tag) (cons node acc) acc)))
      (fold (lambda (ch a) (lp ch a)) acc1 (layout-node-children node)))))

(test-begin "guixmacs-editor-surface")

;;; ============================================================================
;;; Group 1: Strict 3-Phase Isolation Proofs (Single & Split-Pane EditorSurface)
;;; ============================================================================

(test-group "three-phase-isolation-proofs"
  (let* ((scm-src
          (string-append
           ";; Scheme pane header\n"
           "(define (fib n)\n"
           "  (if (< n 2)\n"
           "      n\n"
           "      (+ (fib (- n 1)) (fib (- n 2)))))\n"
           "(define greeting \"hello\")\n"
           "(fib 10)\n"))
         (c-src
          (string-append
           "/* C pane header */\n"
           "static int add(int a, int b) {\n"
           "  return a + b;\n"
           "}\n"
           "int main(void) { return add(1, 2); }\n"))
         (buf-scm (make-buffer scm-src #:name "fib.scm" #:language %scheme-lang))
         (buf-c   (make-buffer c-src   #:name "add.c"   #:language %c-lang))
         (_p1 (when %scheme-lang (buffer-reparse-now! buf-scm)))
         (_p2 (when %c-lang      (buffer-reparse-now! buf-c)))
         (evs-scm (make-editor-view-state buf-scm #:gutter-mode 'absolute))
         (evs-c   (make-editor-view-state buf-c   #:gutter-mode 'absolute))
         (sess (make-headless-session
                (lambda ()
                  (Row #:modifier (fill-max-size)
                       #:content
                       (lambda ()
                         (EditorSurface evs-scm
                                        #:modifier (modifier (weight 1) (fill-max-height))
                                        #:focus-id 'pane-scm)
                         (Divider #:orientation 'vertical)
                         (EditorSurface evs-c
                                        #:modifier (modifier (weight 1) (fill-max-height))
                                        #:focus-id 'pane-c))))
                #:width 80
                #:height 14
                #:theme %dark-theme)))
    (headless-render-frame! sess)
    (request-focus! (headless-focus-manager sess) 'pane-scm)
    (headless-render-frame! sess)

    ;; 1a. Clean idle frame -> (+0, +0, +0), 0 B ANSI
    (call-with-values
      (lambda () (measure-frame-delta! sess (lambda () #t)))
      (lambda (d bv)
        (test-equal "G1 clean idle frame delta (+0, +0, +0)" '(0 0 0) d)
        (test-equal "G1 clean idle frame emits 0 B" 0 (bytevector-length bv))))

    ;; 1b. Draw-only state mutations -> strictly (+0, +0, +1)
    (for-each
     (lambda (spec)
       (let ((label (car spec))
             (fn    (cdr spec)))
         (call-with-values
           (lambda () (measure-frame-delta! sess fn))
           (lambda (d _bv)
             (test-equal (format #f "G1 draw-only ~a -> (+0, +0, +1)" label)
                         '(0 0 1) d)))))
     (list
      (cons "in-viewport move-char +3"     (lambda () (editor-view-move-char! evs-scm 3)))
      (cons "in-viewport move-line +1"     (lambda () (editor-view-move-line! evs-scm 1)))
      (cons "set-mark + move-char"         (lambda ()
                                             (editor-view-set-mark! evs-scm)
                                             (editor-view-move-char! evs-scm 4)))
      (cons "clear-mark"                   (lambda () (editor-view-clear-mark! evs-scm)))
      (cons "cursor-shape -> bar"          (lambda () (editor-view-set-cursor-shape! evs-scm 'bar)))
      (cons "cursor-visible -> #f (blink)" (lambda () (editor-view-set-cursor-visible! evs-scm #f)))
      (cons "cursor-visible -> #t (blink)" (lambda () (editor-view-set-cursor-visible! evs-scm #t)))
      (cons "highlight-cursor-line -> #f"  (lambda () (editor-view-set-highlight-cursor-line?! evs-scm #f)))
      (cons "highlight-cursor-line -> #t"  (lambda () (editor-view-set-highlight-cursor-line?! evs-scm #t)))
      (cons "Tab focus switch -> pane-c"   (lambda () (headless-send-key! sess 'tab)))
      (cons "request-focus! -> pane-scm"   (lambda () (request-focus! (headless-focus-manager sess) 'pane-scm)))))

    ;; 1c. Layout-phase mutations -> strictly (+0, +1, +1) (zero parent recomposition!)
    ;; Also prove Measure Cache isolation: editing pane-scm marks ONLY pane-scm layout-dirty,
    ;; leaving sibling pane-c layout-clean!
    (let* ((ed-nodes (reverse (find-layout-nodes-by-tag (headless-root sess) 'editor-surface)))
           (node-scm (car ed-nodes))
           (node-c   (cadr ed-nodes))
           (dmap-scm (editor-view-display-map evs-scm))
           (inlay-id #f)
           (fold-id  #f)
           (block-id #f))
      (test-equal "G1 found 2 EditorSurface layout nodes" 2 (length ed-nodes))
      (let ((s0 (headless-stats sess)))
        (editor-view-insert! evs-scm "X")
        (layout-tree-drain-dirty! (headless-root sess))
        (test-equal "G1 edited pane-scm marked layout-dirty" #t (layout-node-layout-dirty? node-scm))
        (test-equal "G1 sibling pane-c stays layout-clean (Measure Cache isolation)"
                    #f (layout-node-layout-dirty? node-c))
        (headless-render-frame! sess)
        (test-equal "G1 insert -> (+0, +1, +1)" '(0 1 1) (stat-delta s0 (headless-stats sess))))

      (for-each
       (lambda (spec)
         (let ((label (car spec))
               (fn    (cdr spec)))
           (call-with-values
             (lambda () (measure-frame-delta! sess fn))
             (lambda (d _bv)
               (test-equal (format #f "G1 layout ~a -> (+0, +1, +1)" label)
                           '(0 1 1) d)))))
       (list
        (cons "newline"               (lambda () (editor-view-newline! evs-scm)))
        (cons "backspace"             (lambda () (editor-view-backspace! evs-scm)))
        (cons "delete-forward"        (lambda () (editor-view-delete-forward! evs-scm)))
        (cons "delete-selection"      (lambda ()
                                        (editor-view-set-mark! evs-scm)
                                        (editor-view-move-char! evs-scm 2)
                                        (editor-view-delete-selection! evs-scm)))
        (cons "undo"                  (lambda () (editor-view-undo! evs-scm)))
        (cons "redo"                  (lambda () (editor-view-redo! evs-scm)))
        (cons "set-scroll row=1"      (lambda () (editor-view-set-scroll! evs-scm 1)))
        (cons "scroll-by (-1, 0)"     (lambda () (editor-view-scroll-by! evs-scm -1 0)))
        (cons "gutter-mode 'none"     (lambda () (editor-view-set-gutter-mode! evs-scm 'none)))
        (cons "gutter-mode 'relative" (lambda () (editor-view-set-gutter-mode! evs-scm 'relative)))
        (cons "gutter-mode 'absolute" (lambda () (editor-view-set-gutter-mode! evs-scm 'absolute)))
        (cons "wrap-lines? #t"        (lambda () (editor-view-set-wrap-lines?! evs-scm #t)))
        (cons "wrap-lines? #f"        (lambda () (editor-view-set-wrap-lines?! evs-scm #f)))
        (cons "add-inlay + sync"      (lambda ()
                                        (set! inlay-id
                                              (display-map-add-inlay!
                                               dmap-scm (buffer-anchor-at buf-scm 0 'left)
                                               "/*in*/" #:side 'before #:kind 'hint))
                                        (editor-view-sync! evs-scm)))
        (cons "remove-inlay + sync"   (lambda ()
                                        (display-map-remove-inlay! dmap-scm inlay-id)
                                        (editor-view-sync! evs-scm)))
        (cons "fold + sync"           (lambda ()
                                        (let ((r (buffer-snapshot-rope (buffer-snapshot buf-scm))))
                                          (set! fold-id
                                                (display-map-fold!
                                                 dmap-scm
                                                 (buffer-anchor-at buf-scm (rope-point->byte r 2 0) 'left)
                                                 (buffer-anchor-at buf-scm (rope-point->byte r 4 0) 'right)
                                                 #:placeholder "[...]"))
                                          (editor-view-sync! evs-scm))))
        (cons "unfold + sync"         (lambda ()
                                        (display-map-unfold! dmap-scm fold-id)
                                        (editor-view-sync! evs-scm)))
        (cons "add-composable-block"  (lambda ()
                                        (set! block-id
                                              (editor-view-add-composable-block!
                                               evs-scm (buffer-anchor-at buf-scm 0 'left)
                                               (lambda (_b) (Text "[BLOCK]" #:style 'info))
                                               #:placement 'below #:height 1))))
        (cons "remove-composable-block" (lambda ()
                                          (editor-view-remove-composable-block! evs-scm block-id))))))

    ;; 1d. %local-theme switch with 0 active composable blocks -> (+1, +0, +1)
    ;;     and Tree-sitter highlight styles update for both Scheme & C panes!
    (when (and %scheme-lang %c-lang)
      (buffer-reparse-now! buf-scm)
      (buffer-reparse-now! buf-c)
      (editor-view-sync! evs-scm)
      (editor-view-sync! evs-c)
      (headless-render-frame! sess)
      (call-with-values
        (lambda () (measure-frame-delta! sess (lambda () (headless-set-theme! sess %light-theme))))
        (lambda (d _bv)
          (test-equal "G1 theme switch (0 active blocks) -> (+1, +0, +1)" '(1 0 1) d)
          (let* ((surf (headless-surface sess))
                 (eds (reverse (find-layout-nodes-by-tag (headless-root sess) 'editor-surface)))
                 (c-text-col (+ (layout-node-x (cadr eds)) 4)))
            (test-equal "G1 Scheme comment updated to %light-theme"
                        (style-fg (theme-capture-style %light-theme "comment"))
                        (style-fg (surface-cell-style surf 0 4)))
            (test-equal "G1 C comment updated to %light-theme"
                        (style-fg (theme-capture-style %light-theme "comment"))
                        (style-fg (surface-cell-style surf 0 c-text-col)))
            (test-equal "G1 C keyword 'static' highlighted in %light-theme"
                        (style-fg (theme-capture-style %light-theme "keyword"))
                        (style-fg (surface-cell-style surf 1 c-text-col)))))))

    ;; 1e. Async background syntax-maintainer Fiber -> Draw-only (+0, +0, +1) refresh
    (when %scheme-lang
      (run-deterministic-fibers
       (derive-seed (test-seed) 'g1-async-syntax-isolation)
       (lambda (progress!)
         (let* ((abuf (make-buffer "(define (ok x) (+ x 1))\n" #:name "async.scm" #:language %scheme-lang))
                (aevs (make-editor-view-state abuf #:gutter-mode 'absolute))
                (parsed-box (make-atomic-box #f))
                (asess (make-headless-session
                        (lambda () (EditorSurface aevs #:modifier (fill-max-size) #:focus-id 'async-ed))
                        #:width 40 #:height 6 #:theme %dark-theme)))
           (headless-render-frame! asess)
           (call-with-eval-cleanup
             (lambda ()
               (false-if-exception (stop-buffer-syntax-fiber! abuf))
               (false-if-exception (headless-dispose! asess)))
             (lambda ()
               (start-buffer-syntax-fiber!
                abuf
                #:slice-budget-us 500
                #:on-parse (lambda (ver _tree _changed)
                             (editor-view-notify-syntax! aevs)
                             (atomic-box-set! parsed-box ver)))
               ;; Wait for initial async syntax parse -> verify Draw-only (+0, +0, +1)
               (let wait-p ((tries 0))
                 (progress!)
                 (unless (or (atomic-box-ref parsed-box) (>= tries 100))
                   (perform-operation (fibers-sleep-operation 0.01))
                   (wait-p (+ tries 1))))
               (test-assert "G1 async syntax fiber published tree" (integer? (atomic-box-ref parsed-box)))
               (call-with-values
                 (lambda () (measure-frame-delta! asess (lambda () #t)))
                 (lambda (d _bv)
                   (test-equal "G1 async syntax completion triggers Draw-only (+0, +0, +1)"
                               '(0 0 1) d)))))))
       #:max-extra-yields 4
       #:watchdog-ms 5000))

    (headless-dispose! sess)))

;;; ============================================================================
;;; Group 2: 5-Stage DisplayMap, Tier-2 Subcompose Pooling (INV-LAY3),
;;;          Wide Unicode / Horizontal Scroll (INV-TTY2), Raw Bytes & Cursor
;;; ============================================================================

(test-group "five-stage-display-map-unicode-and-raw-bytes"
  ;; 2a. All 5 stages + Tier-2 SubcomposeLayout pooling & cursor skip over 'block-line
  (let* ((lines (map (lambda (i)
                       (cond
                        ((= i 0) "alpha\tbeta")
                        ((= i 1) "fold-line-one")
                        ((= i 2) "fold-line-two")
                        ((= i 3) "after-fold")
                        (else (format #f "row-~2,'0d: payload text for wrapping check" i))))
                     (iota 40)))
         (buf (make-buffer (string-join lines "\n") #:name "stages.txt"))
         (evs (make-editor-view-state buf #:gutter-mode 'absolute #:tab-width 4))
         (dmap (editor-view-display-map evs))
         (r0 (buffer-snapshot-rope (buffer-snapshot buf)))
         ;; Stage 1: before + after inlays with distinct kinds
         (_i1 (display-map-add-inlay! dmap (buffer-anchor-at buf 0 'left) ">>" #:side 'before #:kind 'error))
         (_i2 (display-map-add-inlay! dmap (buffer-anchor-at buf 5 'right) ":T" #:side 'after #:kind 'warning))
         ;; Stage 2: fold across lines 1..2
         (f-id (display-map-fold! dmap
                                  (buffer-anchor-at buf (rope-point->byte r0 1 0) 'left)
                                  (buffer-anchor-at buf (rope-point->byte r0 2 13) 'right)
                                  #:placeholder "[FOLD-2L]"))
         ;; Stage 5 static text block above line 3
         (_sb (display-map-add-block! dmap
                                      (buffer-anchor-at buf (rope-point->byte r0 3 0) 'left)
                                      'above '("== STATIC BLOCK ==")))
         ;; Stage 5 Tier-2 composable blocks: 1 below line 0 (height=2) + 20 further down
         (_cb0 (editor-view-add-composable-block!
                evs (buffer-anchor-at buf 0 'left)
                (lambda (_b)
                  (Column #:content
                          (lambda ()
                            (Text "[DIAG-L1]" #:style 'error)
                            (Text "[DIAG-L2]" #:style 'info))))
                #:placement 'below #:height 2))
         (_cb-many
          (do ((k 8 (+ k 1))) ((>= k 28))
            (editor-view-add-composable-block!
             evs (buffer-anchor-at buf (rope-point->byte r0 k 0) 'left)
             (lambda (_b) (Text (format #f "[CARD-~a]" k) #:style 'info))
             #:placement 'below #:height 1)))
         (sess (make-headless-session
                (lambda ()
                  (EditorSurface evs
                                 #:modifier (fill-max-size)
                                 #:focus-id 'st-ed
                                 #:pool-capacity 4))
                #:width 36
                #:height 10
                #:theme %dark-theme)))
    (editor-view-sync! evs)
    (headless-render-frame! sess)
    (request-focus! (headless-focus-manager sess) 'st-ed)
    (headless-render-frame! sess)

    (let* ((rendered (headless-lines sess #:trim-trailing? #t))
           (surf (headless-surface sess))
           (ed-node (car (layout-node-children (headless-root sess))))
           (sc (layout-node-subcompose-state ed-node)))
      (test-assert "G2 session invariants hold" (headless-session-check-invariants! sess))
      ;; Row 0: gutter "  1 " + ">>alpha:T   beta" (inlay before + tab-width 4 expansion!)
      (test-equal "G2 row 0 renders before/after inlays + tab expansion"
                  "  1 >>alpha:T   beta" (list-ref rendered 0))
      ;; Verify distinct inlay face colors
      (test-equal "G2 'error inlay fg"
                  (style-fg (theme-face %dark-theme 'error))
                  (style-fg (surface-cell-style surf 0 4)))
      (test-equal "G2 'warning inlay fg"
                  (style-fg (theme-face %dark-theme 'warning))
                  (style-fg (surface-cell-style surf 0 11)))
      ;; Rows 1-2: height=2 Tier-2 composable block
      (test-equal "G2 row 1 height=2 composable block line 1" "    [DIAG-L1]" (list-ref rendered 1))
      (test-equal "G2 row 2 height=2 composable block line 2" "    [DIAG-L2]" (list-ref rendered 2))
      ;; Row 3: Stage 2 fold placeholder
      (test-equal "G2 row 3 fold placeholder" "  2 [FOLD-2L]" (list-ref rendered 3))
      ;; Row 4: Stage 5 static text block above line 3
      (test-equal "G2 row 4 static text block" "    == STATIC BLOCK ==" (list-ref rendered 4))
      ;; Row 5: line 4 ("after-fold")
      (test-equal "G2 row 5 buffer line after static block" "  4 after-fold" (list-ref rendered 5))

      ;; Cursor move-line skips 'block-line rows cleanly (from row 0 -> row 3 fold row)
      (editor-view-set-point! evs 0)
      (editor-view-move-line! evs 1)
      (headless-render-frame! sess)
      (test-equal "G2 move-line skipped over 2-row composable block to row 3"
                  3 (display-point-row (editor-view-point-display-point evs)))

      ;; Unfold restores lines 1 & 2
      (display-map-unfold! dmap f-id)
      (editor-view-sync! evs)
      (headless-render-frame! sess)
      (test-equal "G2 unfold restored fold-line-one at row 3"
                  "  2 fold-line-one" (list-ref (headless-lines sess #:trim-trailing? #t) 3))

      ;; Region selection + cursor-line background overlays
      (editor-view-set-point! evs 0)
      (editor-view-set-mark! evs 0)
      (editor-view-move-char! evs 5)
      (headless-render-frame! sess)
      (test-equal "G2 selection bg applied on selected buffer text"
                  (style-bg (theme-face %dark-theme 'region))
                  (style-bg (surface-cell-style (headless-surface sess) 0 6)))
      (editor-view-clear-mark! evs)

      ;; Stage 4 soft-wrap reflow on viewport resize
      (editor-view-set-wrap-lines?! evs #t)
      (editor-view-set-scroll! evs 10)
      (headless-render-frame! sess)
      (let ((rows-wide (display-snapshot-row-count (display-map-snapshot dmap))))
        (headless-resize! sess 20 10)
        (headless-render-frame! sess)
        (let ((rows-narrow (display-snapshot-row-count (display-map-snapshot dmap))))
          (test-assert "G2 soft-wrap reflow increases row count when viewport narrows"
                       (> rows-narrow rows-wide))))
      (headless-resize! sess 36 10)
      (editor-view-set-wrap-lines?! evs #f)

      ;; INV-LAY3: scrolling across 20 composable blocks keeps active & pool strictly bounded
      ;; and scrolling past all blocks leaves 0 active SubcomposeLayout child nodes!
      (let ((max-active 0) (max-pool 0))
        (for-each
         (lambda (sr)
           (editor-view-set-scroll! evs sr)
           (headless-render-frame! sess)
           (set! max-active (max max-active (subcompose-active-count sc)))
           (set! max-pool   (max max-pool   (subcompose-pool-count sc))))
         '(0 12 20 30 42 54))
        (test-assert "G2 INV-LAY3 active subcompose nodes bounded to viewport (<= 10)"
                     (<= max-active 10))
        (test-assert "G2 INV-LAY3 reuse pool bounded to pool-capacity (<= 4)"
                     (<= max-pool 4))
        ;; Last scroll row (54) is strictly past block #27 -> 0 active nodes!
        (test-equal "G2 INV-LAY3 off-screen blocks leave 0 active child nodes"
                    0 (subcompose-active-count sc)))

      ;; Off-viewport cursor hides hardware cursor cleanly
      (editor-view-set-point! evs 0 #:ensure-visible? #f)
      (editor-view-set-scroll! evs 40)
      (headless-render-frame! sess)
      (test-equal "G2 off-viewport cursor hidden" #f (assq-ref (headless-cursor sess) 'visible?)))

    (editor-view-clear-composable-blocks! evs)
    (headless-dispose! sess))

  ;; 2b. Wide CJK, ZWJ emoji, combining marks, horizontal scroll clip healing (INV-TTY2),
  ;;     raw 0x80..0xFF byte badges & multi-pane hardware cursor ownership
  (let* ((raw-bv (u8-list->bytevector
                  (append
                   (bytevector->u8-list (string->utf8 "a漢字e\u0301👨\u200d👩\u200d👧z\n"))
                   (bytevector->u8-list (string->utf8 "bin:"))
                   '(#xFF #x80 #xC2)
                   (bytevector->u8-list (string->utf8 "ok\n")))))
         (buf1 (make-buffer raw-bv #:name "unicode-raw.bin"))
         (buf2 (make-buffer "pane-two\nsecond line\n" #:name "two.txt"))
         (evs1 (make-editor-view-state buf1 #:gutter-mode 'absolute))
         (evs2 (make-editor-view-state buf2 #:gutter-mode 'absolute))
         (sess (make-headless-session
                (lambda ()
                  (Row #:modifier (fill-max-size)
                       #:content
                       (lambda ()
                         (EditorSurface evs1
                                        #:modifier (modifier (weight 1) (fill-max-height))
                                        #:focus-id 'u-left)
                         (EditorSurface evs2
                                        #:modifier (modifier (weight 1) (fill-max-height))
                                        #:focus-id 'u-right))))
                #:width 36
                #:height 6
                #:theme %dark-theme)))
    (editor-view-set-cursor-shape! evs1 'underline)
    (editor-view-set-cursor-shape! evs2 'bar)
    (headless-render-frame! sess)
    (request-focus! (headless-focus-manager sess) 'u-left)
    (headless-render-frame! sess)

    (let ((surf (headless-surface sess))
          (cur (headless-cursor sess)))
      (test-assert "G2b text-surface invariants hold on CJK+ZWJ+combining+raw"
                   (text-surface-check-invariants! surf))
      ;; Row 1: gutter "  2 " (4 cols) + "bin:" (4 cols) -> col 8..10 are raw bytes #xFF #x80 #xC2!
      (test-equal "G2b raw byte #xFF rendered with raw-byte-badge fg"
                  (style-fg (theme-face %dark-theme 'raw-byte-badge))
                  (style-fg (surface-cell-style surf 1 8)))
      (test-equal "G2b raw byte #xFF rendered with raw-byte-badge bg"
                  (style-bg (theme-face %dark-theme 'raw-byte-badge))
                  (style-bg (surface-cell-style surf 1 8)))
      ;; Focused pane-1 owns hardware cursor with 'underline shape
      (test-equal "G2b focused pane-1 cursor visible + shape"
                  '(#t 0 4 underline)
                  (list (assq-ref cur 'visible?) (assq-ref cur 'row)
                        (assq-ref cur 'col) (assq-ref cur 'shape))))

    ;; Horizontal scroll right across wide CJK '漢' (col 1..2) must never tear cluster (INV-TTY2)
    (for-each
     (lambda (scol)
       (editor-view-set-scroll! evs1 0 scol)
       (headless-render-frame! sess)
       (test-assert (format #f "G2b INV-TTY2 invariants hold at scroll-col=~a" scol)
                    (text-surface-check-invariants! (headless-surface sess))))
     '(1 2 3 4 5))

    ;; Switching focus to pane-2 hands hardware cursor ownership to pane-2 with 'bar shape
    (request-focus! (headless-focus-manager sess) 'u-right)
    (headless-render-frame! sess)
    (let ((cur2 (headless-cursor sess)))
      (test-equal "G2b focused pane-2 owns cursor at col 18+4=22 with 'bar shape"
                  '(#t 0 22 bar)
                  (list (assq-ref cur2 'visible?) (assq-ref cur2 'row)
                        (assq-ref cur2 'col) (assq-ref cur2 'shape))))

    (headless-dispose! sess)))

;;; ============================================================================
;;; Group 3: T1 (B=2, 64B Chunks) Golden Parity — <headless-session> vs Real-PTY <tty-session>
;;; ============================================================================

(test-group "t1-parameterized-headless-vs-real-pty-golden-parity"
  (define (run-parity-scenario! tag)
    (run-deterministic-fibers
     (derive-seed (test-seed) (string->symbol (string-append "parity-" tag)))
     (lambda (progress!)
       (define (make-pair-workspace)
         ;; Multi-chunk Scheme & C sources (> 400 B each so 64B chunks create 7+ leaves & B=2 height >= 3)
         (let* ((scm-text
                 (string-append
                  ";; parity test module\n"
                  "(define (square x) (* x x))\n"
                  "(define (sum-squares a b)\n"
                  "  ;; compute a^2 + b^2\n"
                  "  (+ (square a) (square b)))\n"
                  "(define msg \"hello world 0123456789\")\n"
                  "(define (extra-1 n) (+ n 1))\n"
                  "(define (extra-2 n) (+ n 2))\n"
                  "(define (extra-3 n) (+ n 3))\n"
                  "(define (extra-4 n) (+ n 4))\n"))
                (c-bv
                 (u8-list->bytevector
                  (append
                   (bytevector->u8-list
                    (string->utf8
                     "/* parity C file */\nint calc(int x) {\n  /* 漢字 comment */\n  return x + 42;\n}\n"))
                   (bytevector->u8-list (string->utf8 "// raw:"))
                   '(#xFF #x80)
                   (bytevector->u8-list
                    (string->utf8 " tail\nint m1(void){return 1;}\nint m2(void){return 2;}\nint m3(void){return 3;}\n")))))
                (b-scm (make-buffer scm-text #:name "p.scm" #:language %scheme-lang))
                (b-c   (make-buffer c-bv     #:name "p.c"   #:language %c-lang))
                (_p1 (when %scheme-lang (buffer-reparse-now! b-scm)))
                (_p2 (when %c-lang      (buffer-reparse-now! b-c)))
                (e-scm (make-editor-view-state b-scm #:gutter-mode 'absolute))
                (e-c   (make-editor-view-state b-c   #:gutter-mode 'absolute))
                (dm-scm (editor-view-display-map e-scm))
                (r-scm (buffer-snapshot-rope (buffer-snapshot b-scm))))
           (display-map-add-inlay! dm-scm (buffer-anchor-at b-scm 22 'left) "/*fn*/" #:side 'before #:kind 'hint)
           (display-map-fold! dm-scm
                              (buffer-anchor-at b-scm (rope-point->byte r-scm 6 0) 'left)
                              (buffer-anchor-at b-scm (rope-point->byte r-scm 8 27) 'right)
                              #:placeholder "[3-lines]")
           (editor-view-add-composable-block!
            e-scm (buffer-anchor-at b-scm 0 'left)
            (lambda (_b) (Text "[TIP]" #:style 'info))
            #:placement 'below #:height 1)
           (editor-view-sync! e-scm)
           (editor-view-sync! e-c)
           (define (make-editor-key-handler evs)
             (lambda (ev)
               (let ((k (key-event-key ev)))
                 (cond
                  ((char? k)       (editor-view-insert! evs (string k)) #t)
                  ((eq? k 'backspace) (editor-view-backspace! evs) #t)
                  ((eq? k 'right)  (editor-view-move-char! evs 1) #t)
                  ((eq? k 'left)   (editor-view-move-char! evs -1) #t)
                  ((eq? k 'down)   (editor-view-move-line! evs 1) #t)
                  ((eq? k 'up)     (editor-view-move-line! evs -1) #t)
                  (else #f)))))
           (let ((thunk
                  (lambda ()
                    (Column
                     #:modifier (fill-max-size)
                     #:content
                     (lambda ()
                       (Text "HEADER: Parity Workspace"
                             #:modifier (modifier (fill-max-width) (height 1))
                             #:style 'status-bar-active)
                       (Row
                        #:modifier (modifier (weight 1) (fill-max-width))
                        #:content
                        (lambda ()
                          (EditorSurface e-scm
                                         #:modifier (modifier (weight 1) (fill-max-height))
                                         #:focus-id 'p-scm
                                         #:on-key-event (make-editor-key-handler e-scm))
                          (Divider #:orientation 'vertical)
                          (EditorSurface e-c
                                         #:modifier (modifier (weight 1) (fill-max-height))
                                         #:focus-id 'p-c
                                         #:on-key-event (make-editor-key-handler e-c))))
                       (Text "STATUS: OK"
                             #:modifier (modifier (fill-max-width) (height 1))
                             #:style 'status-bar-inactive))))))
             (vector b-scm b-c e-scm e-c thunk))))

       (let* ((w-head (make-pair-workspace))
              (w-tty  (make-pair-workspace))
              (hs-b-scm (vector-ref w-head 0)) (hs-b-c (vector-ref w-head 1))
              (hs-e-scm (vector-ref w-head 2)) (hs-e-c (vector-ref w-head 3))
              (hs-thunk (vector-ref w-head 4))
              (ts-b-scm (vector-ref w-tty  0)) (ts-b-c (vector-ref w-tty  1))
              (ts-e-scm (vector-ref w-tty  2)) (ts-e-c (vector-ref w-tty  3))
              (ts-thunk (vector-ref w-tty  4)))
         ;; Under T1 B=2 + 64B chunks, verify multi-level Rope SumTree actually built!
         (when (string=? tag "t1-b2-64b")
           (let ((rt (rope-sumtree (buffer-snapshot-rope (buffer-snapshot hs-b-scm)))))
             (test-assert "G3 T1 B=2+64B built multi-chunk Rope (chunks >= 4, height >= 2)"
                          (and (>= (sumtree-item-count rt) 4)
                               (>= (sumtree-height rt) 2)))))
         (let ((hs (make-headless-session hs-thunk
                                          #:width 64 #:height 16
                                          #:color-mode 'truecolor
                                          #:sync-output? #t
                                          #:theme %dark-theme)))
           (call-with-eval-cleanup
             (lambda ()
               (false-if-exception (editor-view-clear-composable-blocks! hs-e-scm))
               (false-if-exception (editor-view-clear-composable-blocks! ts-e-scm))
               (false-if-exception (headless-dispose! hs)))
             (lambda ()
               (let ((pty-res
                      (call-with-pty
                       (list "/bin/sh" "-c" "sleep 10")
                       (lambda (pty)
                         (let* ((sname (gm-tty-ptsname (pty-fd pty)))
                                (read-op (pty-read-chunk-operation pty #:max-bytes 16384))
                                (sres (start-tty-session ts-thunk
                                                         #:tty-target sname
                                                         #:color-mode 'truecolor
                                                         #:sync-output? #t
                                                         #:query-decrpm-2026? #f
                                                         #:theme %dark-theme)))
                           (test-assert (format #f "G3 [~a] start-tty-session ok" tag) (ok? sres))
                           (let ((ts (ok-value sres)))
                             (call-with-eval-cleanup
                               (lambda ()
                                 (false-if-exception (tty-session-stop! ts))
                                 (false-if-exception (pty-kill! pty GM_SIGTERM #:group? #t)))
                               (lambda ()
                                 (define (drain-pty-until pred timeout-ms)
                                   (let ((deadline (+ (monotonic-ns) (* timeout-ms 1000000))))
                                     (let lp ((acc ""))
                                       (progress!)
                                       (if (pred acc)
                                           acc
                                           (let ((rem (- deadline (monotonic-ns))))
                                             (if (<= rem 0)
                                                 acc
                                                 (let* ((ws (min 0.015 (/ rem 1000000000.0)))
                                                        (r (perform-operation
                                                            (choice-operation
                                                             read-op
                                                             (wrap-operation
                                                              (fibers-sleep-operation ws)
                                                              (lambda () 'tick))))))
                                                   (cond
                                                    ((eq? r 'tick) (lp acc))
                                                    ((and (ok? r) (bytevector? (ok-value r)))
                                                     (lp (string-append acc (gm-utf8-decode-lossy (ok-value r)))))
                                                    (else acc)))))))))

                                 (define (assert-parity! step-name ansi-str)
                                   (let* ((ths (tty-session-headless ts))
                                          (h-lines (headless-lines hs #:trim-trailing? #f))
                                          (t-lines (headless-lines ths #:trim-trailing? #f))
                                          (rows (headless-height hs))
                                          (spans-match?
                                           (every (lambda (r)
                                                    (equal? (headless-row-style-spans hs r)
                                                            (headless-row-style-spans ths r)))
                                                  (iota rows))))
                                     (test-assert (format #f "G3 [~a] ~a PTY emitted DEC 2026 sync frame" tag step-name)
                                                  (and (string-contains ansi-str "\x1b[?2026h")
                                                       (string-contains ansi-str "\x1b[?2026l")
                                                       #t))
                                     (test-equal (format #f "G3 [~a] ~a rendered lines identical" tag step-name)
                                                 h-lines t-lines)
                                     (test-assert (format #f "G3 [~a] ~a style spans identical across all rows" tag step-name)
                                                  spans-match?)
                                     (test-equal (format #f "G3 [~a] ~a hardware cursor identical" tag step-name)
                                                 (headless-cursor hs) (headless-cursor ths))
                                     (test-assert (format #f "G3 [~a] ~a invariants hold" tag step-name)
                                                  (and (headless-session-check-invariants! hs)
                                                       (headless-session-check-invariants! ths)
                                                       (text-surface-check-invariants! (headless-surface hs))
                                                       (text-surface-check-invariants! (headless-surface ths))
                                                       (rope-check-invariants! (buffer-snapshot-rope (buffer-snapshot hs-b-scm)))
                                                       (rope-check-invariants! (buffer-snapshot-rope (buffer-snapshot ts-b-scm)))
                                                       (rope-check-invariants! (buffer-snapshot-rope (buffer-snapshot hs-b-c)))
                                                       (rope-check-invariants! (buffer-snapshot-rope (buffer-snapshot ts-b-c)))))))

                                 ;; Step 1: Initial Frame 1 + focus 'p-scm
                                 (headless-render-frame! hs)
                                 (request-focus! (headless-focus-manager hs) 'p-scm)
                                 (headless-render-frame! hs)
                                 (let ((a1 (drain-pty-until
                                            (lambda (s)
                                              (and (>= (assq-ref (tty-session-stats ts) 'frames-written) 1)
                                                   (string-contains s "\x1b[?2026l")))
                                            2000)))
                                   (let ((f-pre (assq-ref (tty-session-stats ts) 'frames-written)))
                                     (request-focus! (tty-session-focus-manager ts) 'p-scm)
                                     (let ((a1b (drain-pty-until
                                                 (lambda (s)
                                                   (and (> (assq-ref (tty-session-stats ts) 'frames-written) f-pre)
                                                        (string-contains s "\x1b[?2026l")))
                                                 2000)))
                                       (assert-parity! "initial-focus" (string-append a1 a1b)))))

                                 ;; Step 2: Type UTF-8 + Backspace + Right arrow into Scheme pane
                                 (let* ((seq (string->utf8 "λx!\x7f\x1b[C"))
                                        (f0 (assq-ref (tty-session-stats ts) 'frames-written))
                                        (b0 (assq-ref (tty-session-stats ts) 'bytes-read)))
                                   (headless-feed-bytes! hs seq)
                                   (headless-render-frame! hs)
                                   (pty-write-all pty seq)
                                   (let ((a2 (drain-pty-until
                                              (lambda (s)
                                                (and (>= (assq-ref (tty-session-stats ts) 'bytes-read)
                                                         (+ b0 (bytevector-length seq)))
                                                     (> (assq-ref (tty-session-stats ts) 'frames-written) f0)
                                                     (not (headless-needs-frame? (tty-session-headless ts)))
                                                     (string-contains s "\x1b[?2026l")))
                                              2000)))
                                     (assert-parity! "scheme-edit-and-nav" a2)))

                                 ;; Step 3: Tab switch to C pane + type into C pane
                                 (let* ((seq (string->utf8 "\t/*ok*/"))
                                        (f0 (assq-ref (tty-session-stats ts) 'frames-written))
                                        (b0 (assq-ref (tty-session-stats ts) 'bytes-read)))
                                   (headless-feed-bytes! hs seq)
                                   (headless-render-frame! hs)
                                   (pty-write-all pty seq)
                                   (let ((a3 (drain-pty-until
                                              (lambda (s)
                                                (and (>= (assq-ref (tty-session-stats ts) 'bytes-read)
                                                         (+ b0 (bytevector-length seq)))
                                                     (> (assq-ref (tty-session-stats ts) 'frames-written) f0)
                                                     (not (headless-needs-frame? (tty-session-headless ts)))
                                                     (string-contains s "\x1b[?2026l")))
                                              2000)))
                                     (assert-parity! "tab-and-c-pane-edit" a3)))

                                 ;; Step 4: Scroll + Undo + Redo
                                 (let ((f0 (assq-ref (tty-session-stats ts) 'frames-written)))
                                   (editor-view-set-scroll! hs-e-scm 2)
                                   (editor-view-undo! hs-e-c)
                                   (editor-view-redo! hs-e-c)
                                   (headless-render-frame! hs)
                                   (editor-view-set-scroll! ts-e-scm 2)
                                   (editor-view-undo! ts-e-c)
                                   (editor-view-redo! ts-e-c)
                                   (let ((a4 (drain-pty-until
                                              (lambda (s)
                                                (and (> (assq-ref (tty-session-stats ts) 'frames-written) f0)
                                                     (not (headless-needs-frame? (tty-session-headless ts)))
                                                     (string-contains s "\x1b[?2026l")))
                                              2000)))
                                     (assert-parity! "scroll-undo-redo" a4)))

                                 ;; Step 5: Theme switch (%light-theme)
                                 (let ((f0 (assq-ref (tty-session-stats ts) 'frames-written)))
                                   (headless-set-theme! hs %light-theme)
                                   (headless-render-frame! hs)
                                   (tty-session-set-theme! ts %light-theme)
                                   (let ((a5 (drain-pty-until
                                              (lambda (s)
                                                (and (> (assq-ref (tty-session-stats ts) 'frames-written) f0)
                                                     (not (headless-needs-frame? (tty-session-headless ts)))
                                                     (string-contains s "\x1b[?2026l")))
                                              2000)))
                                     (assert-parity! "theme-light" a5)))

                                 ;; Step 6: Viewport resize 64x16 -> 72x18
                                 (let ((f0 (assq-ref (tty-session-stats ts) 'frames-written)))
                                   (headless-resize! hs 72 18)
                                   (headless-render-frame! hs)
                                   (pty-resize! pty 18 72)
                                   (tty-session-poll-winsize! ts)
                                   (let ((a6 (drain-pty-until
                                              (lambda (s)
                                                (and (> (assq-ref (tty-session-stats ts) 'frames-written) f0)
                                                     (not (headless-needs-frame? (tty-session-headless ts)))
                                                     (string-contains s "\x1b[?2026l")))
                                              2000)))
                                     (assert-parity! "resize-72x18" a6)))
                                 (ok #t))))))
                       #:rows 16 #:cols 64 #:reap-timeout-ms 50)))
                 (test-assert (format #f "G3 [~a] call-with-pty ok" tag) (ok? pty-res))))))))
     #:max-extra-yields 4
     #:watchdog-ms 8000))

  (for-each
   (lambda (cfg)
     (let ((tag   (car cfg))
           (base  (cadr cfg))
           (cmax  (caddr cfg)))
       ;; Wrap T1 parameters OUTSIDE run-deterministic-fibers so no dynamic barrier sits inside a Fiber!
       (if (and base cmax)
           (call-with-test-sumtree-base
            base
            (lambda ()
              (call-with-test-rope-chunk-max-bytes
               cmax
               (lambda () (run-parity-scenario! tag)))))
           (run-parity-scenario! tag))))
   '(("default"   #f #f)
     ("t1-b2-64b" 2  64))))

;;; ============================================================================
;;; Group 4: Compiled 0 B Steady-State Gate on Mounted 200x60 Split-Pane Workspace
;;; ============================================================================

(test-group "compiled-zero-allocation-steady-state-gate"
  (let* ((scm-src (string-join
                   (map (lambda (i)
                          (format #f "(define (f-~a x) ;; note ~a\n  (+ x ~a \"s\"))" i i i))
                        (iota 120))
                   "\n"))
         (c-src   (string-join
                   (map (lambda (i)
                          (format #f "static int g_~a(int v) { return v + ~a; }" i i))
                        (iota 120))
                   "\n"))
         (b-scm (make-buffer scm-src #:name "z.scm" #:language %scheme-lang))
         (b-c   (make-buffer c-src   #:name "z.c"   #:language %c-lang))
         (_p1 (when %scheme-lang (buffer-reparse-now! b-scm)))
         (_p2 (when %c-lang      (buffer-reparse-now! b-c)))
         (e-scm (make-editor-view-state b-scm #:gutter-mode 'absolute))
         (e-c   (make-editor-view-state b-c   #:gutter-mode 'absolute))
         (dm-scm (editor-view-display-map e-scm))
         (r-scm (buffer-snapshot-rope (buffer-snapshot b-scm))))
    (display-map-add-inlay! dm-scm (buffer-anchor-at b-scm 12 'right) " :int" #:side 'after #:kind 'hint)
    (display-map-fold! dm-scm
                       (buffer-anchor-at b-scm (rope-point->byte r-scm 4 0) 'left)
                       (buffer-anchor-at b-scm (rope-point->byte r-scm 6 10) 'right)
                       #:placeholder "[...]")
    (editor-view-add-composable-block!
     e-scm (buffer-anchor-at b-scm 0 'left)
     (lambda (_b) (Text "[ACTIVE-BLOCK]" #:style 'info))
     #:placement 'below #:height 1)
    (editor-view-set-mark! e-scm 0)
    (editor-view-move-char! e-scm 8)
    (editor-view-sync! e-scm)
    (editor-view-sync! e-c)
    (let ((sess (make-headless-session
                 (lambda ()
                   (Column
                    #:modifier (fill-max-size)
                    #:content
                    (lambda ()
                      (Text "HEADER 200x60" #:modifier (modifier (fill-max-width) (height 1)) #:style 'status-bar-active)
                      (Row
                       #:modifier (modifier (weight 1) (fill-max-width))
                       #:content
                       (lambda ()
                         (EditorSurface e-scm #:modifier (modifier (weight 1) (fill-max-height)) #:focus-id 'z-scm)
                         (Divider #:orientation 'vertical)
                         (EditorSurface e-c   #:modifier (modifier (weight 1) (fill-max-height)) #:focus-id 'z-c)))
                      (Text "STATUS 200x60" #:modifier (modifier (fill-max-width) (height 1)) #:style 'status-bar-inactive))))
                 #:width 200 #:height 60 #:theme %dark-theme)))
      (headless-render-frame! sess)
      (request-focus! (headless-focus-manager sess) 'z-scm)
      (headless-render-frame! sess)
      (test-assert "G4 200x60 workspace invariants hold" (headless-session-check-invariants! sess))
      (when %editor-compiled?
        (let* ((bench-fn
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
               (delta (bench-fn sess 2000 10000)))
          (format #t "  [M2D Step 4 0-alloc] 10k clean 200x60 split EditorSurface delta=~a B~%" delta)
          (test-equal "G4 10k clean 200x60 split EditorSurface delta=0 B" 0 delta)))
      (editor-view-clear-composable-blocks! e-scm)
      (headless-dispose! sess))))

;;; ============================================================================
;;; Group 5: Seeded T2/G9 ddmin EditorSurface Fuzzer (B=2, 64B Chunks)
;;; ============================================================================

(test-group "seeded-ddmin-editor-surface-fuzzer"
  (define %insert-payloads
    #("a" "xy" "\n" "\t" "漢字" "e\u0301" "😀" "(+ 1 2)"))

  (define (gen-fuzz-ops seed count)
    (let ((rng (make-prng seed)))
      (let lp ((i 0) (acc '()))
        (if (>= i count)
            (reverse acc)
            (let* ((k (rng 17))
                   (op (case k
                         ((0 1) (list 'insert (vector-ref %insert-payloads (rng (vector-length %insert-payloads)))))
                         ((2)   '(backspace))
                         ((3)   '(delete-forward))
                         ((4)   (list 'move-char (- (rng 9) 4)))
                         ((5)   (list 'move-line (- (rng 5) 2)))
                         ((6)   '(toggle-mark))
                         ((7)   '(delete-selection))
                         ((8)   '(undo))
                         ((9)   '(redo))
                         ((10)  (list 'scroll (rng 12) (rng 6)))
                         ((11)  '(toggle-wrap))
                         ((12)  (list 'gutter (list-ref '(none absolute relative) (rng 3))))
                         ((13)  (list 'toggle-inlay (rng 5)))
                         ((14)  '(toggle-fold))
                         ((15)  '(toggle-block))
                         ((16)  (list 'viewport (+ 24 (rng 36)) (+ 6 (rng 12)) (= (rng 2) 0) (= (rng 2) 0))))))
              (lp (+ i 1) (cons op acc)))))))

  (define (run-fuzz-ops-fails? ops)
    (with-exception-handler
      (lambda (_ex) #t)
      (lambda ()
        (call-with-test-sumtree-base
         2
         (lambda ()
           (call-with-test-rope-chunk-max-bytes
            64
            (lambda ()
              (let* ((init-text "line-0: (define x 1)\nline-1: 漢字\ttab\nline-2: abcdefghijklmnop\nline-3: tail\n")
                     (buf (make-buffer init-text #:name "fuzz.scm" #:language %scheme-lang))
                     (evs (make-editor-view-state buf #:gutter-mode 'absolute))
                     (dmap (editor-view-display-map evs))
                     (inlays '())
                     (folds  '())
                     (blocks '())
                     (dark?  #t)
                     (sess (make-headless-session
                            (lambda ()
                              (EditorSurface evs #:modifier (fill-max-size) #:focus-id 'fz))
                            #:width 40 #:height 10 #:theme %dark-theme)))
                (call-with-eval-cleanup
                  (lambda ()
                    (false-if-exception (editor-view-clear-composable-blocks! evs))
                    (false-if-exception (headless-dispose! sess)))
                  (lambda ()
                    (headless-render-frame! sess)
                    (request-focus! (headless-focus-manager sess) 'fz)
                    (headless-render-frame! sess)
                    (let lp ((rest ops))
                      (if (null? rest)
                          #f
                          (let ((op (car rest)))
                            (case (car op)
                              ((insert)
                               (editor-view-insert! evs (cadr op)))
                              ((backspace)
                               (editor-view-backspace! evs))
                              ((delete-forward)
                               (editor-view-delete-forward! evs))
                              ((move-char)
                               (editor-view-move-char! evs (cadr op)))
                              ((move-line)
                               (editor-view-move-line! evs (cadr op)))
                              ((toggle-mark)
                               (if (editor-view-mark-anchor evs)
                                   (editor-view-clear-mark! evs)
                                   (editor-view-set-mark! evs)))
                              ((delete-selection)
                               (editor-view-delete-selection! evs))
                              ((undo)
                               (editor-view-undo! evs))
                              ((redo)
                               (editor-view-redo! evs))
                              ((scroll)
                               (editor-view-set-scroll! evs (cadr op) (caddr op)))
                              ((toggle-wrap)
                               (editor-view-set-wrap-lines?! evs (not (editor-view-wrap-lines? evs))))
                              ((gutter)
                               (editor-view-set-gutter-mode! evs (cadr op)))
                              ((toggle-inlay)
                               (if (and (pair? inlays) (= (modulo (cadr op) 2) 0))
                                   (begin
                                     (display-map-remove-inlay! dmap (car inlays))
                                     (set! inlays (cdr inlays)))
                                   (let* ((len (buffer-byte-length buf))
                                          (off (buffer-clip-offset buf (min len (* (cadr op) 3))))
                                          (id (display-map-add-inlay!
                                               dmap (buffer-anchor-at buf off 'left) ":h" #:side 'after)))
                                     (set! inlays (cons id inlays))))
                               (editor-view-sync! evs))
                              ((toggle-fold)
                               (if (pair? folds)
                                   (begin
                                     (display-map-unfold! dmap (car folds))
                                     (set! folds (cdr folds)))
                                   (let ((len (buffer-byte-length buf)))
                                     (when (> len 8)
                                       (let* ((a (buffer-clip-offset buf 2))
                                              (b (buffer-clip-offset buf (min len (+ a 6)))))
                                         (when (< a b)
                                           (let ((fid (display-map-fold!
                                                       dmap
                                                       (buffer-anchor-at buf a 'left)
                                                       (buffer-anchor-at buf b 'right)
                                                       #:placeholder "[f]")))
                                             (set! folds (cons fid folds))))))))
                               (editor-view-sync! evs))
                              ((toggle-block)
                               (if (pair? blocks)
                                   (begin
                                     (editor-view-remove-composable-block! evs (car blocks))
                                     (set! blocks (cdr blocks)))
                                   (let* ((pt (editor-view-point-offset evs))
                                          (bid (editor-view-add-composable-block!
                                                evs (buffer-anchor-at buf pt 'left)
                                                (lambda (_b) (Text "[FZ]" #:style 'info))
                                                #:placement 'below #:height 1)))
                                     (set! blocks (cons bid blocks)))))
                              ((viewport)
                               (headless-resize! sess (cadr op) (caddr op))
                               (when (cadddr op)
                                 (set! dark? (not dark?))
                                 (headless-set-theme! sess (if dark? %dark-theme %light-theme)))
                               (when (list-ref op 4)
                                 (if (focus-current-id (headless-focus-manager sess))
                                     (clear-focus! (headless-focus-manager sess))
                                     (request-focus! (headless-focus-manager sess) 'fz)))))
                            (headless-render-frame! sess)
                            (let* ((ds (editor-view-display-snapshot evs))
                                   (rp (buffer-snapshot-rope (buffer-snapshot buf)))
                                   (ok? (and (rope-check-invariants! rp)
                                             (sumtree-check-invariants! (display-snapshot-rows-sumtree ds))
                                             (headless-session-check-invariants! sess)
                                             (text-surface-check-invariants! (headless-surface sess)))))
                              (if ok? (lp (cdr rest)) #t)))))))))))))
      #:unwind? #t))

  (call-with-seed-iterations
   "editor-surface-fuzzer"
   (lambda (seed _iter)
     (let* ((ops (gen-fuzz-ops (derive-seed seed 'g5-editor-fuzz) (test-operations 60)))
            (failed? (run-fuzz-ops-fails? ops)))
       (when failed?
         (let ((shrunk (shrink-failing-ops ops run-fuzz-ops-fails? #:max-probes 250)))
           (report-shrunk-ops! "editor-surface-fuzzer" seed (length ops) shrunk)))
       (test-equal "G5 seeded EditorSurface fuzzer (B=2, 64B) -> 0 invariant failures" #f failed?)))))

(finish-test-suite! "guixmacs-editor-surface")
