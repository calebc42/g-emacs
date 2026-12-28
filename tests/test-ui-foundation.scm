;;; guixmacs --- SRFI-64 unit, integration & zero-alloc suite for Foundation Widgets (M2C-2 Step 4)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-4)
             (srfi srfi-64)
             (ice-9 atomic)
             (system base compile)
             (system vm program)
             (guixmacs result)
             (guixmacs compose snapshot)
             (guixmacs compose runtime)
             (guixmacs compose macros)
             (guixmacs ui design)
             (guixmacs tty surface)
             (guixmacs ui modifier)
             (guixmacs ui layout)
             (guixmacs ui foundation))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-ui-foundation.scm"))
                "/test-support.scm"))

(define (compiled-foundation-proc? proc suffix)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file)
                     (string-suffix? suffix file)))))))

(define %foundation-compiled?
  (and (compiled-foundation-proc? measure-and-wrap-text "foundation.scm")
       (compiled-foundation-proc? layout-tree-measure! "layout.scm")))

(define (raises-assertion? thunk)
  (let ((caught #f))
    (with-exception-handler
      (lambda (ex) (set! caught (assertion-failure? ex)))
      thunk
      #:unwind? #t)
    caught))

(define (layout->strings text lay)
  (let* ((v (text-layout-lines lay))
         (n (vector-length v)))
    (let lp ((i 0) (acc '()))
      (if (>= i n)
          (reverse acc)
          (let* ((ln (vector-ref v i))
                 (s (substring text (text-line-start ln) (text-line-end ln))))
            (lp (+ i 1)
                (cons (if (text-line-ellipsis? ln) (string-append s "…") s) acc)))))))

(define (mount-ui! content-thunk)
  (let* ((root (make-layout-node #:tag 'root
                                 #:measure-policy (make-box-measure-policy)
                                 #:attached? #t))
         (app-state (make-layout-applier-state root))
         (comp (make-composition #:applier %layout-node-applier
                                 #:applier-state app-state))
         (fobs (composition-frame-observer comp)))
    (layout-node-attach-subtree! root fobs #f)
    (composition-set-content! comp content-thunk)
    (values fobs root comp)))

(define (unmount-ui! _fobs root comp)
  (composition-dispose! comp)
  (layout-node-dispose-subtree! root))

(define (render-frame! root surf w h)
  (let ((ps (layout-tree-measure! root (tight-constraints w h))))
    (layout-tree-draw! root surf #:clear? #t)
    (text-surface-check-invariants! surf)
    ps))

(define (row-str surf row)
  (list-ref (surface->lines surf #:trim-trailing? #t) row))

(test-begin "guixmacs-ui-foundation")

;;; ============================================================================
;;; Group 1: Text UAX #29 Layout, Wrapping, Ellipsis & Mounted Rendering (INV-TTY2)
;;; ============================================================================

(test-group "text-uax29-layout-and-rendering"
  ;; Pure string-display-width checks
  (test-equal "empty string width" 0 (string-display-width ""))
  (test-equal "ASCII width" 5 (string-display-width "hello"))
  (test-equal "ASCII slice width" 3 (string-display-width "hello" 1 4))
  (test-equal "CJK double-width" 8 (string-display-width "你好世界"))
  (test-equal "combining mark width 1" 1 (string-display-width "e\u0301"))
  (test-equal "ZWJ family emoji width 2" 2 (string-display-width "👨‍👩‍👧‍👦"))
  (test-equal "control chars sanitized to width 1"
              4 (string-display-width "a\x1b\tb"))

  ;; Empty & hard newline paragraphs
  (let ((l-empty (measure-and-wrap-text "" 20)))
    (test-equal "empty text measures 0x1" '(0 1 #f)
                (list (text-layout-width l-empty)
                      (text-layout-height l-empty)
                      (text-layout-did-overflow? l-empty)))
    (test-equal "empty text lines" '("") (layout->strings "" l-empty)))

  (let* ((t "hello\nworld")
         (l (measure-and-wrap-text t 20)))
    (test-equal "hard newline splits lines" '("hello" "world") (layout->strings t l))
    (test-equal "hard newline size" '(5 2 #f)
                (list (text-layout-width l) (text-layout-height l) (text-layout-did-overflow? l))))

  (let* ((t "crlf\r\ntest\r\n")
         (l (measure-and-wrap-text t 20)))
    (test-equal "CRLF strips CR and preserves trailing empty paragraph"
                '("crlf" "test" "") (layout->strings t l)))

  ;; Word wrap & cluster-boundary fallback
  (let* ((t "alpha beta gamma")
         (l (measure-and-wrap-text t 10 #:soft-wrap? #t)))
    (test-equal "greedy word wrap" '("alpha beta" "gamma") (layout->strings t l))
    (test-equal "word wrap dimensions" '(10 2 #f)
                (list (text-layout-width l) (text-layout-height l) (text-layout-did-overflow? l))))

  (let* ((t "abcdefghij")
         (l (measure-and-wrap-text t 4 #:soft-wrap? #t)))
    (test-equal "long unspaced word breaks at column boundary"
                '("abcd" "efgh" "ij") (layout->strings t l)))

  (let* ((t "   abcdefghij")
         (l (measure-and-wrap-text t 4 #:soft-wrap? #t)))
    (test-equal "leading spaces before overlong token skipped cleanly"
                '("abcd" "efgh" "ij") (layout->strings t l)))

  (let* ((t "你好世界")
         (l (measure-and-wrap-text t 5 #:soft-wrap? #t)))
    (test-equal "unspaced CJK wraps without tearing wide glyphs"
                '("你好" "世界") (layout->strings t l))
    (test-equal "CJK wrap width" 4 (text-layout-width l)))

  ;; Narrow widths (max-w = 0, 1) on double-width glyphs — no infinite loop, no tearing
  (let* ((t "你好")
         (lc1 (measure-and-wrap-text t 1 #:soft-wrap? #t #:overflow 'clip))
         (le1 (measure-and-wrap-text t 1 #:soft-wrap? #t #:overflow 'ellipsis))
         (lc0 (measure-and-wrap-text t 0 #:soft-wrap? #t #:overflow 'clip))
         (le0 (measure-and-wrap-text t 0 #:soft-wrap? #t #:overflow 'ellipsis)))
    (test-equal "CJK wrap max-w=1 clip yields empty non-torn lines"
                '("" "") (layout->strings t lc1))
    (test-assert "CJK wrap max-w=1 clip sets overflow" (text-layout-did-overflow? lc1))
    (test-equal "CJK wrap max-w=1 ellipsis yields ellipsis glyphs"
                '("…" "…") (layout->strings t le1))
    (test-equal "CJK wrap max-w=0 clip yields empty" '("") (layout->strings t lc0))
    (test-equal "CJK wrap max-w=0 ellipsis yields empty" '("") (layout->strings t le0)))

  ;; max-lines & ellipsis (nowrap unbounded/bounded + soft-wrap + CJK)
  (let* ((t "one\ntwo\nthree")
         (lu (measure-and-wrap-text t %constraint-infinity #:max-lines 2 #:overflow 'ellipsis))
         (lb (measure-and-wrap-text t 4 #:max-lines 2 #:overflow 'ellipsis)))
    (test-equal "nowrap unbounded max-lines ellipsis"
                '("one" "two…") (layout->strings t lu))
    (test-assert "nowrap unbounded overflow?" (text-layout-did-overflow? lu))
    (test-equal "nowrap bounded max-lines ellipsis"
                '("one" "two…") (layout->strings t lb)))

  (let* ((t "alpha beta gamma delta")
         (lw (measure-and-wrap-text t 10 #:soft-wrap? #t #:max-lines 2 #:overflow 'ellipsis)))
    (test-equal "soft-wrap max-lines=2 ellipsis"
                '("alpha beta" "gamma…") (layout->strings t lw))
    (test-assert "soft-wrap max-lines overflow?" (text-layout-did-overflow? lw)))

  (let* ((t "你好世界")
         (lcjk (measure-and-wrap-text t 4 #:soft-wrap? #t #:max-lines 1 #:overflow 'ellipsis)))
    (test-equal "CJK max-lines=1 max-w=4 ellipsis never tears 好"
                '("你…") (layout->strings t lcjk))
    (test-equal "CJK ellipsis line width is 3" 3 (text-layout-width lcjk)))

  ;; Input validation checks
  (test-assert "Text rejects non-string" (raises-assertion? (lambda () (Text 123))))
  (test-assert "Text rejects max-lines=0" (raises-assertion? (lambda () (Text "a" #:max-lines 0))))
  (test-assert "Text rejects unknown overflow" (raises-assertion? (lambda () (Text "a" #:overflow 'fade))))

  ;; Mounted Text rendering with alignment & wide-char invariants
  (let ((surf (make-text-surface 5 12)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Column #:modifier (fill-max-size)
                   #:content
                   (lambda ()
                     (Text "left" #:modifier (fill-max-width) #:align 'left)
                     (Text "mid"  #:modifier (fill-max-width) #:align 'center)
                     (Text "end"  #:modifier (fill-max-width) #:align 'right)
                     (Text "你好世界" #:modifier (width 4) #:overflow 'ellipsis #:max-lines 1)
                     (Text "a\x1b\tb" #:modifier (fill-max-width)))))))
      (lambda (fobs root comp)
        (render-frame! root surf 12 5)
        (test-equal "left align" "left" (row-str surf 0))
        (test-equal "center align" "    mid" (row-str surf 1))
        (test-equal "right align" "         end" (row-str surf 2))
        (test-equal "mounted CJK ellipsis" "你…" (row-str surf 3))
        (test-equal "mounted CJK width cell 0" 2 (surface-cell-width surf 3 0))
        (test-equal "mounted CJK cont cell 1" 0 (surface-cell-width surf 3 1))
        (test-equal "mounted ellipsis cell 2" "…" (surface-cell-string surf 3 2))
        (test-equal "mounted control sanitization" "a  b" (row-str surf 4))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp)))))

;;; ============================================================================
;;; Group 2: Containers, Divider, SplitPane & Overlay
;;; ============================================================================

(test-group "containers-divider-splitpane-overlay"
  ;; Layout custom policy/draw-fn & #f <-> procedure content preserves <layout-node> eq?
  (let* ((show-child? (make-state #f))
         (custom-node #f)
         (draw-hits 0)
         (custom-policy (lambda (n c)
                          (for-each (lambda (ch)
                                      (measure-layout-node! ch c)
                                      (place-layout-node! ch 0 0))
                                    (layout-node-children n))
                          (pack-size (constrain-width c 10)
                                     (constrain-height c 3))))
         (custom-draw (lambda (n surf cx cy w h)
                        (set! custom-node n)
                        (set! draw-hits (+ draw-hits 1))
                        (surface-draw-string! surf cx cy "CUSTOM" %default-style #:max-cols w)))
         (surf (make-text-surface 4 12)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Layout #:tag 'custom-box
                   #:measure-policy custom-policy
                   #:draw-fn custom-draw
                   #:content (and (state-ref show-child?)
                                  (lambda () (Text "kid")))))))
      (lambda (fobs root comp)
        (render-frame! root surf 12 4)
        (let ((n0 custom-node))
          (test-assert "Layout rendered custom node" (layout-node? n0))
          (test-equal "Layout custom tag" 'custom-box (layout-node-tag n0))
          (test-equal "Layout custom draw" "CUSTOM" (row-str surf 0))
          (test-equal "Layout has 0 children initially" 0 (length (layout-node-children n0)))
          (state-set! show-child? #t)
          (composition-recompose! comp)
          (render-frame! root surf 12 4)
          (test-assert "Layout preserved eq? node across #f -> content" (eq? n0 custom-node))
          (test-equal "Layout mounted 1 child" 1 (length (layout-node-children n0)))
          (test-equal "Layout child rendered" "kidTOM" (row-str surf 0))
          (state-set! show-child? #f)
          (composition-recompose! comp)
          (render-frame! root surf 12 4)
          (test-assert "Layout preserved eq? node across content -> #f" (eq? n0 custom-node))
          (test-equal "Layout unmounted child" 0 (length (layout-node-children n0))))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  ;; Row + Spacer (fixed & weighted) + vertical Divider + Column + horizontal Divider
  (let ((surf (make-text-surface 4 20)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Column #:modifier (fill-max-size)
                   #:content
                   (lambda ()
                     (Row #:modifier (modifier (fill-max-width) (height 1))
                          #:content
                          (lambda ()
                            (Text "L")
                            (Spacer #:width 2)
                            (Divider #:orientation 'vertical #:thickness 1)
                            (Text "M")
                            (Spacer #:modifier (weight 1.0))
                            (Text "R")))
                     (Divider #:orientation 'horizontal)
                     (Text "Bottom"))))))
      (lambda (fobs root comp)
        (render-frame! root surf 20 4)
        (test-equal "Row fixed+weighted spacer & vdivider"
                    "L  │M              R" (row-str surf 0))
        (test-equal "Column full-width horizontal divider"
                    "────────────────────" (row-str surf 1))
        (test-equal "Column row below divider" "Bottom" (row-str surf 2))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  ;; SplitPane horizontal + vertical + conditional 0-node & multi-node first pane
  (let ((mode (make-state 'two))
        (surf-h (make-text-surface 3 11))
        (surf-v (make-text-surface 5 10)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (SplitPane
            (lambda ()
              (let ((m (state-ref mode)))
                (cond
                 ((eq? m 'empty) #f)
                 ((eq? m 'multi) (Column #:content (lambda () (Text "A1") (Text "A2"))))
                 (else (Text "LEFT")))))
            (lambda () (Text "RIGHT"))
            #:modifier (fill-max-size)
            #:orientation 'horizontal
            #:fixed-first 5
            #:divider? #t))))
      (lambda (fobs root comp)
        (render-frame! root surf-h 11 3)
        (test-equal "SplitPane H divider & panes" "LEFT │RIGHT" (row-str surf-h 0))
        ;; Empty first pane must keep RIGHT in slot 2 at col 6!
        (state-set! mode 'empty)
        (composition-recompose! comp)
        (render-frame! root surf-h 11 3)
        (test-equal "SplitPane H empty first pane keeps second in slot 2"
                    "     │RIGHT" (row-str surf-h 0))
        ;; Multi-node first pane
        (state-set! mode 'multi)
        (composition-recompose! comp)
        (render-frame! root surf-h 11 3)
        (test-equal "SplitPane H multi-node row 0" "A1   │RIGHT" (row-str surf-h 0))
        (test-equal "SplitPane H multi-node row 1" "A2   │" (row-str surf-h 1))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp)))

    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (SplitPane
            (lambda () (Text "TOP"))
            (lambda () (Text "BOT"))
            #:modifier (fill-max-size)
            #:orientation 'vertical
            #:fixed-first 2
            #:divider? #t))))
      (lambda (fobs root comp)
        (render-frame! root surf-v 10 5)
        (test-equal "SplitPane V top" "TOP" (row-str surf-v 0))
        (test-equal "SplitPane V divider" "──────────" (row-str surf-v 2))
        (test-equal "SplitPane V bottom" "BOT" (row-str surf-v 3))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  ;; Overlay: floating non-scrim popup & full-parent scrim modal
  (let ((scrim-st (make-style #:fg (color-ansi16 7) #:bg (color-ansi16 0)))
        (surf-f (make-text-surface 5 14))
        (surf-m (make-text-surface 5 14)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Box #:modifier (fill-max-size)
                #:content
                (lambda ()
                  (Text "BACKGROUND\nLINE-TWO\nLINE-THREE")
                  (Overlay #:z-index 50
                           #:content-alignment 'top-start
                           #:modifier (offset 4 1)
                           #:content (lambda () (Text "POP"))))))))
      (lambda (fobs root comp)
        (render-frame! root surf-f 14 5)
        (test-equal "floating overlay leaves row 0 intact" "BACKGROUND" (row-str surf-f 0))
        (test-equal "floating overlay draws at offset (4,1)" "LINEPOPO" (row-str surf-f 1))
        (test-equal "floating overlay leaves row 2 intact" "LINE-THREE" (row-str surf-f 2))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp)))

    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Box #:modifier (fill-max-size)
                #:content
                (lambda ()
                  (Text "HIDDEN")
                  (Overlay #:z-index 100
                           #:content-alignment 'center
                           #:scrim-style scrim-st
                           #:scrim-glyph #\·
                           #:content (lambda () (Text "OK"))))))))
      (lambda (fobs root comp)
        (render-frame! root surf-m 14 5)
        (test-equal "modal overlay scrim row 0" "··············" (row-str surf-m 0))
        (test-equal "modal overlay centered content row 2" "······OK······" (row-str surf-m 2))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp)))))

;;; ============================================================================
;;; Group 3: 3-Phase Isolation (Theme & Draw Thunks) & 0 B Allocation Gates
;;; ============================================================================

(test-group "three-phase-isolation-and-zero-alloc-gates"
  ;; 3-phase theme switch: Text(symbol) + Divider(#f) + SplitPane(#t) re-draw ONLY (0 re-layout!)
  (let ((theme-st (make-state %dark-theme))
        (surf (make-text-surface 4 12)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (with-composition-locals ((%local-theme (state-ref theme-st)))
             (Column #:modifier (fill-max-size)
                     #:content
                     (lambda ()
                       (Text "Err" #:style 'error)
                       (Divider)
                       (SplitPane
                        (lambda () (Text "A"))
                        (lambda () (Text "B"))
                        #:fixed-first 4
                        #:divider? #t)))))))
      (lambda (fobs root comp)
        (render-frame! root surf 12 4)
        (test-equal "dark theme error face on Text"
                    (theme-face %dark-theme 'error) (surface-cell-style surf 0 0))
        (test-equal "dark theme border face on Divider"
                    (theme-face %dark-theme 'border) (surface-cell-style surf 1 0))
        (test-equal "dark theme border face on SplitPane divider"
                    (theme-face %dark-theme 'border) (surface-cell-style surf 2 4))
        (state-set! theme-st %light-theme)
        (composition-recompose! comp)
        (layout-tree-drain-dirty! root)
        (test-assert "theme switch leaves layout clean (0 re-measure)"
                     (not (layout-tree-needs-layout? root)))
        (test-assert "theme switch marks draw dirty"
                     (layout-tree-needs-draw? root))
        (layout-tree-draw! root surf #:clear? #t)
        (test-equal "light theme error face on Text"
                    (theme-face %light-theme 'error) (surface-cell-style surf 0 0))
        (test-equal "light theme border face on Divider"
                    (theme-face %light-theme 'border) (surface-cell-style surf 1 0))
        (test-equal "light theme border face on SplitPane divider"
                    (theme-face %light-theme 'border) (surface-cell-style surf 2 4))
        (unmount-ui! fobs root comp))))

  ;; Draw-phase 0-arg style thunk: 0 recompositions, 0 re-layouts, draw-only update
  (let* ((st-a (make-style #:fg (color-ansi16 1)))
         (st-b (make-style #:fg (color-ansi16 2)))
         (color-st (make-state st-a))
         (surf (make-text-surface 2 10)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Column #:modifier (fill-max-size)
                   #:content
                   (lambda ()
                     (Text "Live" #:style (lambda () (state-ref color-st)))
                     (Divider #:style (lambda () (state-ref color-st))))))))
      (lambda (fobs root comp)
        (render-frame! root surf 10 2)
        (test-equal "initial thunk style on Text" st-a (surface-cell-style surf 0 0))
        (test-equal "initial thunk style on Divider" st-a (surface-cell-style surf 1 0))
        (state-set! color-st st-b)
        (test-assert "draw-phase state change triggers 0 recompositions"
                     (not (composition-has-pending-work? comp)))
        (layout-tree-drain-dirty! root)
        (test-assert "draw-phase state change leaves layout clean"
                     (not (layout-tree-needs-layout? root)))
        (test-assert "draw-phase state change marks draw dirty"
                     (layout-tree-needs-draw? root))
        (layout-tree-draw! root surf #:clear? #t)
        (test-equal "updated thunk style on Text" st-b (surface-cell-style surf 0 0))
        (test-equal "updated thunk style on Divider" st-b (surface-cell-style surf 1 0))
        (unmount-ui! fobs root comp))))

  ;; Compiled 0 B steady-state gates (Cell 1 BDW-GC & Cell 2 Whippet)
  (when %foundation-compiled?
    ;; Gate A: 10k clean layout-tree-measure! over mounted foundation tree
    (let ((cs (tight-constraints 80 24)))
      (call-with-values
        (lambda ()
          (mount-ui!
           (lambda ()
             (Box #:modifier (fill-max-size)
                  #:content
                  (lambda ()
                    (Column #:modifier (fill-max-size)
                            #:content
                            (lambda ()
                              (Row #:modifier (modifier (fill-max-width) (height 1))
                                   #:content
                                   (lambda ()
                                     (Text "Title")
                                     (Spacer #:modifier (weight 1.0))
                                     (Text "Status")))
                              (Divider)
                              (SplitPane
                               (lambda () (Text "Editor"))
                               (lambda () (Text "Tree"))
                               #:modifier (weight 1.0)
                               #:ratio 0.7)))
                    (Overlay #:z-index 100
                             #:content (lambda () (Text "Float"))))))))
        (lambda (fobs root comp)
          (layout-tree-measure! root cs)
          (let* ((measure-clean
                  (compile
                   '(lambda (r c warmup n)
                      (define (run-loop count)
                        (let lp ((i 0))
                          (when (< i count)
                            (layout-tree-measure! r c)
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
                 (delta (measure-clean root cs 5000 10000)))
            (format #t "  [M2C-2 Step 4 0-alloc] 10k clean foundation layout-tree-measure! delta=~a B~%" delta)
            (test-equal "10k clean foundation layout-tree-measure! delta=0 B" 0 delta))
          (unmount-ui! fobs root comp))))

    ;; Gate B: 10k compiled static Text/Spacer/Divider skips via call-with-composer-skip-benchmark
    (let ((static-label "Static"))
      (call-with-values
        (lambda ()
          (mount-ui!
           (lambda ()
             (Text static-label)
             (Spacer #:width 2)
             (Divider))))
        (lambda (fobs root comp)
          (let* ((measure-skips
                  (compile
                   '(lambda (cp lbl warmup n)
                      (call-with-composer-skip-benchmark
                       cp 1
                       (lambda (composer reset-fn)
                         (define (run-loop count)
                           (let lp ((i 0))
                             (when (< i count)
                               (reset-fn)
                               (Text lbl)
                               (Spacer #:width 2)
                               (Divider)
                               (lp (+ i 1)))))
                         (when (> warmup 0) (run-loop warmup))
                         (define (ms count)
                           (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                                  (_  (run-loop count))
                                  (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                             (- x1 x0)))
                         (let* ((sk0 (composer-skip-count composer))
                                (s1 (ms 1)) (l1 (ms n))
                                (s2 (ms 1)) (l2 (ms n))
                                (s3 (ms 1)) (l3 (ms n))
                                (sk1 (composer-skip-count composer)))
                           (list (- sk1 sk0)
                                 (min (abs (- l1 s1)) (abs (- l2 s2)) (abs (- l3 s3))))))))
                   #:env (current-module)
                   #:to 'value
                   #:optimization-level 2))
                 (res-eq   (measure-skips comp static-label 2000 10000))
                 (res-copy (measure-skips comp (string-copy static-label) 2000 10000))
                 (skips-eq   (car res-eq))
                 (delta-eq   (cadr res-eq))
                 (delta-copy (cadr res-copy)))
            (format #t "  [M2C-2 Step 4 0-alloc] 3x10k static leaf skips=~a eq-delta=~a B copy-delta=~a B~%"
                    skips-eq delta-eq delta-copy)
            (test-assert "static Text/Spacer/Divider skipped >= 90000 times" (>= skips-eq 90000))
            (test-equal "10k static Text/Spacer/Divider eq? skips delta=0 B" 0 delta-eq)
            (test-equal "10k static Text/Spacer/Divider equal? string-copy skips delta=0 B" 0 delta-copy))
          (unmount-ui! fobs root comp))))))

;;; ============================================================================
;;; Group 4: SubcomposeLayout Composable Virtualization (INV-LAY3)
;;; ============================================================================

(test-group "subcompose-layout-composable-virtualization"
  (let* ((scroll-top (make-state 0))
         (visible-rows (make-state 4))
         (pool-cap (make-state 4))
         (theme-st (make-state %dark-theme))
         (sub-host #f)
         (slot-nodes (make-hash-table 16))
         (surf (make-text-surface 4 16))
         (measure-fn
          (lambda (node constraints subcompose!)
            (set! sub-host node)
            (let* ((top (state-ref scroll-top))
                   (vis (state-ref visible-rows))
                   (w (if (constraints-has-bounded-w? constraints)
                          (constraints-max-w constraints)
                          16))
                   (h (if (constraints-has-bounded-h? constraints)
                          (constraints-max-h constraints)
                          4))
                   (rows (min h vis)))
              (do ((i 0 (+ i 1))) ((>= i rows))
                (let* ((idx (+ top i))
                       (nodes (subcompose! idx 'row-item
                                           (lambda ()
                                             (Row #:modifier (modifier (fill-max-width) (height 1))
                                                  #:content
                                                  (lambda ()
                                                    (Text (format #f "R~a" idx) #:style 'error)
                                                    (Spacer #:width 1)
                                                    (Divider #:orientation 'vertical #:thickness 1)))))))
                  (when (pair? nodes)
                    (let ((n (car nodes)))
                      (hashv-set! slot-nodes idx n)
                      (measure-layout-node! n (tight-constraints w 1))
                      (place-layout-node! n 0 i)))))
              (pack-size w h)))))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (with-composition-locals ((%local-theme (state-ref theme-st)))
             (SubcomposeLayout measure-fn
                               #:modifier (fill-max-size)
                               #:pool-capacity (state-ref pool-cap))))))
      (lambda (fobs root comp)
        (render-frame! root surf 16 4)
        (let ((sc (layout-node-subcompose-state sub-host))
              (n0 (hashv-ref slot-nodes 0)))
          (test-assert "SubcomposeLayout created subcompose-state" (subcompose-state? sc))
          (test-equal "initial active=4 pool=0" '(4 0)
                      (list (subcompose-active-count sc) (subcompose-pool-count sc)))
          (test-equal "initial row 0 text" "R0 │" (row-str surf 0))
          (test-equal "initial row 3 text" "R3 │" (row-str surf 3))
          (test-equal "parent dark theme flowed into subcomposed Text"
                      (theme-face %dark-theme 'error) (surface-cell-style surf 0 0))
          (test-equal "parent dark theme flowed into subcomposed Divider"
                      (theme-face %dark-theme 'border) (surface-cell-style surf 0 3))

          ;; Scroll 0..3 -> 1..3 pools slot 0, then 1..3 -> 1..4 reuses exact eq? <layout-node>!
          (state-set! scroll-top 1)
          (state-set! visible-rows 3)
          (render-frame! root surf 16 4)
          (test-equal "after dropping slot 0: active=3 pool=1" '(3 1)
                      (list (subcompose-active-count sc) (subcompose-pool-count sc)))
          (state-set! visible-rows 4)
          (render-frame! root surf 16 4)
          (test-equal "after scroll active=4 pool=0 (reused slot 0)" '(4 0)
                      (list (subcompose-active-count sc) (subcompose-pool-count sc)))
          (test-assert "slot 4 reused exact eq? <layout-node> from slot 0"
                       (eq? n0 (hashv-ref slot-nodes 4)))
          (test-equal "scrolled row 0 is R1" "R1 │" (row-str surf 0))
          (test-equal "scrolled row 3 is R4" "R4 │" (row-str surf 3))

          ;; Toggle parent theme: %dark-theme -> %light-theme flows into subcomposed items!
          (state-set! theme-st %light-theme)
          (composition-recompose! comp)
          (render-frame! root surf 16 4)
          (test-equal "parent light theme flowed into subcomposed Text"
                      (theme-face %light-theme 'error) (surface-cell-style surf 0 0))
          (test-equal "parent light theme flowed into subcomposed Divider"
                      (theme-face %light-theme 'border) (surface-cell-style surf 0 3))

          ;; Dynamic pool-capacity shrink via SubcomposeLayout's own #:pool-capacity prop
          (state-set! visible-rows 1)
          (render-frame! root surf 16 4)
          (test-equal "pool grew to 3 after shrinking visible-rows to 1" '(1 3)
                      (list (subcompose-active-count sc) (subcompose-pool-count sc)))
          (state-set! pool-cap 1)
          (composition-recompose! comp)
          (render-frame! root surf 16 4)
          (test-equal "pool trimmed to 1 after #:pool-capacity shrink" 1 (subcompose-pool-count sc))

          (composition-check-invariants! comp)
          (layout-node-check-invariants! root)
          (unmount-ui! fobs root comp)
          (test-equal "unmount disposed all active & pooled subcompositions" '(0 0)
                      (list (subcompose-active-count sc) (subcompose-pool-count sc))))))))

;;; ============================================================================
;;; Group 5: M2C-2 Adversarial High Batch 1 Regressions (F-05, F-06, F-07, F-08)
;;; ============================================================================

(test-group "m2c2-adversarial-high-batch-1-foundation"
  ;; F-05: SplitPane child min-constraints loosened, pane clipping enforced, args validated
  (let ((surf (make-text-surface 3 11))
        (inner-box #f))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (SplitPane
            (lambda ()
              (Box #:modifier (modifier (size 2 1) (align 'center))
                   #:content (lambda () (Text "OK"))))
            (lambda () (Text "RIGHT"))
            #:modifier (fill-max-size)
            #:orientation 'horizontal
            #:fixed-first 5
            #:divider? #t))))
      (lambda (fobs root comp)
        (render-frame! root surf 11 3)
        (let* ((sp (car (layout-node-children root)))
               (slot0 (car (layout-node-children sp))))
          (set! inner-box (car (layout-node-children slot0)))
          (test-equal "F-05 SplitPane child keeps requested 2x1 size"
                      '(2 1) (list (layout-node-width inner-box) (layout-node-height inner-box)))
          (test-equal "F-05 SplitPane child aligned inside 5x3 slot"
                      '(1 1) (list (layout-node-x inner-box) (layout-node-y inner-box)))
          (test-equal "F-05 row 0 shows RIGHT past divider" "     │RIGHT" (row-str surf 0))
          (test-equal "F-05 row 1 shows centered OK" " OK  │" (row-str surf 1)))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  (let ((surf (make-text-surface 1 11)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (SplitPane
            (lambda ()
              (Box #:modifier (offset 3 0)
                   #:content (lambda () (Text "OVERFLOWING"))))
            (lambda () (Text "RIGHT"))
            #:modifier (fill-max-size)
            #:orientation 'horizontal
            #:fixed-first 4
            #:divider? #t))))
      (lambda (fobs root comp)
        (render-frame! root surf 11 1)
        (test-equal "F-05 overflowing/offset pane child clipped before divider"
                    "   O│RIGHT" (row-str surf 0))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  (test-assert "F-05 SplitPane rejects ratio > 1.0"
               (raises-assertion?
                (lambda ()
                  (mount-ui! (lambda () (SplitPane (lambda () #f) (lambda () #f) #:ratio 1.5))))))
  (test-assert "F-05 SplitPane rejects ratio < 0.0"
               (raises-assertion?
                (lambda ()
                  (mount-ui! (lambda () (SplitPane (lambda () #f) (lambda () #f) #:ratio -0.1))))))
  (test-assert "F-05 SplitPane rejects both fixed-first and fixed-second"
               (raises-assertion?
                (lambda ()
                  (mount-ui! (lambda () (SplitPane (lambda () #f) (lambda () #f)
                                                   #:fixed-first 3 #:fixed-second 3))))))

  ;; F-06: Vertical Divider in unconstrained Row & horizontal Divider in intrinsic sidebar Column
  (let ((surf (make-text-surface 6 20)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Column #:modifier (fill-max-size)
                   #:content
                   (lambda ()
                     (Row #:modifier (fill-max-width)
                          #:content
                          (lambda ()
                            (Text "L")
                            (Divider #:orientation 'vertical)
                            (Text "R")))
                     (Text "Below"))))))
      (lambda (fobs root comp)
        (render-frame! root surf 20 6)
        (let* ((col (car (layout-node-children root)))
               (row (car (layout-node-children col))))
          (test-equal "F-06 unconstrained Row with vdivider has height 1 (not 6)"
                      1 (layout-node-height row)))
        (test-equal "F-06 row 0" "L│R" (row-str surf 0))
        (test-equal "F-06 row 1" "Below" (row-str surf 1))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  (let ((surf (make-text-surface 4 20)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Row #:modifier (fill-max-size)
                #:content
                (lambda ()
                  (Text "A")
                  (Divider #:orientation 'vertical #:modifier (height 3))
                  (Text "B"))))))
      (lambda (fobs root comp)
        (render-frame! root surf 20 4)
        (let* ((row (car (layout-node-children root)))
               (div (cadr (layout-node-children row))))
          (test-equal "F-06 explicit (height 3) overrides vdivider stretch"
                      3 (layout-node-height div)))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  (let ((surf (make-text-surface 4 20)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Row #:modifier (fill-max-size)
                #:content
                (lambda ()
                  (Column #:content
                          (lambda ()
                            (Text "Menu")
                            (Divider)
                            (Text "Quit")))
                  (Text "|Body"))))))
      (lambda (fobs root comp)
        (render-frame! root surf 20 4)
        (let* ((row (car (layout-node-children root)))
               (side (car (layout-node-children row))))
          (test-equal "F-06 intrinsic sidebar Column width is 4 (not 20)"
                      4 (layout-node-width side)))
        (test-equal "F-06 sidebar row 0" "Menu|Body" (row-str surf 0))
        (test-equal "F-06 sidebar row 1 divider matches width 4" "────" (row-str surf 1))
        (test-equal "F-06 sidebar row 2" "Quit" (row-str surf 2))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  ;; F-06: Greedy SplitPane preceding Divider still reserves Divider's row
  (let ((surf (make-text-surface 4 12)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (Column #:modifier (fill-max-size)
                   #:content
                   (lambda ()
                     (SplitPane
                      (lambda () (Text "A"))
                      (lambda () (Text "B"))
                      #:fixed-first 4
                      #:divider? #t)
                     (Divider))))))
      (lambda (fobs root comp)
        (render-frame! root surf 12 4)
        (let* ((col (car (layout-node-children root)))
               (sp (car (layout-node-children col)))
               (div (cadr (layout-node-children col))))
          (test-equal "F-06 greedy SplitPane yields 1 row to trailing Divider"
                      3 (layout-node-height sp))
          (test-equal "F-06 trailing Divider keeps height 1 on bottom row"
                      1 (layout-node-height div)))
        (test-equal "F-06 trailing Divider draws full width at row 3"
                    "────────────" (row-str surf 3))
        (composition-check-invariants! comp)
        (layout-node-check-invariants! root)
        (unmount-ui! fobs root comp))))

  ;; F-07: CJK wide-glyph right-clip edge never teleports ellipsis; unmeasured & shrunk draw safe
  (let ((clip-w (make-state 1))
        (surf (make-text-surface 1 4)))
    (call-with-values
      (lambda ()
        (mount-ui!
         (lambda ()
           (let ((cw (state-ref clip-w)))
             (Layout #:tag 'clip-viewport
                     #:modifier (modifier (size cw 1) (clip-to-bounds))
                     #:measure-policy
                     (lambda (node _c)
                       (let ((ch (car (layout-node-children node))))
                         (measure-layout-node! ch (tight-constraints 4 1))
                         (place-layout-node! ch 0 0)
                         (pack-size cw 1)))
                     #:content
                     (lambda ()
                       (Text "漢字漢字" #:overflow 'ellipsis)))))))
      (lambda (fobs root comp)
        (render-frame! root surf 4 1)
        (test-equal "F-07 CJK clip-edge [0,1) does not teleport ellipsis into col 0"
                    " " (surface-cell-string surf 0 0))
        (state-set! clip-w 3)
        (composition-recompose! comp)
        (render-frame! root surf 4 1)
        (test-equal "F-07 CJK clip-edge [0,3) renders prefix + ellipsis in place"
                    "漢…" (row-str surf 0))
        (unmount-ui! fobs root comp))))

  (let ((surf-tiny (make-text-surface 1 1))
        (surf-shrunk (make-text-surface 1 6)))
    (call-with-values
      (lambda ()
        (mount-ui! (lambda () (Text "HelloWorld" #:overflow 'ellipsis))))
      (lambda (fobs root comp)
        ;; Draw BEFORE measuring -> must not poison cache for subsequent measure!
        (layout-tree-draw! root surf-tiny #:clear? #t)
        (let ((ps (layout-tree-measure! root (make-constraints #:min-w 0 #:max-w 20 #:min-h 0 #:max-h 2))))
          (test-equal "F-07 unmeasured draw did not poison cache (full width 10)"
                      10 (unpack-size-w ps)))
        ;; Now draw cached 10-col Text into a shrunk 4x1 box directly via draw-fn
        (let* ((txt-node (car (layout-node-children root)))
               (dfn (layout-node-draw-fn txt-node)))
          (surface-clear! surf-shrunk)
          (dfn txt-node surf-shrunk 0 0 4 1)
          (test-equal "F-07 shrunk draw box ellipsizes cleanly" "Hel…" (row-str surf-shrunk 0)))
        (unmount-ui! fobs root comp))))

  ;; F-08: Scan scratch pool bounded at <= 16384 u32 words & thread-safe
  (let* ((huge (make-string 20000 #\a))
         (w (string-display-width huge))
         (pooled (atomic-box-ref (@@ (guixmacs ui foundation) %foundation-scan-scratch-atom))))
    (test-equal "F-08 huge string width exact" 20000 w)
    (test-assert "F-08 pooled scratch buffer capped <= 16384 u32 words"
                 (and pooled (<= (u32vector-length pooled) 16384))))
  (when (provided? 'threads)
    (let* ((spawn (module-ref (resolve-interface '(ice-9 threads)) 'call-with-new-thread))
           (join  (module-ref (resolve-interface '(ice-9 threads)) 'join-thread))
           (sample "alpha 漢字 beta e\u0301 gamma 👨‍👩‍👧‍👦 delta")
           (expected (string-display-width sample))
           (worker (lambda ()
                     (let lp ((i 0) (ok? #t))
                       (if (>= i 200)
                           ok?
                           (lp (+ i 1) (and ok? (= (string-display-width sample) expected)))))))
           (t1 (spawn worker))
           (t2 (spawn worker)))
      (test-assert "F-08 concurrent string-display-width thread 1" (join t1))
      (test-assert "F-08 concurrent string-display-width thread 2" (join t2)))))

(finish-test-suite! "guixmacs-ui-foundation")
