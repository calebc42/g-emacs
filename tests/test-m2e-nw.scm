;;; guixmacs --- M2E End-to-End Workbench Tests (Headless + Real-PTY -nw + Live RPC)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-4)
             (srfi srfi-64)
             (rnrs bytevectors)
             (rnrs io ports)
             (ice-9 atomic)
             (ice-9 match)
             (fibers)
             (fibers conditions)
             (fibers operations)
             (fibers timers)
             ((guixmacs kernel raw) #:select (gm-utf8-scan-clusters!))
             (guixmacs result)
             (guixmacs buffer)
             (guixmacs ui design)
             (guixmacs ui layout)
             (guixmacs ui editor-surface)
             (guixmacs tty input)
             (guixmacs applier headless)
             (guixmacs kernel pty)
             (guixmacs repl)
             (guixmacs app tty))

(define (assert-contains-str hay needle)
  (let ((hlen (string-length hay))
        (nlen (string-length needle)))
    (let lp ((i 0))
      (cond
       ((> (+ i nlen) hlen) #f)
       ((string=? (substring hay i (+ i nlen)) needle) #t)
       (else (lp (+ i 1)))))))

(define (lines-contain? lines needle)
  (let lp ((xs lines))
    (cond
     ((null? xs) #f)
     ((assert-contains-str (car xs) needle) #t)
     (else (lp (cdr xs))))))

(define (type-string! hs str)
  (let ((n (string-length str)))
    (do ((i 0 (+ i 1))) ((>= i n))
      (headless-send-key! hs (string-ref str i) MOD_NONE 'press))))

(define (send-ctrl! hs ch)
  (headless-send-key! hs ch MOD_CTRL 'press))

(define (send-alt! hs ch)
  (headless-send-key! hs ch MOD_ALT 'press))

(define (measure-alloc-bytes thunk)
  (gc)
  (let ((before (assq-ref (gc-stats) 'total-bytes-allocated)))
    (thunk)
    (let ((after (assq-ref (gc-stats) 'total-bytes-allocated)))
      (if (and before after) (- after before) 0))))

(define (make-temp-dir prefix)
  (let loop ((n 0))
    (let ((dir (format #f "/tmp/~a-~a-~a" prefix (getpid) n)))
      (if (file-exists? dir)
          (loop (+ n 1))
          (begin
            (mkdir dir #o700)
            dir)))))

(define (rm-rf-dir dir)
  (when (and dir (file-exists? dir))
    (let ((st (false-if-exception (lstat dir))))
      (when (and st (eq? (stat:type st) 'directory))
        (let ((ds (false-if-exception (opendir dir))))
          (when ds
            (let lp ()
              (let ((ent (readdir ds)))
                (unless (eof-object? ent)
                  (unless (or (string=? ent ".") (string=? ent ".."))
                    (let ((p (string-append dir "/" ent)))
                      (false-if-exception (delete-file p))))
                  (lp))))
            (closedir ds)))
        (false-if-exception (rmdir dir))))))

(define (read-file-text path)
  (call-with-input-file path get-string-all))

(define (write-file-text path text)
  (call-with-output-file path (lambda (p) (display text p))))

(define (bv-chunks->bytevector chunks-rev)
  (let* ((chunks (reverse chunks-rev))
         (total (apply + (map bytevector-length chunks)))
         (out (make-bytevector total 0)))
    (let lp ((xs chunks) (off 0))
      (if (null? xs)
          out
          (let* ((c (car xs))
                 (n (bytevector-length c)))
            (bytevector-copy! c 0 out off n)
            (lp (cdr xs) (+ off n)))))))

(define (bv-contains-ascii? bv str)
  (let* ((needle (string->utf8 str))
         (hlen (bytevector-length bv))
         (nlen (bytevector-length needle)))
    (let lp ((i 0))
      (cond
       ((> (+ i nlen) hlen) #f)
       ((let mlp ((j 0))
          (cond
           ((>= j nlen) #t)
           ((= (bytevector-u8-ref bv (+ i j)) (bytevector-u8-ref needle j))
            (mlp (+ j 1)))
           (else #f)))
        #t)
       (else (lp (+ i 1)))))))

(test-begin "m2e-nw")

;;; ============================================================================
;;; Group 1: CLI Argument Parsing
;;; ============================================================================
(test-group "cli-args"
  (let ((r (parse-tty-cli-args '("-nw"))))
    (test-assert (ok? r))
    (test-equal #f (tty-cli-config-listen? (ok-value r)))
    (test-equal #f (tty-cli-config-socket-path (ok-value r)))
    (test-equal 'dark (tty-cli-config-theme (ok-value r)))
    (test-equal '() (tty-cli-config-eval-exprs (ok-value r)))
    (test-equal '() (tty-cli-config-file-specs (ok-value r))))

  (let ((r (parse-tty-cli-args
            '("--no-window-system" "--listen" "--theme=light"
              "--eval" "(+ 1 2)" "--eval=(+ 3 4)"
              "+12:4" "foo.scm" "--" "-weird.scm"))))
    (test-assert (ok? r))
    (let ((cfg (ok-value r)))
      (test-equal #t (tty-cli-config-listen? cfg))
      (test-equal #f (tty-cli-config-socket-path cfg))
      (test-equal 'light (tty-cli-config-theme cfg))
      (test-equal '((+ 1 2) (+ 3 4))
                  (map (lambda (s) (call-with-input-string s read))
                       (tty-cli-config-eval-exprs cfg)))
      (test-equal '(("foo.scm" 12 4) ("-weird.scm" #f #f))
                  (tty-cli-config-file-specs cfg))))

  (let ((r (parse-tty-cli-args '("-nw" "--socket" "/tmp/x.sock" "+7" "bar.c"))))
    (test-assert (ok? r))
    (test-equal #t (tty-cli-config-listen? (ok-value r)))
    (test-equal "/tmp/x.sock" (tty-cli-config-socket-path (ok-value r)))
    (test-equal '(("bar.c" 7 #f)) (tty-cli-config-file-specs (ok-value r))))

  (test-assert (err? (parse-tty-cli-args '("--socket" "/tmp/x.sock"))))
  (test-assert (err? (parse-tty-cli-args '("-nw" "--bogus-flag"))))
  (test-assert (err? (parse-tty-cli-args '("-nw" "--theme" "neon"))))
  (test-assert (err? (parse-tty-cli-args '("-nw" "--socket" "a" "--socket=b"))))
  (test-assert (err? (parse-tty-cli-args '("-nw" "--eval"))))
  (test-assert (err? (parse-tty-cli-args '("-nw" "+5")))))

;;; ============================================================================
;;; Group 2: Headless Workbench, 3-Phase Isolation & 0 B Clean Idle
;;; ============================================================================
(test-group "headless-3phase-and-idle"
  (let* ((wb (make-tty-workbench #:theme %dark-theme))
         (hs (make-headless-session (lambda () (WorkbenchRoot wb))
                                    #:width 100 #:height 30
                                    #:tab-focus-navigation? #f
                                    #:on-event (lambda (ev) (workbench-handle-event! wb ev)))))
    (atomic-box-set! (struct-ref wb 3) hs)
    (let* ((_f1 (headless-render-frame! hs))
           (lines1 (headless-lines hs)))
      (request-focus! (headless-focus-manager hs) (pane-leaf-focus-id (workbench-active-pane wb)))
      (test-assert "scratch welcome visible"
                   (lines-contain? lines1 "Welcome to guixmacs -nw"))
      (test-assert "scratch modeline visible"
                   (lines-contain? lines1 "*scratch*"))
      (test-assert "echo ready visible"
                   (lines-contain? lines1 "guixmacs ready")))

    ;; Cursor motion: +0 recompose, +0 layout, +1 draw
    (let ((s0 (headless-stats hs)))
      (send-ctrl! hs #\b)
      (headless-render-frame! hs)
      (let ((s1 (headless-stats hs)))
        (test-equal "cursor move: +0 recompose"
                    (assq-ref s0 'recompose-frames)
                    (assq-ref s1 'recompose-frames))
        (test-equal "cursor move: +0 layout"
                    (assq-ref s0 'layout-frames)
                    (assq-ref s1 'layout-frames))
        (test-assert "cursor move: >= +1 draw"
                     (> (assq-ref s1 'draw-frames)
                        (assq-ref s0 'draw-frames)))))

    ;; Character typing: +0 recompose, +1 layout, +1 draw
    (send-ctrl! hs #\e)
    (headless-render-frame! hs)
    (let ((s0 (headless-stats hs)))
      (headless-send-key! hs #\space MOD_NONE 'press)
      (headless-render-frame! hs)
      (let ((s1 (headless-stats hs)))
        (test-equal "typing: +0 recompose"
                    (assq-ref s0 'recompose-frames)
                    (assq-ref s1 'recompose-frames))
        (test-assert "typing: +layout"
                     (> (assq-ref s1 'layout-frames)
                        (assq-ref s0 'layout-frames)))
        (test-assert "typing: +draw"
                     (> (assq-ref s1 'draw-frames)
                        (assq-ref s0 'draw-frames)))))

    ;; Clean steady-state idle frame allocation (compiled mode only)
    (headless-render-frame! hs)
    (headless-render-frame! hs)
    (unless (let ((d (getenv "GUIXMACS_DEV"))) (and d (not (string=? d "0"))))
      (let ((delta (measure-alloc-bytes
                    (lambda ()
                      (do ((i 0 (+ i 1))) ((>= i 20))
                        (headless-render-frame! hs))))))
        (test-equal "clean idle 20 frames allocate 0 B" 0 delta)))

    (headless-dispose! hs)
    (workbench-dispose! wb)))

;;; ============================================================================
;;; Group 3: Splits, Kitty M-:, Inline Eval Pill, M-x Tab, Search, Paste & Help
;;; ============================================================================
(test-group "interactive-workbench-features"
  (let* ((wb (make-tty-workbench #:theme %dark-theme))
         (hs (make-headless-session (lambda () (WorkbenchRoot wb))
                                    #:width 100 #:height 30
                                    #:tab-focus-navigation? #f
                                    #:on-event (lambda (ev) (workbench-handle-event! wb ev)))))
    (atomic-box-set! (struct-ref wb 3) hs)
    (headless-render-frame! hs)
    (request-focus! (headless-focus-manager hs) (pane-leaf-focus-id (workbench-active-pane wb)))

    ;; C-x 3 horizontal split -> 2 panes with │ divider
    (send-ctrl! hs #\x)
    (headless-send-key! hs #\3 MOD_NONE 'press)
    (headless-render-frame! hs)
    (test-equal "C-x 3 creates 2 panes" 2 (length (workbench-panes wb)))
    (test-assert "horizontal split renders vertical divider"
                 (lines-contain? (headless-lines hs) "│"))

    ;; C-x 2 vertical split -> 3 panes
    (send-ctrl! hs #\x)
    (headless-send-key! hs #\2 MOD_NONE 'press)
    (headless-render-frame! hs)
    (test-equal "C-x 2 creates 3 panes" 3 (length (workbench-panes wb)))

    ;; C-x o cycles active pane
    (let ((before (workbench-active-pane wb)))
      (send-ctrl! hs #\x)
      (headless-send-key! hs #\o MOD_NONE 'press)
      (headless-render-frame! hs)
      (test-assert "C-x o changes active pane"
                   (not (eq? before (workbench-active-pane wb)))))

    ;; C-x 0 deletes active pane -> 2 panes
    (send-ctrl! hs #\x)
    (headless-send-key! hs #\0 MOD_NONE 'press)
    (headless-render-frame! hs)
    (test-equal "C-x 0 leaves 2 panes" 2 (length (workbench-panes wb)))

    ;; C-x 1 keeps only active pane -> 1 pane
    (send-ctrl! hs #\x)
    (headless-send-key! hs #\1 MOD_NONE 'press)
    (headless-render-frame! hs)
    (test-equal "C-x 1 leaves 1 pane" 1 (length (workbench-panes wb)))

    ;; Kitty CSI-u shifted M-: (CSI 59 ; 4 u => Alt+Shift+;)
    (headless-feed-bytes! hs (string->utf8 "\x1b[59;4u"))
    (headless-render-frame! hs)
    (test-assert "Kitty M-: opens Eval minibuffer" (workbench-minibuffer-active? wb))
    (type-string! hs "(* 6 7)")
    (headless-send-key! hs 'enter MOD_NONE 'press)
    (headless-render-frame! hs)
    (test-assert "M-: echo shows => 42"
                 (assert-contains-str (workbench-echo-text wb) "42"))

    ;; C-x e mounts Tier-2 inline eval pill under (+ 20 22)
    (let ((evs (workbench-current-view wb)))
      (send-alt! hs #\>)
      (headless-render-frame! hs)
      (send-ctrl! hs #\x)
      (headless-send-key! hs #\e MOD_NONE 'press)
      (headless-render-frame! hs)
      (test-equal "C-x e mounts 1 composable inline block"
                  1 (editor-view-composable-block-count evs))
      (test-assert "inline pill renders => 42"
                   (lines-contain? (headless-lines hs) "42"))

      ;; M-x Tab completion: clear-inline -> clear-inline-results
      (send-alt! hs #\x)
      (type-string! hs "clear-inline")
      (headless-send-key! hs 'tab MOD_NONE 'press)
      (test-equal "M-x Tab completes clear-inline-results"
                  "clear-inline-results" (workbench-minibuffer-input wb))
      (headless-send-key! hs 'enter MOD_NONE 'press)
      (headless-render-frame! hs)
      (test-equal "clear-inline-results removes block"
                  0 (editor-view-composable-block-count evs)))

    ;; C-s incremental search & C-g restore
    (let* ((evs (workbench-current-view wb))
           (orig (editor-view-point-offset evs)))
      (send-ctrl! hs #\s)
      (type-string! hs "Quick Keys")
      (headless-render-frame! hs)
      (test-assert "I-search moved point to match"
                   (< (editor-view-point-offset evs) orig))
      (send-ctrl! hs #\g)
      (headless-render-frame! hs)
      (test-equal "C-g cancels isearch and restores point"
                  orig (editor-view-point-offset evs)))

    ;; Bracketed paste in single transaction + undo/redo
    (let* ((evs (workbench-current-view wb))
           (len0 (buffer-byte-length (editor-view-buffer evs))))
      (headless-dispatch-event! hs (make-paste-event "\n(define p 99)"))
      (headless-render-frame! hs)
      (test-equal "paste inserted exact bytes"
                  (+ len0 14) (buffer-byte-length (editor-view-buffer evs)))
      (send-ctrl! hs #\/)
      (headless-render-frame! hs)
      (test-equal "single C-/ undoes entire paste"
                  len0 (buffer-byte-length (editor-view-buffer evs)))
      (send-alt! hs #\/)
      (headless-render-frame! hs)
      (test-equal "M-/ redoes entire paste"
                  (+ len0 14) (buffer-byte-length (editor-view-buffer evs))))

    ;; F1 opens help overlay, Escape closes it
    (headless-send-key! hs 'f1 MOD_NONE 'press)
    (headless-render-frame! hs)
    (test-assert "F1 opens help overlay" (workbench-help-open? wb))
    (test-assert "help overlay renders title"
                 (lines-contain? (headless-lines hs) "Keybindings & Live Image"))
    (headless-send-key! hs 'escape MOD_NONE 'press)
    (headless-render-frame! hs)
    (test-assert "Escape closes help overlay" (not (workbench-help-open? wb)))

    (headless-dispose! hs)
    (workbench-dispose! wb)))

;;; ============================================================================
;;; Group 3b: Persistent VT100/xterm Screen-Grid Oracle Parity Across Frames
;;; ============================================================================
(define (make-vt-oracle rows cols)
  (vector rows cols 0 0 #f #t 0 (make-vector (* rows cols) " ")))

(define (vt-rows vt) (vector-ref vt 0))
(define (vt-cols vt) (vector-ref vt 1))
(define (vt-row vt) (vector-ref vt 2))
(define (vt-col vt) (vector-ref vt 3))
(define (vt-pending-wrap? vt) (vector-ref vt 4))
(define (vt-cursor-visible? vt) (vector-ref vt 5))
(define (vt-sync-depth vt) (vector-ref vt 6))
(define (vt-grid vt) (vector-ref vt 7))
(define (vt-set-row! vt v) (vector-set! vt 2 v))
(define (vt-set-col! vt v) (vector-set! vt 3 v))
(define (vt-set-pending-wrap?! vt v) (vector-set! vt 4 v))
(define (vt-set-cursor-visible?! vt v) (vector-set! vt 5 v))
(define (vt-set-sync-depth! vt v) (vector-set! vt 6 v))

(define (vt-clear-grid! vt)
  (let ((g (vt-grid vt)))
    (do ((i 0 (+ i 1))) ((>= i (vector-length g)))
      (vector-set! g i " "))))

(define (vt-scroll-up! vt)
  (let ((rows (vt-rows vt))
        (cols (vt-cols vt))
        (g (vt-grid vt)))
    (do ((r 0 (+ r 1))) ((>= r (- rows 1)))
      (let ((dst (* r cols))
            (src (* (+ r 1) cols)))
        (do ((c 0 (+ c 1))) ((>= c cols))
          (vector-set! g (+ dst c) (vector-ref g (+ src c))))))
    (let ((last-base (* (- rows 1) cols)))
      (do ((c 0 (+ c 1))) ((>= c cols))
        (vector-set! g (+ last-base c) " ")))))

(define (vt-line-feed! vt)
  (vt-set-pending-wrap?! vt #f)
  (if (>= (vt-row vt) (- (vt-rows vt) 1))
      (vt-scroll-up! vt)
      (vt-set-row! vt (+ (vt-row vt) 1))))

(define (vt-heal-cell! vt r c)
  (let ((cols (vt-cols vt))
        (g (vt-grid vt))
        (base (* r (vt-cols vt))))
    (when (and (>= c 0) (< c cols))
      (let ((cur (vector-ref g (+ base c))))
        (cond
         ((string=? cur "")
          (when (> c 0) (vector-set! g (+ base (- c 1)) " "))
          (vector-set! g (+ base c) " "))
         ((and (< (+ c 1) cols)
               (string=? (vector-ref g (+ base (+ c 1))) ""))
          (vector-set! g (+ base (+ c 1)) " ")
          (vector-set! g (+ base c) " ")))))))

(define (vt-put-cluster! vt str w)
  (let ((cols (vt-cols vt))
        (eff-w (max 1 (min 2 w))))
    (when (vt-pending-wrap? vt)
      (vt-set-col! vt 0)
      (vt-line-feed! vt))
    (when (and (= eff-w 2) (= (vt-col vt) (- cols 1)))
      (vt-heal-cell! vt (vt-row vt) (vt-col vt))
      (vector-set! (vt-grid vt) (+ (* (vt-row vt) cols) (vt-col vt)) " ")
      (vt-set-col! vt 0)
      (vt-line-feed! vt))
    (let ((r (vt-row vt))
          (c (vt-col vt))
          (g (vt-grid vt)))
      (vt-heal-cell! vt r c)
      (when (= eff-w 2) (vt-heal-cell! vt r (+ c 1)))
      (let ((idx (+ (* r cols) c)))
        (vector-set! g idx str)
        (when (= eff-w 2) (vector-set! g (+ idx 1) "")))
      (if (>= (+ c eff-w) cols)
          (begin
            (vt-set-col! vt (- cols 1))
            (vt-set-pending-wrap?! vt #t))
          (begin
            (vt-set-col! vt (+ c eff-w))
            (vt-set-pending-wrap?! vt #f))))))

(define (vt-parse-csi-params str)
  (let ((len (string-length str)))
    (if (= len 0)
        '()
        (let lp ((i 0) (cur #f) (acc '()))
          (cond
           ((>= i len) (reverse (cons (or cur 0) acc)))
           ((char=? (string-ref str i) #\;) (lp (+ i 1) #f (cons (or cur 0) acc)))
           ((char-numeric? (string-ref str i))
            (lp (+ i 1) (+ (* (or cur 0) 10) (- (char->integer (string-ref str i)) 48)) acc))
           (else (lp (+ i 1) cur acc)))))))

(define (vt-handle-csi! vt param-str priv? interm-str final-ch)
  (let ((rows (vt-rows vt))
        (cols (vt-cols vt))
        (params (vt-parse-csi-params param-str)))
    (define (param-or idx default)
      (let ((v (if (< idx (length params)) (list-ref params idx) 0)))
        (if (= v 0) default v)))
    (cond
     (priv?
      (when (= (string-length interm-str) 0)
        (cond
         ((and (equal? params '(25)) (char=? final-ch #\h)) (vt-set-cursor-visible?! vt #t))
         ((and (equal? params '(25)) (char=? final-ch #\l)) (vt-set-cursor-visible?! vt #f))
         ((and (equal? params '(2026)) (char=? final-ch #\h)) (vt-set-sync-depth! vt (+ (vt-sync-depth vt) 1)))
         ((and (equal? params '(2026)) (char=? final-ch #\l)) (vt-set-sync-depth! vt (- (vt-sync-depth vt) 1))))))
     ((string=? interm-str " ") #t)
     ((= (string-length interm-str) 0)
      (case final-ch
        ((#\H #\f)
         (vt-set-row! vt (max 0 (min (- rows 1) (- (param-or 0 1) 1))))
         (vt-set-col! vt (max 0 (min (- cols 1) (- (param-or 1 1) 1))))
         (vt-set-pending-wrap?! vt #f))
        ((#\G)
         (vt-set-col! vt (max 0 (min (- cols 1) (- (param-or 0 1) 1))))
         (vt-set-pending-wrap?! vt #f))
        ((#\A) (vt-set-row! vt (max 0 (- (vt-row vt) (param-or 0 1)))) (vt-set-pending-wrap?! vt #f))
        ((#\B) (vt-set-row! vt (min (- rows 1) (+ (vt-row vt) (param-or 0 1)))) (vt-set-pending-wrap?! vt #f))
        ((#\C) (vt-set-col! vt (min (- cols 1) (+ (vt-col vt) (param-or 0 1)))) (vt-set-pending-wrap?! vt #f))
        ((#\D) (vt-set-col! vt (max 0 (- (vt-col vt) (param-or 0 1)))) (vt-set-pending-wrap?! vt #f))
        ((#\E)
         (vt-set-row! vt (min (- rows 1) (+ (vt-row vt) (param-or 0 1))))
         (vt-set-col! vt 0)
         (vt-set-pending-wrap?! vt #f))
        ((#\F)
         (vt-set-row! vt (max 0 (- (vt-row vt) (param-or 0 1))))
         (vt-set-col! vt 0)
         (vt-set-pending-wrap?! vt #f))
        ((#\J)
         (when (= (if (null? params) 0 (car params)) 2) (vt-clear-grid! vt)))
        ((#\K)
         (let ((mode (if (null? params) 0 (car params)))
               (r (vt-row vt)) (c (vt-col vt)) (g (vt-grid vt)))
           (let ((c0 (if (= mode 0) c 0))
                 (c1 (if (= mode 1) (min cols (+ c 1)) cols)))
             (do ((k c0 (+ k 1))) ((>= k c1))
               (vector-set! g (+ (* r cols) k) " ")))))
        (else #t))))))

(define (vt-oracle-feed! vt bv)
  (let ((len (bytevector-length bv)))
    (let lp ((i 0))
      (when (< i len)
        (let ((b (bytevector-u8-ref bv i)))
          (cond
           ((= b 13) (vt-set-col! vt 0) (vt-set-pending-wrap?! vt #f) (lp (+ i 1)))
           ((= b 10) (vt-line-feed! vt) (lp (+ i 1)))
           ((and (= b 27) (< (+ i 1) len) (= (bytevector-u8-ref bv (+ i 1)) 91))
            (let* ((j0 (+ i 2))
                   (priv? (and (< j0 len) (= (bytevector-u8-ref bv j0) 63)))
                   (j1 (if priv? (+ j0 1) j0)))
              (let p-lp ((j j1) (pchars '()))
                (if (and (< j len)
                         (let ((cb (bytevector-u8-ref bv j)))
                           (and (>= cb #x30) (<= cb #x3f))))
                    (p-lp (+ j 1) (cons (integer->char (bytevector-u8-ref bv j)) pchars))
                    (let i-lp ((k j) (ichars '()))
                      (if (and (< k len)
                               (let ((cb (bytevector-u8-ref bv k)))
                                 (and (>= cb #x20) (<= cb #x2f))))
                          (i-lp (+ k 1) (cons (integer->char (bytevector-u8-ref bv k)) ichars))
                          (if (< k len)
                              (begin
                                (vt-handle-csi! vt (list->string (reverse pchars)) priv?
                                                (list->string (reverse ichars))
                                                (integer->char (bytevector-u8-ref bv k)))
                                (lp (+ k 1)))
                              (lp len))))))))
           ((< b #x20) (lp (+ i 1)))
           (else
            (let r-lp ((end i))
              (if (and (< end len)
                       (let ((eb (bytevector-u8-ref bv end)))
                         (and (>= eb #x20) (not (= eb #x7f)))))
                  (r-lp (+ end 1))
                  (let* ((run-len (- end i))
                         (out (make-u32vector (max 16 (* 4 run-len)) 0))
                         (n (gm-utf8-scan-clusters! bv i run-len out)))
                    (if (>= n 0)
                        (do ((ci 0 (+ ci 1))) ((>= ci n))
                          (let* ((off (u32vector-ref out (* ci 4)))
                                 (clen (u32vector-ref out (+ (* ci 4) 1)))
                                 (cw (u32vector-ref out (+ (* ci 4) 2)))
                                 (slice (make-bytevector clen)))
                            (bytevector-copy! bv (+ i off) slice 0 clen)
                            (vt-put-cluster! vt (utf8->string slice) cw)))
                        (let ((slice (make-bytevector run-len)))
                          (bytevector-copy! bv i slice 0 run-len)
                          (vt-put-cluster! vt (utf8->string slice) 1)))
                    (lp end)))))))))))

(define (vt-oracle->lines vt)
  (let ((rows (vt-rows vt))
        (cols (vt-cols vt))
        (g (vt-grid vt)))
    (let r-lp ((r (- rows 1)) (acc '()))
      (if (< r 0)
          acc
          (let ((base (* r cols)))
            (let c-lp ((c (- cols 1)) (parts '()))
              (if (< c 0)
                  (r-lp (- r 1) (cons (apply string-append parts) acc))
                  (let ((s (vector-ref g (+ base c))))
                    (c-lp (- c 1) (if (string=? s "") parts (cons s parts)))))))))))

(test-group "vt100-oracle-multi-frame-parity"
  (let* ((wb (make-tty-workbench #:theme %dark-theme))
         (hs (make-headless-session (lambda () (WorkbenchRoot wb))
                                    #:width 80 #:height 24
                                    #:tab-focus-navigation? #f
                                    #:on-event (lambda (ev) (workbench-handle-event! wb ev))))
         (vt (make-vt-oracle 24 80))
         (frames 0)
         (mismatches 0))
    (atomic-box-set! (struct-ref wb 3) hs)
    (define (step-frame! label)
      (let ((bv (headless-render-frame! hs)))
        (vt-oracle-feed! vt bv)
        (set! frames (+ frames 1))
        (let ((expected-lines (headless-lines hs #:buffer 'front #:trim-trailing? #f))
              (actual-lines (vt-oracle->lines vt))
              (cur (headless-cursor hs #:buffer 'front)))
          (unless (and (= (vt-sync-depth vt) 0)
                       (equal? expected-lines actual-lines)
                       (= (vt-row vt) (assq-ref cur 'row))
                       (= (vt-col vt) (assq-ref cur 'col))
                       (eq? (vt-cursor-visible? vt) (assq-ref cur 'visible?)))
            (set! mismatches (+ mismatches 1))
            (format (current-error-port)
                    "VT mismatch at ~a: sync=~a cur=(~a,~a,~a) vt=(~a,~a,~a) lines-eq=~a~%"
                    label (vt-sync-depth vt)
                    (assq-ref cur 'row) (assq-ref cur 'col) (assq-ref cur 'visible?)
                    (vt-row vt) (vt-col vt) (vt-cursor-visible? vt)
                    (equal? expected-lines actual-lines))))))

    (step-frame! "initial")
    (request-focus! (headless-focus-manager hs) (pane-leaf-focus-id (workbench-active-pane wb)))
    ;; Cursor movement down x8, right x6, up x5, left x4
    (do ((i 0 (+ i 1))) ((>= i 8))
      (headless-send-key! hs 'down MOD_NONE 'press)
      (step-frame! (format #f "down-~a" i)))
    (do ((i 0 (+ i 1))) ((>= i 6))
      (headless-send-key! hs 'right MOD_NONE 'press)
      (step-frame! (format #f "right-~a" i)))
    (do ((i 0 (+ i 1))) ((>= i 5))
      (headless-send-key! hs 'up MOD_NONE 'press)
      (step-frame! (format #f "up-~a" i)))
    (do ((i 0 (+ i 1))) ((>= i 4))
      (headless-send-key! hs 'left MOD_NONE 'press)
      (step-frame! (format #f "left-~a" i)))
    ;; Insert text, enter, backspace
    (type-string! hs "hi")
    (step-frame! "insert-hi")
    (headless-send-key! hs 'enter MOD_NONE 'press)
    (step-frame! "enter")
    (headless-send-key! hs 'backspace MOD_NONE 'press)
    (step-frame! "backspace")
    ;; C-x 3 horizontal split, C-x o other pane, down x4, C-x 2 vertical split
    (send-ctrl! hs #\x)
    (headless-send-key! hs #\3 MOD_NONE 'press)
    (step-frame! "split-horiz")
    (send-ctrl! hs #\x)
    (headless-send-key! hs #\o MOD_NONE 'press)
    (step-frame! "other-window")
    (do ((i 0 (+ i 1))) ((>= i 4))
      (headless-send-key! hs 'down MOD_NONE 'press)
      (step-frame! (format #f "right-pane-down-~a" i)))
    (send-ctrl! hs #\x)
    (headless-send-key! hs #\2 MOD_NONE 'press)
    (step-frame! "split-vert")
    (test-assert "VT100 cursor stays visible after C-x 2 vertical split"
                 (vt-cursor-visible? vt))
    ;; M-: minibuffer open + type (+ 1 2) + enter
    (send-alt! hs #\:)
    (step-frame! "minibuf-open")
    (type-string! hs "(+ 1 2)")
    (step-frame! "minibuf-type")
    (headless-send-key! hs 'enter MOD_NONE 'press)
    (step-frame! "minibuf-submit")
    ;; F1 help overlay open hides cursor, F1 close restores cursor
    (headless-send-key! hs 'f1 MOD_NONE 'press)
    (step-frame! "help-open")
    (test-assert "VT100 cursor hidden while F1 help overlay is open"
                 (not (vt-cursor-visible? vt)))
    (headless-send-key! hs 'f1 MOD_NONE 'press)
    (step-frame! "help-close")
    (test-assert "VT100 cursor restored after closing F1 help overlay"
                 (vt-cursor-visible? vt))
    (test-assert "ran > 30 frames through VT100 oracle" (> frames 30))
    (test-equal "zero VT100 screen/cursor parity mismatches across all frames"
                0 mismatches)

    (headless-dispose! hs)
    (workbench-dispose! wb)))

;;; ============================================================================
;;; Group 4: Real-PTY Subprocess `guixmacs -nw --socket ...` + Live M0.5 RPC E2E
;;; ============================================================================
(test-group "real-pty-nw-subprocess-e2e"
  (let* ((tmpdir (make-temp-dir "guixmacs-m2e"))
         (sample-path (string-append tmpdir "/sample.scm"))
         (sock-path (string-append tmpdir "/nw.sock"))
         (exe (or (false-if-exception (readlink "/proc/self/exe")) "./build/guixmacs")))
    (write-file-text sample-path "(define x 10)\n")
    (run-fibers
     (lambda ()
       (let ((chunks-box (make-atomic-box '()))
             (eof-cond (make-condition)))
         (let ((pty-res (pty-spawn (list exe "-nw" "--socket" sock-path sample-path)
                                   #:rows 28 #:cols 100)))
           (test-assert "pty-spawn guixmacs -nw succeeded" (ok? pty-res))
           (when (ok? pty-res)
             (let ((pty (ok-value pty-res)))
               (define (drain-loop)
                 (let ((r (pty-read-chunk pty #:max-bytes 16384)))
                   (cond
                    ((and (ok? r) (bytevector? (ok-value r)) (> (bytevector-length (ok-value r)) 0))
                     (let lp ()
                       (let ((cur (atomic-box-ref chunks-box)))
                         (unless (eq? (atomic-box-compare-and-swap! chunks-box cur (cons (ok-value r) cur)) cur)
                           (lp))))
                     (drain-loop))
                    (else (signal-condition! eof-cond)))))

               (spawn-fiber drain-loop)

               ;; Wait for Unix socket to come up (bounded poll, max 10s).
               (let ((connected #f))
                 (let wait-sock ((tries 0))
                   (cond
                    ((>= tries 200) #f)
                    ((file-exists? sock-path)
                     (let ((cr (repl-connect sock-path #:client-name "m2e-test")))
                       (if (ok? cr)
                           (set! connected (ok-value cr))
                           (begin
                             (perform-operation (sleep-operation 0.05))
                             (wait-sock (+ tries 1))))))
                    (else
                     (perform-operation (sleep-operation 0.05))
                     (wait-sock (+ tries 1)))))

                 (test-assert "connected to live -nw RPC socket" (repl-client? connected))
                 (when connected
                   (let ((st-res (repl-client-request connected 'editor/status '())))
                     (test-assert "editor/status ok" (ok? st-res))
                     (when (ok? st-res)
                       (let ((st (ok-value st-res)))
                         (test-equal "width 100" 100 (assq-ref st 'width))
                         (test-equal "height 28" 28 (assq-ref st 'height))
                         (test-equal "active buffer sample.scm" "sample.scm" (assq-ref st 'active-buffer))
                         (test-equal "initial theme dark" 'dark (assq-ref st 'theme)))))

                   (let ((sc-res (repl-client-request connected 'editor/screenshot '())))
                     (test-assert "editor/screenshot ok" (ok? sc-res))
                     (when (ok? sc-res)
                       (let ((lines (assq-ref (ok-value sc-res) 'lines)))
                         (test-assert "screen shows sample.scm content"
                                      (lines-contain? lines "(define x 10)")))))

                   ;; Drive real keystrokes: M->, type (+ x 32), C-x C-e, C-x C-s
                   (pty-write-all pty (string->utf8 "\x1b>(+ x 32)\x18\x05\x18\x13"))

                   ;; Poll until saved & echo shows 42 (bounded 5s).
                   (let poll ((tries 0))
                     (when (< tries 100)
                       (let ((sr (repl-client-request connected 'editor/status '())))
                         (if (and (ok? sr)
                                  (not (assq-ref (ok-value sr) 'active-buffer-modified?))
                                  (file-exists? sample-path)
                                  (string=? (read-file-text sample-path) "(define x 10)\n(+ x 32)"))
                             #t
                             (begin
                               (perform-operation (sleep-operation 0.05))
                               (poll (+ tries 1)))))))

                   (test-equal "sample.scm saved to disk via C-x C-s"
                               "(define x 10)\n(+ x 32)" (read-file-text sample-path))

                   ;; Live theme mutation & inspector describe over RPC
                   (let ((th-res (repl-client-request connected 'editor/set-theme '((theme . light)))))
                     (test-assert "editor/set-theme light ok" (ok? th-res))
                     (when (ok? th-res)
                       (test-equal "theme switched to light" 'light (assq-ref (ok-value th-res) 'theme))))

                   (let ((desc-res (repl-client-eval-region
                                    connected
                                    "(begin (use-modules (guixmacs inspect) (guixmacs app tty)) (description-kind (describe (workbench-image (current-workbench)) (current-workbench))))")))
                     (test-assert "describe (current-workbench) ok" (ok? desc-res)))

                   ;; Split right via PTY C-x 3 and confirm pane-count == 2
                   (pty-write-all pty (string->utf8 "\x183"))
                   (let poll-p ((tries 0) (pc 1))
                     (if (or (>= tries 60) (= pc 2))
                         (test-equal "C-x 3 via PTY creates 2 panes" 2 pc)
                         (let ((sr (repl-client-request connected 'editor/status '())))
                           (let ((cur-pc (if (ok? sr) (assq-ref (ok-value sr) 'pane-count) 1)))
                             (if (= cur-pc 2)
                                 (test-equal "C-x 3 via PTY creates 2 panes" 2 cur-pc)
                                 (begin
                                   (perform-operation (sleep-operation 0.05))
                                   (poll-p (+ tries 1) cur-pc)))))))

                   (repl-client-close! connected))

                 ;; Quit via real PTY C-x C-c (bounded 5s wait so regressions never hang)
                 (pty-write-all pty (string->utf8 "\x18\x03"))
                 (let ((wait-res (perform-operation
                                  (choice-operation
                                   (pty-wait-operation pty)
                                   (wrap-operation (sleep-operation 5.0)
                                                   (lambda () 'timeout))))))
                   (when (eq? wait-res 'timeout)
                     (pty-kill! pty 9)
                     (pty-wait pty))
                   (test-assert "guixmacs -nw exited cleanly" (ok? wait-res))
                   (when (ok? wait-res)
                     (test-equal "exit state exited" 'exited (pty-status-state (ok-value wait-res)))
                     (test-equal "exit code 0" 0 (pty-status-code (ok-value wait-res)))))

                 ;; Wait briefly for reader EOF
                 (perform-operation
                  (choice-operation
                   (wait-operation eof-cond)
                   (sleep-operation 1.0)))

                 (pty-close! pty)

                 (let ((out-bv (bv-chunks->bytevector (atomic-box-ref chunks-box))))
                   (test-assert "PTY saw alt-screen enter \\x1b[?1049h"
                                (bv-contains-ascii? out-bv "\x1b[?1049h"))
                   (test-assert "PTY saw DEC 2026 sync output"
                                (bv-contains-ascii? out-bv "\x1b[?2026h"))
                   (test-assert "PTY saw alt-screen exit \\x1b[?1049l"
                                (bv-contains-ascii? out-bv "\x1b[?1049l")))))))))
     #:drain? #f)
    (rm-rf-dir tmpdir)))

(let ((runner (test-runner-current)))
  (let ((fail-count (+ (test-runner-fail-count runner)
                       (test-runner-xpass-count runner))))
    (test-end "m2e-nw")
    (exit (if (= fail-count 0) 0 1))))
