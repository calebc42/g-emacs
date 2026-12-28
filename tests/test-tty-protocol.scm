;;; guixmacs --- SRFI-64 unit, PTY, golden ANSI & ddmin streaming fuzz suite (M2C-1)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-4)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 exceptions)
             (ice-9 format)
             (system base compile)
             (system vm program)
             (guixmacs kernel raw)
             (guixmacs kernel pty)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs image)
             (guixmacs inspect)
             (guixmacs ui design)
             (guixmacs tty surface)
             (guixmacs tty ansi)
             (guixmacs tty input))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-tty-protocol.scm"))
                "/test-support.scm"))

(define (bv-contains? hay needle)
  (let ((hlen (bytevector-length hay))
        (nlen (bytevector-length needle)))
    (cond
     ((= nlen 0) #t)
     ((> nlen hlen) #f)
     (else
      (let loop ((i 0))
        (cond
         ((> (+ i nlen) hlen) #f)
         ((let match ((j 0))
            (cond
             ((>= j nlen) #t)
             ((= (bytevector-u8-ref hay (+ i j)) (bytevector-u8-ref needle j))
              (match (+ j 1)))
             (else #f)))
          #t)
         (else (loop (+ i 1)))))))))

(define (str-contains? hay needle)
  (and (string-contains hay needle) #t))

(define (compiled-proc? proc suffix)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file) (string-suffix? suffix file)))))))

(define %tty-compiled?
  (and (compiled-proc? ansi-present-surface! "ansi.scm")
       (compiled-proc? surface-draw-utf8! "surface.scm")))

(test-begin "guixmacs-tty-protocol")

;;; ============================================================================
;;; Group 1: C11 Controlling-TTY Leaf (c/kernel/tty.c) & Emergency SIGTERM Restore
;;; ============================================================================

(test-group "tty-c11-leaf-and-emergency-restore"
  ;; Non-TTY paths and bad FDs fail cleanly with negative errno (never throw).
  (let ((rc (gm-tty-open "/dev/null")))
    (test-assert "gm-tty-open rejects /dev/null with -ENOTTY"
                 (and (integer? rc) (< rc 0))))
  (test-assert "gm-tty-isatty? returns #f for negative fd" (not (gm-tty-isatty? -1)))
  (test-assert "gm-tty-winsize rejects negative fd"
               (= (gm-tty-winsize -1) (- GM_EBADF)))

  ;; Real kernel PTY round-trip via M0 pty-spawn.
  (let ((res (pty-spawn (list "/bin/sh" "-c" "sleep 2") #:rows 24 #:cols 80)))
    (test-assert "pty-spawn succeeded for tty leaf test" (ok? res))
    (when (ok? res)
      (let* ((pty (result-unwrap! res))
             (mfd (pty-fd pty))
             (sname (gm-tty-ptsname mfd)))
        (test-assert "gm-tty-ptsname returned /dev/pts path"
                     (and (string? sname) (string-prefix? "/dev/pts/" sname)))
        (let ((sfd (gm-tty-open sname)))
          (test-assert "gm-tty-open opened PTY slave non-blocking"
                       (and (integer? sfd) (>= sfd 0)))
          (when (and (integer? sfd) (>= sfd 0))
            (test-assert "gm-tty-isatty? true on PTY slave" (gm-tty-isatty? sfd))
            (let ((ws (gm-tty-winsize sfd)))
              (test-equal "initial TIOCGWINSZ = #(24 80 0 0)" #(24 80 0 0) ws))
            (test-equal "gm-tty-set-winsize! succeeds"
                        0 (gm-tty-set-winsize! sfd 42 120 800 600))
            (test-equal "updated TIOCGWINSZ = #(42 120 800 600)"
                        #(42 120 800 600) (gm-tty-winsize sfd))
            (test-equal "pty-resize! agrees with gm-tty-winsize"
                        0 (begin (pty-resize! pty 30 100) 0))
            (test-equal "TIOCGWINSZ after pty-resize!"
                        #(30 100 0 0) (vector-copy (gm-tty-winsize sfd) 0 4))
            ;; Raw mode enter -> verify raw -> non-blocking read returns #f or 0 (VMIN=0/O_NONBLOCK) -> leave -> restored!
            (let ((saved (gm-tty-enter-raw! sfd)))
              (test-assert "gm-tty-enter-raw! returned saved termios bytevector"
                           (bytevector? saved))
              (test-assert "gm-tty-termios-raw? true after enter-raw!"
                           (gm-tty-termios-raw? sfd))
              (let* ((buf (make-bytevector 16 0))
                     (rd (gm-tty-read! sfd buf)))
                (test-assert "gm-tty-read! non-blocking on empty slave returns #f or 0"
                             (or (eq? rd #f) (eqv? rd 0))))
              (let ((msg (string->utf8 "hello-tty")))
                (test-equal "gm-tty-write! wrote full message"
                            (bytevector-length msg) (gm-tty-write! sfd msg)))
              (test-equal "gm-tty-leave-raw! succeeds"
                          0 (gm-tty-leave-raw! sfd saved))
              (test-assert "gm-tty-termios-raw? false after leave-raw!"
                           (not (gm-tty-termios-raw? sfd))))
            (gm-fd-close! sfd)))
        (pty-kill! pty 15)
        (let lp ((tries 0))
          (when (< tries 50)
            (let ((st (pty-waitpid-now pty)))
              (when (or (not (pty-status? st)) (eq? (pty-status-state st) 'running))
                (usleep 10000)
                (lp (+ tries 1))))))
        (pty-close! pty))))

  ;; Subprocess SIGTERM emergency teardown test: verifies gm_tty_emergency_restore
  ;; writes reset sequence and restores canonical termios before default SIGTERM exit!
  (let* ((core-go (or (getenv "GUIXMACS_CORE_GO")
                      (string-append (getcwd) "/build/core.go")))
         (bin-candidate (string-append (dirname core-go) "/guixmacs"))
         (guixmacs-bin (if (file-exists? bin-candidate)
                           bin-candidate
                           (string-append (getcwd) "/build/guixmacs")))
         (script-path (format #f "/tmp/guixmacs-tty-sigterm-~a.scm" (getpid))))
    (call-with-output-file script-path
      (lambda (p)
        (write '(use-modules (guixmacs kernel raw) (guixmacs kernel reactor)) p)
        (newline p)
        (write '(let ((fd (gm-tty-open 0)))
                  (when (and (integer? fd) (>= fd 0))
                    (gm-tty-enter-raw! fd)
                    (display "RAW_READY\n" (current-output-port))
                    (force-output (current-output-port))
                    ;; Park forever waiting for SIGTERM default watchdog delivery.
                    (sleep 10)))
               p)
        (newline p)))
    (let ((env (list (format #f "GUIXMACS_CORE_GO=~a" (or core-go ""))
                     (format #f "LD_LIBRARY_PATH=~a" (or (getenv "LD_LIBRARY_PATH") ""))
                     (format #f "GUILE_EXTENSIONS_PATH=~a" (or (getenv "GUILE_EXTENSIONS_PATH") ""))
                     "GUILE_AUTO_COMPILE=0")))
      (let ((res (pty-spawn (list guixmacs-bin "--run-script" script-path)
                            #:env env #:rows 24 #:cols 80)))
        (test-assert "pty-spawn subprocess for SIGTERM restore test" (ok? res))
        (when (ok? res)
          (let* ((pty (result-unwrap! res))
                 (mfd (pty-fd pty))
                 (sname (gm-tty-ptsname mfd)))
            (let ((out (let lp ((acc "") (tries 0))
                         (if (or (str-contains? acc "RAW_READY") (>= tries 200))
                             acc
                             (let ((bv (make-bytevector 256 0)))
                               (let ((n (gm-tty-read! mfd bv)))
                                 (if (and (integer? n) (> n 0))
                                     (let ((sub (make-bytevector n)))
                                       (bytevector-copy! bv 0 sub 0 n)
                                       (lp (string-append acc (utf8->string-lossy sub)) (+ tries 1)))
                                     (begin (usleep 20000) (lp acc (+ tries 1))))))))))
              (test-assert "subprocess entered raw mode" (str-contains? out "RAW_READY"))
              (let ((sfd (gm-tty-open sname)))
                (when (and (integer? sfd) (>= sfd 0))
                  (test-assert "slave termios is raw before SIGTERM"
                               (gm-tty-termios-raw? sfd))
                  (pty-kill! pty 15)
                  (let ((st (let lp ((tries 0))
                              (let ((cur (pty-waitpid-now pty)))
                                (if (or (and (ok? cur)
                                             (not (eq? (pty-status-state (result-unwrap! cur)) 'running)))
                                        (>= tries 100))
                                    cur
                                    (begin (usleep 10000) (lp (+ tries 1))))))))
                    (test-assert "subprocess exited after SIGTERM"
                                 (and (ok? st)
                                      (not (eq? (pty-status-state (result-unwrap! st)) 'running)))))
                  (test-assert "slave termios restored non-raw after SIGTERM emergency restore"
                               (not (gm-tty-termios-raw? sfd)))
                  (gm-fd-close! sfd)))
              ;; Verify reset sequence bytes appeared on master PTY!
              (let ((tail (let lp ((acc #vu8()) (tries 0))
                            (if (>= tries 20)
                                acc
                                (let ((bv (make-bytevector 512 0)))
                                  (let ((n (gm-tty-read! mfd bv)))
                                    (if (and (integer? n) (> n 0))
                                        (let ((next (make-bytevector (+ (bytevector-length acc) n))))
                                          (bytevector-copy! acc 0 next 0 (bytevector-length acc))
                                          (bytevector-copy! bv 0 next (bytevector-length acc) n)
                                          (lp next (+ tries 1)))
                                        (begin (usleep 10000) (lp acc (+ tries 1))))))))))
                (test-assert "master received ?1049l alt-screen exit on SIGTERM"
                             (bv-contains? tail (string->utf8 "\x1b[?1049l")))
                (test-assert "master received ?2026l sync-end on SIGTERM"
                             (bv-contains? tail (string->utf8 "\x1b[?2026l")))))
            (pty-close! pty)))))
    (false-if-exception (delete-file script-path))))

;;; ============================================================================
;;; Group 2: Zero-Alloc UAX #29 Cluster Scanners & 60-Bit Packed Style/Theme
;;; ============================================================================

(test-group "cluster-scanners-and-design-styles"
  ;; UTF-8 & string cluster scanners: ASCII, combining, CJK, ZWJ family emoji, RI flag, overflow.
  (let* ((sample "A e\u0301中👨\u200d👩\u200d👧🇺🇸")
         (bv (string->utf8 sample))
         (out (make-u32vector 64 0))
         (n-bv (gm-utf8-scan-clusters! bv 0 (bytevector-length bv) out))
         (out2 (make-u32vector 64 0))
         (n-str (gm-string-scan-clusters! sample 0 (string-length sample) out2)))
    (test-equal "UTF-8 scanner found 6 clusters" 6 n-bv)
    (test-equal "string scanner found 6 clusters" 6 n-str)
    (test-equal "widths = (1 1 1 2 2 2)"
                '(1 1 1 2 2 2)
                (map (lambda (i) (u32vector-ref out (+ (* i 4) 2))) '(0 1 2 3 4 5)))
    (test-equal "string scanner widths match UTF-8 scanner"
                '(1 1 1 2 2 2)
                (map (lambda (i) (u32vector-ref out2 (+ (* i 4) 2))) '(0 1 2 3 4 5)))
    (test-equal "ASCII 'A' single-cp field = 65" 65 (u32vector-ref out 3))
    (test-equal "combining e+acute marks multi-cp #xffffffff" #xffffffff (u32vector-ref out (+ (* 2 4) 3)))
    (test-equal "overflow returns negative required u32 words (-24)"
                -24 (gm-utf8-scan-clusters! bv 0 (bytevector-length bv) (make-u32vector 8 0))))

  ;; Zero-alloc check for compiled gm-utf8-scan-clusters!
  (when %tty-compiled?
    (let* ((measure-scan
            (compile
             '(lambda (bv out warmup n)
                (let ((blen (bytevector-length bv)))
                  (define (run-loop count)
                    (let lp ((i 0))
                      (when (< i count)
                        (gm-utf8-scan-clusters! bv 0 blen out)
                        (lp (+ i 1)))))
                  (when (> warmup 0) (run-loop warmup))
                  (define (m count)
                    (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                           (_  (run-loop count))
                           (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                      (- x1 x0)))
                  (let* ((s1 (m 1)) (l1 (m n))
                         (s2 (m 1)) (l2 (m n))
                         (s3 (m 1)) (l3 (m n)))
                    (min (abs (- l1 s1)) (abs (- l2 s2)) (abs (- l3 s3))))))
             #:env (current-module)
             #:to 'value
             #:optimization-level 2))
           (bv (string->utf8 "hello world 0123456789abcdef"))
           (out (make-u32vector 128 0))
           (alloc-bytes (measure-scan bv out 5000 10000)))
      (format #t "  [M2C-1 0-alloc] 10k gm-utf8-scan-clusters! delta=~a B~%" alloc-bytes)
      (test-equal "10k gm-utf8-scan-clusters! allocated 0 bytes" 0 alloc-bytes)))

  ;; 60-bit fixnum packed styles
  (let* ((fg (color-rgb #x88 #xc0 #xd0))
         (bg (color-ansi256 236))
         (st (make-style #:fg fg #:bg bg #:attrs (logior ATTR_BOLD ATTR_ITALIC))))
    (test-assert "packed style fits in 60-bit unsigned fixnum" (style? st))
    (test-equal "style-fg round-trips" fg (style-fg st))
    (test-equal "style-bg round-trips" bg (style-bg st))
    (test-assert "style-has-attr? bold" (style-has-attr? st ATTR_BOLD))
    (test-assert "style-has-attr? italic" (style-has-attr? st ATTR_ITALIC))
    (test-assert "style-has-attr? reverse false" (not (style-has-attr? st ATTR_REVERSE)))
    (let ((merged (style-merge st (make-style #:fg (color-ansi16 1) #:attrs ATTR_UNDERLINE))))
      (test-equal "style-merge overrides fg" (color-ansi16 1) (style-fg merged))
      (test-equal "style-merge keeps bg when overlay bg is default" bg (style-bg merged))
      (test-assert "style-merge ORs attrs"
                   (and (style-has-attr? merged ATTR_BOLD)
                        (style-has-attr? merged ATTR_UNDERLINE))))
    ;; Color quantization
    (test-equal "quantize-style truecolor preserves exact style" st (quantize-style st 'truecolor))
    (let ((q256 (quantize-style st 'ansi256)))
      (test-equal "quantize-style ansi256 maps rgb fg to tag=2"
                  %color-tag-ansi256 (color-tag (style-fg q256))))
    (let ((q16 (quantize-style (style-with-attrs st ATTR_CURLY_UL) 'ansi16)))
      (test-equal "quantize-style ansi16 maps fg to tag=1"
                  %color-tag-ansi16 (color-tag (style-fg q16)))
      (test-assert "quantize-style ansi16 folds curly underline to regular underline"
                   (and (not (style-has-attr? q16 ATTR_CURLY_UL))
                        (style-has-attr? q16 ATTR_UNDERLINE))))
    (let ((qnc (quantize-style st 'no-color)))
      (test-assert "quantize-style no-color strips fg & bg"
                   (and (color-default? (style-fg qnc))
                        (color-default? (style-bg qnc))))
      (test-assert "quantize-style no-color keeps bold/italic"
                   (and (style-has-attr? qnc ATTR_BOLD)
                        (style-has-attr? qnc ATTR_ITALIC)))))

  ;; Environment color mode detection
  (test-equal "NO_COLOR wins over COLORTERM"
              'no-color
              (detect-color-mode #:env-lookup (lambda (k) (cond ((string=? k "NO_COLOR") "1")
                                                                 ((string=? k "COLORTERM") "truecolor")
                                                                 (else #f)))))
  (test-equal "COLORTERM=truecolor -> truecolor"
              'truecolor
              (detect-color-mode #:env-lookup (lambda (k) (if (string=? k "COLORTERM") "truecolor" #f))))
  (test-equal "TERM=xterm-256color -> ansi256"
              'ansi256
              (detect-color-mode #:env-lookup (lambda (k) (if (string=? k "TERM") "xterm-256color" #f))))
  (test-equal "TERM=dumb -> no-color"
              'no-color
              (detect-color-mode #:env-lookup (lambda (k) (if (string=? k "TERM") "dumb" #f))))

  ;; Theme capture dot-prefix fallback
  (test-equal "hierarchical capture lookup falls back to base capture"
              (theme-capture-style %dark-theme "function")
              (theme-capture-style %dark-theme "function.macro.custom")))

;;; ============================================================================
;;; Group 3: Double-Buffered <text-surface> & Wide-Char Healing (INV-TTY2)
;;; ============================================================================

(test-group "text-surface-and-wide-char-healing"
  (let ((surf (make-text-surface 5 10)))
    (surface-draw-string! surf 0 0 "a中b")
    (test-assert "invariants hold after wide CJK draw" (text-surface-check-invariants! surf))
    (test-equal "row 0 renders cleanly" "a中b      " (car (surface->lines surf)))
    (test-equal "wide lead width = 2" 2 (surface-cell-width surf 0 1))
    (test-equal "wide cont width = 0" 0 (surface-cell-width surf 0 2))

    ;; Overwrite LEFT half of wide char -> right continuation heals to space!
    (surface-draw-string! surf 1 0 "X")
    (test-assert "invariants hold after left-half overwrite" (text-surface-check-invariants! surf))
    (test-equal "left-half overwrite healed right half to space"
                "aX b      " (car (surface->lines surf)))

    ;; Draw wide char and overwrite RIGHT half -> left lead heals to space!
    (surface-draw-string! surf 2 1 "界")
    (surface-draw-string! surf 3 1 "Y")
    (test-assert "invariants hold after right-half overwrite" (text-surface-check-invariants! surf))
    (test-equal "right-half overwrite healed left half to space"
                "   Y      " (cadr (surface->lines surf)))

    ;; Shifted wide-over-wide overwrite heals BOTH outer halves!
    (surface-draw-string! surf 2 2 "中文")
    (surface-draw-string! surf 3 2 "日")
    (test-assert "invariants hold after shifted wide-over-wide" (text-surface-check-invariants! surf))
    (test-equal "shifted wide-over-wide healed both halves"
                "   日     " (caddr (surface->lines surf)))

    ;; Clip boundary prevents tearing wide char at right edge!
    (surface-with-clip! surf 0 3 5 1
      (lambda ()
        (surface-put-cluster! surf 3 4 2 (char->integer #\中))
        (surface-draw-string! surf 6 3 "NOPE")))
    (test-assert "invariants hold after clip-edge wide char" (text-surface-check-invariants! surf))
    (test-equal "wide char at right clip edge became safe space"
                " " (surface-cell-string surf 3 4))
    (test-equal "out-of-clip draw suppressed" " " (surface-cell-string surf 3 6))

    ;; Abnormal unwind restores clip rect (INV-F1).
    (false-if-exception
     (surface-with-clip! surf 2 2 2 2 (lambda () (error "clip boom"))))
    (surface-draw-string! surf 0 4 "OK")
    (test-equal "clip rect restored after unwind" "OK" (substring (list-ref (surface->lines surf) 4) 0 2))

    ;; Box drawing + title + combining mark attachment.
    (surface-clear! surf)
    (surface-draw-box! surf 0 0 10 4 (theme-face %dark-theme 'border) #:kind 'rounded #:title "Hi")
    (surface-draw-string! surf 2 1 "e\u0301ok")
    (test-assert "invariants hold after box & combining mark" (text-surface-check-invariants! surf))
    (test-equal "box top row has rounded corners & title"
                "╭─Hi─────╮" (car (surface->lines surf)))
    (test-equal "combining mark stayed attached to 'e'"
                "e\u0301" (surface-cell-string surf 1 2))))

;;; ============================================================================
;;; Group 4: DEC Mode 2026 Synchronized ANSI Delta Encoder & VT100 Oracle
;;; ============================================================================

(define (make-vt-oracle rows cols)
  ;; Vector layout: #(rows cols row col pending-wrap? cursor-visible? sync-depth grid)
  ;; grid is a vector of (rows * cols) strings ("" denotes wide-char continuation).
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
          (when (> c 0)
            (vector-set! g (+ base (- c 1)) " "))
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
      (when (= eff-w 2)
        (vt-heal-cell! vt r (+ c 1)))
      (let ((idx (+ (* r cols) c)))
        (vector-set! g idx str)
        (when (= eff-w 2)
          (vector-set! g (+ idx 1) "")))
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
           ((>= i len)
            (reverse (cons (or cur 0) acc)))
           ((char=? (string-ref str i) #\;)
            (lp (+ i 1) #f (cons (or cur 0) acc)))
           ((char-numeric? (string-ref str i))
            (let ((d (- (char->integer (string-ref str i)) 48)))
              (lp (+ i 1) (+ (* (or cur 0) 10) d) acc)))
           (else
            (lp (+ i 1) cur acc)))))))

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
         ((and (equal? params '(25)) (char=? final-ch #\h))
          (vt-set-cursor-visible?! vt #t))
         ((and (equal? params '(25)) (char=? final-ch #\l))
          (vt-set-cursor-visible?! vt #f))
         ((and (equal? params '(2026)) (char=? final-ch #\h))
          (vt-set-sync-depth! vt (+ (vt-sync-depth vt) 1)))
         ((and (equal? params '(2026)) (char=? final-ch #\l))
          (vt-set-sync-depth! vt (- (vt-sync-depth vt) 1))))))
     ((string=? interm-str " ")
      #t) ;; DECSCUSR cursor shape (Ps SP q)
     ((= (string-length interm-str) 0)
      (case final-ch
        ((#\H #\f)
         (vt-set-row! vt (max 0 (min (- rows 1) (- (param-or 0 1) 1))))
         (vt-set-col! vt (max 0 (min (- cols 1) (- (param-or 1 1) 1))))
         (vt-set-pending-wrap?! vt #f))
        ((#\G)
         (vt-set-col! vt (max 0 (min (- cols 1) (- (param-or 0 1) 1))))
         (vt-set-pending-wrap?! vt #f))
        ((#\A)
         (vt-set-row! vt (max 0 (- (vt-row vt) (param-or 0 1))))
         (vt-set-pending-wrap?! vt #f))
        ((#\B)
         (vt-set-row! vt (min (- rows 1) (+ (vt-row vt) (param-or 0 1))))
         (vt-set-pending-wrap?! vt #f))
        ((#\C)
         (vt-set-col! vt (min (- cols 1) (+ (vt-col vt) (param-or 0 1))))
         (vt-set-pending-wrap?! vt #f))
        ((#\D)
         (vt-set-col! vt (max 0 (- (vt-col vt) (param-or 0 1))))
         (vt-set-pending-wrap?! vt #f))
        ((#\E)
         (vt-set-row! vt (min (- rows 1) (+ (vt-row vt) (param-or 0 1))))
         (vt-set-col! vt 0)
         (vt-set-pending-wrap?! vt #f))
        ((#\F)
         (vt-set-row! vt (max 0 (- (vt-row vt) (param-or 0 1))))
         (vt-set-col! vt 0)
         (vt-set-pending-wrap?! vt #f))
        ((#\J)
         (let ((mode (if (null? params) 0 (car params))))
           (when (= mode 2)
             (vt-clear-grid! vt))))
        ((#\K)
         (let ((mode (if (null? params) 0 (car params)))
               (r (vt-row vt))
               (c (vt-col vt))
               (g (vt-grid vt)))
           (let ((c0 (cond ((= mode 1) 0) ((= mode 2) 0) (else c)))
                 (c1 (cond ((= mode 1) (min cols (+ c 1))) (else cols))))
             (do ((k c0 (+ k 1))) ((>= k c1))
               (vector-set! g (+ (* r cols) k) " ")))))
        ((#\m) #t)
        (else #t))))))

(define (vt-oracle-feed! vt bv)
  (let ((len (bytevector-length bv)))
    (let lp ((i 0))
      (when (< i len)
        (let ((b (bytevector-u8-ref bv i)))
          (cond
           ((= b 13) ;; CR
            (vt-set-col! vt 0)
            (vt-set-pending-wrap?! vt #f)
            (lp (+ i 1)))
           ((= b 10) ;; LF
            (vt-line-feed! vt)
            (lp (+ i 1)))
           ((and (= b 27) (< (+ i 1) len) (= (bytevector-u8-ref bv (+ i 1)) 91))
            ;; CSI sequence: ESC [ [?] params interm final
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
                                (vt-handle-csi! vt
                                                (list->string (reverse pchars))
                                                priv?
                                                (list->string (reverse ichars))
                                                (integer->char (bytevector-u8-ref bv k)))
                                (lp (+ k 1)))
                              (lp len))))))))
           ((< b #x20)
            (lp (+ i 1)))
           (else
            ;; Contiguous printable UTF-8 cluster run -> exact UAX #29 segmentation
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

(test-group "ansi-dec2026-delta-encoder"
  (let* ((surf (make-text-surface 4 20))
         (enc (make-ansi-encoder #:color-mode 'truecolor #:sync-output? #t))
         (vt (make-vt-oracle 4 20))
         (st-kw (make-style #:fg (color-rgb #x81 #xa1 #xc1) #:attrs ATTR_BOLD))
         (st-err (make-style #:fg (color-rgb #xbf #x61 #x6a) #:attrs ATTR_CURLY_UL)))
    (define (present-and-assert! label . opts)
      (let ((bv (apply ansi-present-surface! enc surf opts)))
        (vt-oracle-feed! vt bv)
        (test-equal (string-append label " sync-depth=0") 0 (vt-sync-depth vt))
        (test-equal (string-append label " grid matches front")
                    (surface->lines surf #:buffer 'front)
                    (vt-oracle->lines vt))
        (test-equal (string-append label " cursor row")
                    (surface-front-cursor-row surf) (vt-row vt))
        (test-equal (string-append label " cursor col")
                    (surface-front-cursor-col surf) (vt-col vt))
        (test-equal (string-append label " cursor visible?")
                    (surface-front-cursor-visible? surf) (vt-cursor-visible? vt))
        bv))

    (surface-draw-string! surf 0 0 "hello" st-kw)
    (surface-draw-string! surf 0 2 "world" st-err)
    (surface-set-cursor! surf 0 5 #:visible? #t #:shape 'bar)
    ;; 1. Initial full frame
    (let ((f1 (present-and-assert! "f1")))
      (test-assert "full frame starts with DEC 2026 begin"
                   (bv-contains? f1 (string->utf8 "\x1b[?2026h")))
      (test-assert "full frame ends with DEC 2026 end"
                   (bv-contains? f1 (string->utf8 "\x1b[?2026l")))
      (test-assert "full frame contains TrueColor RGB SGR"
                   (bv-contains? f1 (string->utf8 "38;2;129;161;193")))
      (test-assert "full frame contains curly underline 4:3"
                   (bv-contains? f1 (string->utf8 "4:3")))
      (test-assert "full frame contains bar cursor shape"
                   (bv-contains? f1 (string->utf8 "\x1b[6 q"))))
    ;; 2. Unchanged frame MUST emit exact 0 bytes!
    (test-equal "clean frame emits exact 0 bytes" #vu8() (ansi-present-surface! enc surf))
    ;; 3. Single-char delta emits tiny update without full clear (\x1b[2J)!
    (surface-draw-string! surf 1 0 "E" st-kw)
    (let ((f2 (present-and-assert! "f2")))
      (test-assert "incremental frame > 0 bytes" (> (bytevector-length f2) 0))
      (test-assert "incremental frame does NOT contain full clear 2J"
                   (not (bv-contains? f2 (string->utf8 "\x1b[2J"))))
      (test-assert "incremental frame contains updated glyph"
                   (bv-contains? f2 (string->utf8 "E"))))
    ;; 4. Cursor-doubling regression: cursor on row 3, incremental edits starting at col 0
    ;;    on rows 0, 1, 2, 3, plus right-edge & bottom-right cell (3, 19).
    (surface-draw-string! surf 0 3 "cursor line 3456789Z")
    (surface-set-cursor! surf 3 5 #:visible? #t #:shape 'bar)
    (present-and-assert! "f-cursor-row3")
    (surface-draw-string! surf 0 0 "ROW-0-START-AT-COL-0")
    (surface-draw-string! surf 0 1 "ROW-1-START-AT-COL-0")
    (surface-draw-string! surf 0 2 "ROW-2-START-AT-COL-0")
    (surface-set-cursor! surf 2 10 #:visible? #t #:shape 'block)
    (present-and-assert! "f-inc-rows-0-1-2")
    (surface-draw-string! surf 0 3 "ROW-3-END-CELL-TEST!")
    (surface-set-cursor! surf 3 19 #:visible? #t #:shape 'bar)
    (present-and-assert! "f-bottom-right")
    ;; 5. Cursor-only move & blink visibility toggle (no cell diffs)
    (surface-set-cursor! surf 1 4 #:visible? #t #:shape 'bar)
    (present-and-assert! "f-cursor-only-move")
    (surface-set-cursor! surf 1 4 #:visible? #f #:shape 'bar)
    (present-and-assert! "f-blink-hide")
    (surface-set-cursor! surf 1 4 #:visible? #t #:shape 'bar)
    (present-and-assert! "f-blink-show")
    ;; 6. Same-index multi-codepoint cluster replacement MUST trigger diff!
    (surface-clear! surf)
    (surface-draw-string! surf 0 0 "👨\u200d👩\u200d👧")
    (present-and-assert! "f-zwj-family")
    (surface-clear! surf)
    (surface-draw-string! surf 0 0 "🇺🇸")
    (let ((f3 (present-and-assert! "f-flag")))
      (test-assert "multi-codepoint cluster swap emitted flag bytes"
                   (bv-contains? f3 (string->utf8 "🇺🇸"))))
    ;; 7. Wide CJK incremental overwrite healing
    (surface-draw-string! surf 0 1 "中文测试")
    (present-and-assert! "f-cjk")
    (surface-draw-string! surf 1 1 "X")
    (surface-set-cursor! surf 1 2 #:visible? #t #:shape 'bar)
    (present-and-assert! "f-cjk-heal")
    ;; 8. NO_COLOR mode emits zero 38;/48; color codes!
    (set-ansi-encoder-color-mode! enc 'no-color)
    (let ((f4 (present-and-assert! "f-nocolor" #:full? #t)))
      (test-assert "no-color emits zero 38; color escapes"
                   (not (bv-contains? f4 (string->utf8 "38;"))))
      (test-assert "no-color emits zero 48; color escapes"
                   (not (bv-contains? f4 (string->utf8 "48;")))))))

;;; ============================================================================
;;; Group 5: Streaming Terminal Input Parser & Seeded ddmin Chunk Fuzz
;;; ============================================================================

(define (event->sexp ev)
  (cond
   ((key-event? ev)        (list 'key (key-event-key ev) (key-event-mods ev) (key-event-kind ev)))
   ((paste-event? ev)      (list 'paste (paste-event-text ev)))
   ((mouse-event? ev)      (list 'mouse (mouse-event-kind ev) (mouse-event-button ev)
                                 (mouse-event-row ev) (mouse-event-col ev) (mouse-event-mods ev)))
   ((focus-event? ev)      (list 'focus (focus-event-focused? ev)))
   ((capability-event? ev) (list 'cap (capability-event-kind ev) (capability-event-value ev)))
   (else                   (list 'unknown ev))))

(define (feed-chunked bv chunk-sizes)
  (let ((p (make-tty-input-parser))
        (len (bytevector-length bv))
        (pos 0)
        (ci 0)
        (evs '()))
    (let loop ()
      (when (< pos len)
        (let* ((csz (list-ref chunk-sizes (modulo ci (length chunk-sizes))))
               (take-n (min csz (- len pos))))
          (set! evs (append evs (tty-input-feed! p bv pos take-n)))
          (set! pos (+ pos take-n))
          (set! ci (+ ci 1))
          (loop))))
    (set! evs (append evs (tty-input-flush-timeout! p)))
    (map event->sexp evs)))

(test-group "tty-streaming-input-parser-and-ddmin-fuzz"
  ;; Unit tests across all protocol families
  (let ((p (make-tty-input-parser)))
    (test-equal "Kitty CSI-u Ctrl+Shift+A release"
                '((key #\a 5 release))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[97;6:3u"))))
    (test-equal "xterm modified arrow key"
                '((key up 6 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[1;7A"))))
    (test-equal "SS3 F1 key"
                '((key f1 0 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1bOP"))))
    (test-equal "Alt+UTF-8 character"
                '((key #\λ 2 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1bλ"))))
    (test-equal "SGR 1006 mouse press & wheel"
                '((mouse press left 4 9 0) (mouse wheel-up none 4 9 0))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[<0;10;5M\x1b[<64;10;5M"))))
    (test-equal "bracketed paste with fake embedded ESC prefix"
                '((paste "a\x1b[200x\x1b[20b"))
                (map event->sexp
                     (tty-input-feed! p (string->utf8 "\x1b[200~a\x1b[200x\x1b[20b\x1b[201~"))))
    (test-equal "focus in & out"
                '((focus #t) (focus #f))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[I\x1b[O"))))
    (test-equal "DA1, DECRPM, Kitty flags, XTVERSION replies"
                '((cap da1 (62 22))
                  (cap decrpm (2026 . 2))
                  (cap kitty-kbd 1)
                  (cap xtversion "kitty(0.35.0)"))
                (map event->sexp
                     (tty-input-feed! p (string->utf8
                                         "\x1b[?62;22c\x1b[?2026;2$y\x1b[?1u\x1bP>|kitty(0.35.0)\x1b\\"))))
    ;; Lone ESC timeout disambiguation
    (test-equal "lone ESC held pending" '() (tty-input-feed! p #vu8(27)))
    (test-assert "pending-escape? true" (tty-input-pending-escape? p))
    (test-equal "timeout flushes escape key"
                '((key escape 0 press))
                (map event->sexp (tty-input-flush-timeout! p))))

  ;; Seeded ddmin fuzz: random token streams split across arbitrary 1..13-byte chunks MUST parse identically!
  (let ((vocab (vector (cons "\x1b[97;5u"           '(key #\a 4 press))
                       (cons "λ"                    '(key #\λ 0 press))
                       (cons "中"                   '(key #\中 0 press))
                       (cons "\x1b[1;2C"            '(key right 1 press))
                       (cons "\x1b[200~hi\x1b[20x\x1b[201~" '(paste "hi\x1b[20x"))
                       (cons "\x1b[<0;3;4M"         '(mouse press left 3 2 0))
                       (cons "\x1b[I"               '(focus #t))
                       (cons "\x1b[?2026;2$y"       '(cap decrpm (2026 . 2)))
                       (cons "\x1bOP"               '(key f1 0 press))
                       (cons "\x1b[27u"             '(key escape 0 press)))))
    (call-with-seed-iterations
     "tty-input-chunk-fuzz"
     (lambda (seed _iter)
       (let* ((rng (make-prng seed))
              (n-tokens (test-operations 60))
              (tokens (let lp ((i 0) (acc '()))
                        (if (>= i n-tokens)
                            (reverse acc)
                            (lp (+ i 1) (cons (rng (vector-length vocab)) acc)))))
              (check-tokens
               (lambda (toks)
                 (let* ((wire-str (apply string-append
                                         (map (lambda (ti) (car (vector-ref vocab ti))) toks)))
                        (wire-bv (string->utf8 wire-str))
                        (expected (map (lambda (ti) (cdr (vector-ref vocab ti))) toks))
                        (got-1b (feed-chunked wire-bv '(1)))
                        (got-rand (feed-chunked wire-bv '(1 2 3 5 7 13 2 1))))
                   (and (equal? got-1b expected)
                        (equal? got-rand expected))))))
         (let ((ok? (check-tokens tokens)))
           (unless ok?
             (let ((shrunk (shrink-failing-ops tokens (lambda (cand) (not (check-tokens cand))))))
               (report-shrunk-ops! "tty-input-chunk-fuzz" seed (length tokens) shrunk)))
           (test-assert "streaming input parser identical across 1-byte and random chunks" ok?)))))))

;;; ============================================================================
;;; Group 6: M0.5 (guixmacs inspect) Describer Integration
;;; ============================================================================

(test-group "m2c1-inspector-describers"
  (let ((img (make-live-image))
        (surf (make-text-surface 2 8))
        (enc (make-ansi-encoder))
        (parser (make-tty-input-parser)))
    (surface-draw-string! surf 0 0 "hi")
    (test-equal "describe <ui-theme> kind" 'ui-theme (description-kind (describe img %dark-theme)))
    (test-equal "describe <text-surface> kind" 'text-surface (description-kind (describe img surf)))
    (test-equal "describe <ansi-encoder> kind" 'ansi-encoder (description-kind (describe img enc)))
    (test-equal "describe <tty-input-parser> kind" 'tty-input-parser (description-kind (describe img parser)))
    (let* ((sd (describe img surf))
           (sid (object-ref-id (description-object-ref sd)))
           (lines-desc (result-unwrap! (inspect-slot img sid 'lines))))
      (test-equal "inspect-slot lines drills into <text-surface>"
                  'pair (description-kind lines-desc)))
    (let* ((pd (describe img parser))
           (pid (object-ref-id (description-object-ref pd)))
           (st-desc (result-unwrap! (inspect-slot img pid 'state))))
      (test-equal "inspect-slot state drills into <tty-input-parser>"
                  'symbol (description-kind st-desc)))))

;;; ============================================================================
;;; Group 7: M2C-1 Adversarial Critical Regressions (F-01..F-04)
;;; ============================================================================

(define (assert-raises-assertion? thunk)
  (with-exception-handler
    (lambda (ex) (assertion-failure? ex))
    (lambda () (thunk) #f)
    #:unwind? #t))

(test-group "m2c1-adversarial-critical-regressions"
  ;; F-01: Recycled-FD file integrity (closing raw FD via gm-fd-close! disarms emergency restore)
  (let* ((tmpf (format #f "/tmp/guixmacs-f01-recycled-~a.bin" (getpid)))
         (pid (primitive-fork)))
    (if (= pid 0)
        (let* ((res (pty-spawn (list "/bin/sh" "-c" "sleep 1") #:rows 24 #:cols 80))
               (pty (result-unwrap! res))
               (sname (gm-tty-ptsname (pty-fd pty)))
               (sfd (gm-tty-open sname)))
          (gm-tty-enter-raw! sfd)
          (gm-fd-close! sfd)
          (let ((port (open-file tmpf "w")))
            (display "USER_DATA" port)
            (force-output port)
            (exit 0)))
        (begin
          (waitpid pid)
          (let ((data (call-with-input-file tmpf
                        (lambda (p)
                          (let lp ((acc '()))
                            (let ((ch (read-char p)))
                              (if (eof-object? ch)
                                  (list->string (reverse acc))
                                  (lp (cons ch acc)))))))))
            (false-if-exception (delete-file tmpf))
            (test-equal "F-01 recycled FD file untouched by atexit restore"
                        "USER_DATA" data)))))

  ;; F-01: primitive-fork child exit(0) must NOT restore parent TTY or emit ?1049l
  (let ((res (pty-spawn (list "/bin/sh" "-c" "sleep 2") #:rows 24 #:cols 80)))
    (test-assert "F-01 pty-spawn for fork isolation test" (ok? res))
    (when (ok? res)
      (let* ((pty (result-unwrap! res))
             (mfd (pty-fd pty))
             (sname (gm-tty-ptsname mfd))
             (sfd (gm-tty-open sname)))
        (when (and (integer? sfd) (>= sfd 0))
          (gm-tty-enter-raw! sfd)
          (let ((pid (primitive-fork)))
            (if (= pid 0)
                (exit 0)
                (waitpid pid)))
          (test-assert "F-01 parent slave PTY stays raw after child exit(0)"
                       (gm-tty-termios-raw? sfd))
          (let* ((buf (make-bytevector 256 0))
                 (n (gm-tty-read! mfd buf)))
            (test-assert "F-01 no ?1049l emitted on master PTY after child exit(0)"
                         (not (and (integer? n) (> n 0)
                                   (let ((sub (make-bytevector n)))
                                     (bytevector-copy! buf 0 sub 0 n)
                                     (bv-contains? sub (string->utf8 "\x1b[?1049l")))))))
          ;; F-01: failed gm-tty-leave-raw! keeps emergency restore armed
          (test-equal "F-01 gm-tty-leave-raw! rejects bad fd"
                      (- GM_EBADF) (gm-tty-leave-raw! -1))
          (test-assert "F-01 slave PTY remains raw after failed leave-raw!"
                       (gm-tty-termios-raw? sfd))
          (test-equal "F-01 parent gm-tty-leave-raw! restores canonical mode"
                      0 (gm-tty-leave-raw! sfd))
          (test-assert "F-01 parent slave PTY non-raw after leave-raw!"
                       (not (gm-tty-termios-raw? sfd)))
          (gm-fd-close! sfd))
        (pty-kill! pty 15)
        (let lp ((tries 0))
          (when (< tries 50)
            (let ((st (pty-waitpid-now pty)))
              (when (or (not (pty-status? st)) (eq? (pty-status-state st) 'running))
                (usleep 10000)
                (lp (+ tries 1))))))
        (pty-close! pty))))

  ;; F-02: C0 / DEL / 8-bit C1 sanitization & boundary validation
  (let ((surf (make-text-surface 2 12))
        (enc (make-ansi-encoder #:sync-output? #f)))
    (surface-draw-string! surf 0 0 "A\u009b31mB")
    (test-assert "F-02 invariants hold after C1 CSI input" (text-surface-check-invariants! surf))
    (test-equal "F-02 cell 0 holds only 'A' (no C1 combining injection)"
                '(65) (bytevector->u8-list (surface-grid-cell-bytes (surface-back surf) 0)))
    (test-equal "F-02 C1 CSI rendered as safe space"
                "A 31mB      " (car (surface->lines surf)))
    (let ((wire (ansi-present-surface! enc surf)))
      (test-assert "F-02 ANSI output contains zero 0x9b bytes"
                   (not (bv-contains? wire #vu8(#x9b)))))

    (surface-clear! surf)
    (surface-draw-string! surf 0 0 "a\tb\nc\x1bX\x7fY")
    (test-assert "F-02 invariants hold after C0/ESC/DEL input" (text-surface-check-invariants! surf))
    (test-equal "F-02 C0/ESC/DEL sanitized to safe spaces"
                "a b c X Y   " (car (surface->lines surf)))
    (let ((wire (ansi-present-surface! enc surf)))
      (test-assert "F-02 ANSI output contains zero raw TAB/LF/DEL bytes"
                   (and (not (bv-contains? wire #vu8(9)))
                        (not (bv-contains? wire #vu8(10)))
                        (not (bv-contains? wire #vu8(127))))))

    (surface-clear! surf)
    (surface-draw-utf8! surf 0 0 #vu8(#xff #xcc #x81 65))
    (test-assert "F-02 invariants hold after invalid UTF-8 + combining mark"
                 (text-surface-check-invariants! surf))
    (test-assert "F-02 surface->lines does not crash on lossy UTF-8 cluster"
                 (string? (car (surface->lines surf))))
    (test-assert "F-02 ansi-present-surface! handles sanitized lossy cluster"
                 (bytevector? (ansi-present-surface! enc surf)))

    (test-assert "F-02 surface-put-cluster! rejects raw ESC"
                 (assert-raises-assertion? (lambda () (surface-put-cluster! surf 0 0 1 #x1b))))
    (test-assert "F-02 surface-put-cluster! rejects C1 0x9b"
                 (assert-raises-assertion? (lambda () (surface-put-cluster! surf 0 0 1 #x9b))))
    (test-assert "F-02 surface-put-cluster! rejects surrogate 0xd800"
                 (assert-raises-assertion? (lambda () (surface-put-cluster! surf 0 0 1 #xd800))))
    (test-assert "F-02 surface-put-cluster! rejects %cell-wide-cont"
                 (assert-raises-assertion? (lambda () (surface-put-cluster! surf 0 0 1 #x7fffffff))))
    (test-assert "F-02 surface-put-cluster! rejects raw cluster-bit id"
                 (assert-raises-assertion? (lambda () (surface-put-cluster! surf 0 0 1 #x80000005))))
    (test-assert "F-02 surface-put-cluster! rejects control byte in cluster bv"
                 (assert-raises-assertion? (lambda () (surface-put-cluster! surf 0 0 1 #vu8(65 27)))))
    (test-assert "F-02 surface-put-cluster! rejects negative style"
                 (assert-raises-assertion? (lambda () (surface-put-cluster! surf 0 0 1 65 -1))))
    (test-assert "F-02 surface-fill-rect! rejects newline"
                 (assert-raises-assertion? (lambda () (surface-fill-rect! surf 0 0 2 1 #\newline))))
    (test-assert "F-02 surface-fill-rect! rejects width-2 glyph"
                 (assert-raises-assertion? (lambda () (surface-fill-rect! surf 0 0 2 1 #\中)))))

  ;; F-03: Zero-width clip safety (no OOB crash at right edge, no clobber mid-row)
  (let ((surf (make-text-surface 1 10)))
    (test-equal "F-03 zero-width clip at right edge returns 0 without crashing"
                0
                (surface-with-clip! surf 10 0 0 1
                  (lambda () (surface-draw-string! surf 9 0 "中"))))
    (surface-draw-string! surf 0 0 "0123456789")
    (test-equal "F-03 zero-width clip mid-row returns 0"
                0
                (surface-with-clip! surf 5 0 0 1
                  (lambda () (surface-draw-string! surf 4 0 "中"))))
    (test-equal "F-03 zero-width clip mid-row preserves all 10 cells"
                "0123456789" (car (surface->lines surf)))
    (test-assert "F-03 invariants hold after zero-width clips"
                 (text-surface-check-invariants! surf)))

  ;; F-04: Generalized multi-column clusters (width=3 & width=4 Devanagari)
  (let ((surf (make-text-surface 3 6))
        (enc (make-ansi-encoder #:sync-output? #f)))
    ;; width=3 cluster "क्ष्म" at col 0
    (surface-draw-string! surf 0 0 "\u0915\u094d\u0937\u094d\u092e!")
    (test-assert "F-04 invariants hold for width=3 Devanagari" (text-surface-check-invariants! surf))
    (test-equal "F-04 width=3 cell widths = (3 0 0 1 1 1)"
                '(3 0 0 1 1 1)
                (map (lambda (c) (surface-cell-width surf 0 c)) '(0 1 2 3 4 5)))
    (test-equal "F-04 width=3 renders cleanly with trailing '!'"
                "\u0915\u094d\u0937\u094d\u092e!  " (car (surface->lines surf)))

    ;; width=4 cluster "क्ष्मा" at col 0 of row 1
    (surface-draw-string! surf 0 1 "\u0915\u094d\u0937\u094d\u092e\u093eZ")
    (test-assert "F-04 invariants hold for width=4 Devanagari" (text-surface-check-invariants! surf))
    (test-equal "F-04 width=4 cell widths = (4 0 0 0 1 1)"
                '(4 0 0 0 1 1)
                (map (lambda (c) (surface-cell-width surf 1 c)) '(0 1 2 3 4 5)))
    (test-equal "F-04 width=4 renders cleanly with trailing 'Z'"
                "\u0915\u094d\u0937\u094d\u092e\u093eZ " (cadr (surface->lines surf)))

    ;; Right-edge clip prevention: width=3 cluster at col 4 of 6-col row stops cleanly
    (let ((drawn (surface-draw-string! surf 4 2 "\u0915\u094d\u0937\u094d\u092e")))
      (test-equal "F-04 width=3 cluster rejected at right edge (0 cols drawn)" 0 drawn)
      (test-assert "F-04 invariants hold after right-edge clip" (text-surface-check-invariants! surf)))

    ;; Present full frame, then overwrite middle continuation cell -> heals ALL 3/4 cells!
    (ansi-present-surface! enc surf #:full? #t)
    (surface-draw-string! surf 1 0 "X")
    (test-assert "F-04 invariants hold after mid-cluster overwrite (w=3)"
                 (text-surface-check-invariants! surf))
    (test-equal "F-04 mid-cluster overwrite healed all 3 cells (w=3)"
                " X !  " (car (surface->lines surf)))
    (surface-draw-string! surf 2 1 "Y")
    (test-assert "F-04 invariants hold after mid-cluster overwrite (w=4)"
                 (text-surface-check-invariants! surf))
    (test-equal "F-04 mid-cluster overwrite healed all 4 cells (w=4)"
                "  Y Z " (cadr (surface->lines surf)))
    (let ((delta (ansi-present-surface! enc surf)))
      (test-assert "F-04 incremental delta emitted after multi-col healing"
                   (and (> (bytevector-length delta) 0)
                        (bv-contains? delta (string->utf8 "X"))
                        (bv-contains? delta (string->utf8 "Y")))))))

;;; ============================================================================
;;; Group 8: M2C-1 Adversarial High Regressions (F-05..F-09)
;;; ============================================================================

(test-group "m2c1-adversarial-high-regressions"
  ;; F-05: Same-cell cluster reuse & bounded compaction across partial redraws
  (let ((surf (make-text-surface 2 8))
        (enc (make-ansi-encoder #:sync-output? #f)))
    (do ((i 0 (+ i 1))) ((>= i 200))
      (surface-draw-string! surf 0 0 "e\u0301")
      (ansi-present-surface! enc surf))
    (test-equal "F-05 200 identical partial redraws reuse single cluster slot"
                1 (sg-cluster-count (surface-back surf)))
    (test-equal "F-05 front cluster count stays 1"
                1 (sg-cluster-count (surface-front surf)))
    ;; 300 distinct combining clusters overwriting (0, 0) must trigger compaction!
    (do ((i 0 (+ i 1))) ((>= i 300))
      (let* ((base (integer->char (+ 65 (modulo i 26))))
             (mark (integer->char (+ #x0300 (modulo i 64))))
             (s (string base mark)))
        (surface-draw-string! surf 0 0 s)))
    (ansi-present-surface! enc surf)
    (test-assert "F-05 sg-cluster-count stays bounded after 300 distinct overwrites"
                 (<= (sg-cluster-count (surface-back surf)) 64))
    (test-assert "F-05 invariants hold after cluster compaction"
                 (text-surface-check-invariants! surf)))

  ;; F-06: UTF-8 carry isolation across C0/ESC/CSI & interrupted esc-utf8
  (let ((p (make-tty-input-parser)))
    (let* ((e1 (tty-input-feed! p #vu8(#xc3)))
           (e2 (tty-input-feed! p (string->utf8 "\x1b[A")))
           (e3 (tty-input-feed! p #vu8(#xa9))))
      (test-equal "F-06 UTF-8 carry flushed before CSI (no cross-arrow fusion)"
                  (list (list 'key (integer->char #xfffd) 0 'press)
                        '(key up 0 press)
                        (list 'key (integer->char #xfffd) 0 'press))
                  (map event->sexp (append e1 e2 e3)))))
  (let ((p (make-tty-input-parser)))
    (test-equal "F-06 esc-utf8 interrupted by CSI up parses Alt+U+FFFD then up"
                (list (list 'key (integer->char #xfffd) 2 'press)
                      '(key up 0 press))
                (map event->sexp (tty-input-feed! p #vu8(27 #xe2 27 91 65)))))

  ;; F-07: Kitty PUA, Shift+Tab parity, Linux console F1..F5, modifyOtherKeys, C-j/C-h
  (let ((p (make-tty-input-parser)))
    (test-equal "F-07 Kitty KP_ENTER -> 'enter"
                '((key enter 0 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[57414u"))))
    (test-equal "F-07 Kitty Caps_Lock & unknown PUA dropped (0 text leak)"
                '()
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[57358u\x1b[60000u"))))
    (test-equal "F-07 Kitty F13 -> 'f13"
                '((key f13 0 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[57376u"))))
    (test-equal "F-07 Shift+Tab parity between legacy CSI Z and Kitty CSI 9;2u"
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[9;2u")))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[Z"))))
    (test-equal "F-07 Linux console F1..F5 (CSI [ A..E)"
                '((key f1 0 press) (key f5 0 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[[A\x1b[[E"))))
    (test-equal "F-07 xterm modifyOtherKeys Ctrl+Enter & Ctrl+Shift+A"
                '((key enter 4 press) (key #\a 5 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b[27;5;13~\x1b[27;6;65~"))))
    (test-equal "F-07 raw C-h (0x08) and C-j (0x0a) preserved"
                '((key #\h 4 press) (key #\j 4 press))
                (map event->sexp (tty-input-feed! p #vu8(8 10)))))

  ;; F-08: Aborted DCS/OSC re-dispatch, overflow recovery, bounded paste, timeout flush
  (let ((p (make-tty-input-parser #:max-paste-bytes 16)))
    (test-equal "F-08 aborted DCS followed by CSI up emits up"
                '((key up 0 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1bPfoo\x1b[A"))))
    (test-equal "F-08 aborted OSC followed by CSI up emits up"
                '((key up 0 press))
                (map event->sexp (tty-input-feed! p (string->utf8 "\x1b]0;title\x1b[A"))))
    ;; >256-byte unterminated DCS recovers cleanly to ground
    (let ((huge-dcs (string-append "\x1bP" (make-string 300 #\x) "Z")))
      (let ((evs (map event->sexp (tty-input-feed! p (string->utf8 huge-dcs)))))
        (test-equal "F-08 unterminated >256B DCS recovers to ground" 'ground (tty-input-parser-state p))
        (test-assert "F-08 trailing byte after DCS abort delivered" (equal? (car (reverse evs)) '(key #\Z 0 press)))))
    ;; >4096-byte unterminated OSC recovers cleanly to ground
    (let ((huge-osc (string-append "\x1b]" (make-string 4100 #\y) "Q")))
      (let ((evs (map event->sexp (tty-input-feed! p (string->utf8 huge-osc)))))
        (test-equal "F-08 unterminated >4096B OSC recovers to ground" 'ground (tty-input-parser-state p))
        (test-assert "F-08 trailing byte after OSC abort delivered" (equal? (car (reverse evs)) '(key #\Q 0 press)))))
    ;; Bounded paste drops excess payload bytes without leaking them to ground
    (let ((evs (map event->sexp
                    (tty-input-feed! p (string->utf8 "\x1b[200~0123456789abcdefghijklmnopqrstuvwxyz\x1b[201~!")))))
      (test-equal "F-08 paste capped at max-paste-bytes & excess swallowed cleanly"
                  '((paste "0123456789abcdef") (key #\! 0 press))
                  evs))
    ;; Timeout flushes incomplete CSI and unterminated paste
    (tty-input-feed! p (string->utf8 "\x1b[1;5"))
    (test-equal "F-08 timeout aborts incomplete CSI to ground"
                '() (tty-input-flush-timeout! p))
    (test-equal "F-08 state is ground after CSI timeout" 'ground (tty-input-parser-state p))
    (tty-input-feed! p (string->utf8 "\x1b[200~hi"))
    (test-equal "F-08 timeout flushes unterminated paste"
                '((paste "hi"))
                (map event->sexp (tty-input-flush-timeout! p))))

  ;; F-09: SGR UNDERLINE|CURLY_UL -> CURLY_UL, CURLY_UL -> UNDERLINE, & color-mode repaint
  (let* ((surf (make-text-surface 1 6))
         (enc (make-ansi-encoder #:color-mode 'truecolor #:sync-output? #f))
         (st-both (make-style #:fg (color-ansi16 1) #:attrs (logior ATTR_UNDERLINE ATTR_CURLY_UL)))
         (st-curly (make-style #:fg (color-ansi16 1) #:attrs ATTR_CURLY_UL))
         (st-plain (make-style #:fg (color-ansi16 1) #:attrs ATTR_UNDERLINE)))
    (surface-draw-string! surf 0 0 "A" st-both)
    (surface-draw-string! surf 1 0 "B" st-curly)
    (surface-draw-string! surf 2 0 "C" st-plain)
    (let ((s (utf8->string (ansi-present-surface! enc surf))))
      (test-assert "F-09 UNDERLINE|CURLY_UL -> CURLY_UL keeps curly (no bare 24m before B)"
                   (not (str-contains? s "A\x1b[24mB")))
      (test-assert "F-09 CURLY_UL -> UNDERLINE emits 24;4"
                   (str-contains? s "24;4")))
    ;; set-ansi-encoder-color-mode! validation + automatic full repaint
    (test-assert "F-09 set-ansi-encoder-color-mode! rejects invalid mode"
                 (assert-raises-assertion? (lambda () (set-ansi-encoder-color-mode! enc 'bogus))))
    (surface-clear! surf)
    (surface-draw-string! surf 0 0 "Hi" (make-style #:fg (color-rgb 255 0 0)))
    (ansi-present-surface! enc surf)
    (set-ansi-encoder-color-mode! enc 'no-color)
    (let ((repainted (ansi-present-surface! enc surf)))
      (test-assert "F-09 changing color-mode promotes incremental present to full repaint"
                   (> (bytevector-length repainted) 0))
      (test-assert "F-09 repainted no-color frame strips 38; RGB escapes"
                   (not (bv-contains? repainted (string->utf8 "38;")))))))

(finish-test-suite! "guixmacs-tty-protocol")
