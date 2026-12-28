;;; guixmacs --- M2D End-to-End TTY Frame & Single-Keystroke Latency Gate Benchmark
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Verifies M2D performance exit gates on both Guile 3.0.11 (BDW-GC) and Guile 4.0 (Whippet):
;;;   - 10,000-line syntax-highlighted Scheme & C buffers (mid-buffer at line ~5,000)
;;;   - Workloads:
;;;       [1] Headless 80x24 single-pane 10k Scheme (keystroke edit + 3-phase frame + DEC 2026)
;;;       [2] Headless 200x60 split-pane 10k Scheme + 10k C (keystroke edit + 3-phase frame)
;;;       [3] Real-PTY -nw <tty-session> 80x24 single-pane 10k Scheme (full E2E + syntax fiber)
;;;       [4] Real-PTY -nw <tty-session> 200x60 split-pane 10k Scheme + 10k C (full E2E + syntax fiber)
;;;   - Hard exit gates:
;;;       * Every workload: median < 1.0 ms (GUIXMACS_TTY_MEDIAN_BUDGET_MS)
;;;       * Every workload: p95    < 2.0 ms (GUIXMACS_TTY_P95_BUDGET_MS)
;;;       * Compiled 10,000-frame clean idle allocation on 200x60 split-pane: delta = 0 B

(use-modules (srfi srfi-1)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 format)
             (system base compile)
             (system vm program)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs env)
             (guixmacs util)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs buffer)
             (guixmacs ui design)
             (guixmacs tty input)
             (guixmacs ui modifier)
             (guixmacs ui layout)
             (guixmacs ui foundation)
             (guixmacs ui editor-surface)
             (guixmacs applier headless)
             (guixmacs kernel pty)
             (guixmacs applier tty)
             (fibers)
             ((fibers operations)
              #:select (choice-operation wrap-operation perform-operation))
             ((fibers timers)
              #:select ((sleep-operation . fibers-sleep-operation))))

;;; ============================================================================
;;; Configuration & Statistics Helpers
;;; ============================================================================

(define (env-real name default)
  (let ((s (getenv name)))
    (if (and s (> (string-length s) 0))
        (let ((v (string->number s)))
          (if (and v (real? v)) (exact->inexact v) default))
        default)))

(define (env-pos-int name default)
  (let ((s (getenv name)))
    (if (and s (> (string-length s) 0))
        (let ((v (string->number s)))
          (if (and v (integer? v) (exact? v) (> v 0)) v default))
        default)))

(define %median-budget-ms (env-real "GUIXMACS_TTY_MEDIAN_BUDGET_MS" 1.0))
(define %p95-budget-ms    (env-real "GUIXMACS_TTY_P95_BUDGET_MS"    2.0))
(define %warmup-iters     (env-pos-int "GUIXMACS_TTY_BENCH_WARMUP"  30))
(define %measure-iters    (env-pos-int "GUIXMACS_TTY_BENCH_ITERS"   200))

(define (percentile sorted p)
  (let ((n (length sorted)))
    (list-ref sorted (min (- n 1) (quotient (* n p) 100)))))

(define (summarize-ms samples)
  (let ((s (sort (list-copy samples) <)))
    (values (car s)
            (percentile s 50)
            (percentile s 95)
            (last s))))

(define %sync-end-bv #vu8(27 91 63 50 48 50 54 108)) ;; "\x1b[?2026l"

(define (bv-contains-sync-end? bv)
  ;; Zero-allocation bytevector scan for "\x1b[?2026l" (8 bytes).
  (let ((n (bytevector-length bv)))
    (if (< n 8)
        #f
        (let lp ((i 0))
          (cond
           ((> (+ i 8) n) #f)
           ((and (= (bytevector-u8-ref bv i)       27)
                 (= (bytevector-u8-ref bv (+ i 1)) 91)
                 (= (bytevector-u8-ref bv (+ i 2)) 63)
                 (= (bytevector-u8-ref bv (+ i 3)) 50)
                 (= (bytevector-u8-ref bv (+ i 4)) 48)
                 (= (bytevector-u8-ref bv (+ i 5)) 50)
                 (= (bytevector-u8-ref bv (+ i 6)) 54)
                 (= (bytevector-u8-ref bv (+ i 7)) 108))
            #t)
           (else (lp (+ i 1))))))))

(define (compiled-proc? proc suffix)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file)
                     (string-suffix? suffix file)))))))

;;; ============================================================================
;;; 10,000-Line Syntax-Highlighted Scheme & C Buffers
;;; ============================================================================

(format #t "=== guixmacs M2D TTY Frame Latency Benchmark (~a, Guile ~a) ===~%"
        (gc-backend) (effective-version))

(define %scheme-lang
  (let ((r (ts-load-language 'scheme)))
    (unless (ok? r)
      (format (current-error-port) "bench-tty: failed to load Tree-sitter scheme grammar: ~s~%" r)
      (exit 1))
    (ok-value r)))

(define %c-lang
  (let ((r (ts-load-language 'c)))
    (unless (ok? r)
      (format (current-error-port) "bench-tty: failed to load Tree-sitter c grammar: ~s~%" r)
      (exit 1))
    (ok-value r)))

(define %scheme-10k-text
  (string-join
   (map (lambda (i)
          (format #f "(define (compute-~4,'0d x y) ;; step ~a\n  (if (> x 0) (+ x y 42) \"fallback\"))" i i))
        (iota 5000))
   "\n"))

(define %c-10k-text
  (string-join
   (map (lambda (i)
          (format #f "static int kernel_fn_~4,'0d(int a, const char *s) { /* row ~a */\n  return (a > 0) ? (a + 42) : 0;\n}" i i))
        (iota 3334))
   "\n"))

(define (make-10k-workspace)
  (let* ((buf-scm (make-buffer %scheme-10k-text #:name "editor-10k.scm" #:language %scheme-lang))
         (buf-c   (make-buffer %c-10k-text      #:name "kernel-10k.c"   #:language %c-lang)))
    (buffer-reparse-now! buf-scm)
    (buffer-reparse-now! buf-c)
    (let* ((evs-scm (make-editor-view-state buf-scm #:gutter-mode 'absolute))
           (evs-c   (make-editor-view-state buf-c   #:gutter-mode 'absolute))
           (r-scm (buffer-snapshot-rope (buffer-snapshot buf-scm)))
           (r-c   (buffer-snapshot-rope (buffer-snapshot buf-c))))
      (editor-view-set-scroll! evs-scm 4990)
      (editor-view-set-scroll! evs-c   4990)
      (editor-view-set-point! evs-scm (rope-point->byte r-scm 5000 12))
      (editor-view-set-point! evs-c   (rope-point->byte r-c   5000 16))
      (values buf-scm buf-c evs-scm evs-c))))

(define (make-single-pane-thunk evs-scm on-key)
  (lambda ()
    (Column
     #:modifier (fill-max-size)
     #:content
     (lambda ()
       (EditorSurface evs-scm
                      #:modifier (modifier (weight 1) (fill-max-width))
                      #:focus-id 'ed-scm
                      #:on-key-event on-key)
       (Text " editor-10k.scm  [Scheme]  L5001  UTF-8"
             #:modifier (modifier (fill-max-width) (height 1))
             #:style 'status-bar-active)))))

(define (make-split-pane-thunk evs-scm evs-c on-key)
  (lambda ()
    (Column
     #:modifier (fill-max-size)
     #:content
     (lambda ()
       (Text " guixmacs -nw  |  editor-10k.scm  |  kernel-10k.c"
             #:modifier (modifier (fill-max-width) (height 1))
             #:style 'status-bar-active)
       (Row
        #:modifier (modifier (weight 1) (fill-max-width))
        #:content
        (lambda ()
          (EditorSurface evs-scm
                         #:modifier (modifier (weight 1) (fill-max-height))
                         #:focus-id 'ed-scm
                         #:on-key-event on-key)
          (Divider #:orientation 'vertical)
          (EditorSurface evs-c
                         #:modifier (modifier (weight 1) (fill-max-height))
                         #:focus-id 'ed-c)))
       (Text " [Scheme + C 10k]  Mode 2026 Sync  UTF-8"
             #:modifier (modifier (fill-max-width) (height 1))
             #:style 'status-bar-inactive)))))

(define all-gates-ok? #t)

(define (record-gate! label samples avg-bytes)
  (call-with-values (lambda () (summarize-ms samples))
    (lambda (mn med p95 mx)
      (let ((ok? (and (< med %median-budget-ms) (< p95 %p95-budget-ms))))
        (unless ok? (set! all-gates-ok? #f))
        (format #t "  [~a] ~a:~%    min=~,3fms  median=~,3fms (<~,1fms)  p95=~,3fms (<~,1fms)  max=~,3fms  (~a B/frame)~%"
                (if ok? "PASS" "FAIL")
                label mn med %median-budget-ms p95 %p95-budget-ms mx avg-bytes)
        ok?))))

;;; ============================================================================
;;; Workloads 1 & 2: Headless 80x24 Single & 200x60 Split-Pane (10k Scheme + C)
;;; ============================================================================

(define (run-headless-bench! label width height split?)
  (call-with-values make-10k-workspace
    (lambda (_b-scm _b-c evs-scm evs-c)
      (let* ((thunk (if split?
                        (make-split-pane-thunk evs-scm evs-c #f)
                        (make-single-pane-thunk evs-scm #f)))
             (hs (make-headless-session thunk #:width width #:height height #:theme %dark-theme)))
        (headless-render-frame! hs)
        (request-focus! (headless-focus-manager hs) 'ed-scm)
        (headless-render-frame! hs)
        ;; Warmup
        (do ((i 0 (+ i 1))) ((>= i %warmup-iters))
          (if (even? i) (editor-view-insert! evs-scm "a") (editor-view-backspace! evs-scm))
          (headless-render-frame! hs))
        (gc)
        (let ((total-bytes 0))
          (let ((samples
                 (let lp ((i 0) (acc '()))
                   (if (>= i %measure-iters)
                       acc
                       (let ((t0 (monotonic-ns)))
                         (if (even? i)
                             (editor-view-insert! evs-scm "a")
                             (editor-view-backspace! evs-scm))
                         (let* ((bv (headless-render-frame! hs))
                                (t1 (monotonic-ns)))
                           (set! total-bytes (+ total-bytes (bytevector-length bv)))
                           (lp (+ i 1) (cons (/ (- t1 t0) 1000000.0) acc))))))))
            (record-gate! label samples (quotient total-bytes %measure-iters))))
        ;; Telemetry: draw-only in-viewport cursor move on 200x60 split
        (when split?
          (let ((cur-samples
                 (let lp ((i 0) (acc '()))
                   (if (>= i 100)
                       acc
                       (let ((t0 (monotonic-ns)))
                         (editor-view-move-char! evs-scm (if (even? i) 1 -1))
                         (headless-render-frame! hs)
                         (let ((t1 (monotonic-ns)))
                           (lp (+ i 1) (cons (/ (- t1 t0) 1000000.0) acc))))))))
            (call-with-values (lambda () (summarize-ms cur-samples))
              (lambda (_mn med p95 _mx)
                (format #t "    (draw-only cursor-move 200x60 split: median=~,3fms  p95=~,3fms)~%"
                        med p95)))))
        ;; Compiled 10,000-frame clean idle 0 B allocation gate on 200x60 split-pane
        (when (and split? (compiled-proc? headless-render-frame! "headless.scm"))
          (headless-render-frame! hs)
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
                 (delta (bench-fn hs 2000 10000)))
            (unless (= delta 0) (set! all-gates-ok? #f))
            (format #t "  [~a] Compiled 10k clean 200x60 split-pane idle allocation: delta=~a B~%"
                    (if (= delta 0) "PASS" "FAIL") delta)))
        (headless-dispose! hs)))))

(run-headless-bench! "Headless 80x24 single 10k Scheme"       80  24 #f)
(run-headless-bench! "Headless 200x60 split 10k Scheme + C"  200 60 #t)

;;; ============================================================================
;;; Workloads 3 & 4: Real-PTY -nw <tty-session> Full E2E (with live syntax Fiber)
;;; ============================================================================

(define %key-a-bv   #vu8(97))   ;; "a"
(define %key-del-bv #vu8(127))  ;; DEL / Backspace

(define (run-real-pty-bench! label width height split?)
  (call-with-values make-10k-workspace
    (lambda (buf-scm buf-c evs-scm evs-c)
      (run-fibers
       (lambda ()
         (call-with-pty
          (list "/bin/sh" "-c" "sleep 30")
          (lambda (pty)
            (let* ((sname (gm-tty-ptsname (pty-fd pty)))
                   (read-op (pty-read-chunk-operation pty #:max-bytes 16384))
                   (edit-seq-box (make-atomic-box 0))
                   (on-key (lambda (ev)
                             (let ((k (key-event-key ev)))
                               (cond
                                ((char? k)
                                 (editor-view-insert! evs-scm (string k))
                                 (atomic-box-set! edit-seq-box (+ (atomic-box-ref edit-seq-box) 1))
                                 #t)
                                ((eq? k 'backspace)
                                 (editor-view-backspace! evs-scm)
                                 (atomic-box-set! edit-seq-box (+ (atomic-box-ref edit-seq-box) 1))
                                 #t)
                                (else #f)))))
                   (thunk (if split?
                              (make-split-pane-thunk evs-scm evs-c on-key)
                              (make-single-pane-thunk evs-scm on-key)))
                   (sres (start-tty-session thunk
                                            #:tty-target sname
                                            #:color-mode 'truecolor
                                            #:sync-output? #t
                                            #:query-decrpm-2026? #f
                                            #:theme %dark-theme)))
              (unless (ok? sres)
                (format (current-error-port) "bench-tty: start-tty-session failed: ~s~%" sres)
                (set! all-gates-ok? #f)
                (exit 1))
              (let ((sess (ok-value sres)))
                (call-with-eval-cleanup
                  (lambda ()
                    (false-if-exception (stop-buffer-syntax-fiber! buf-scm))
                    (when split? (false-if-exception (stop-buffer-syntax-fiber! buf-c)))
                    (false-if-exception (tty-session-stop! sess))
                    (false-if-exception (pty-kill! pty GM_SIGTERM #:group? #t)))
                  (lambda ()
                    ;; Start M1C background syntax-maintainer Fiber(s) wired to Draw-only refresh!
                    (start-buffer-syntax-fiber!
                     buf-scm
                     #:slice-budget-us 500
                     #:debounce-ms 15
                     #:on-parse (lambda (_v _t _c) (editor-view-notify-syntax! evs-scm)))
                    (when split?
                      (start-buffer-syntax-fiber!
                       buf-c
                       #:slice-budget-us 500
                       #:debounce-ms 15
                       #:on-parse (lambda (_v _t _c) (editor-view-notify-syntax! evs-c))))

                    (define (drain-quiet! wait-s)
                      (let lp ((bytes 0))
                        (let ((r (perform-operation
                                  (choice-operation
                                   read-op
                                   (wrap-operation (fibers-sleep-operation wait-s)
                                                   (lambda () 'quiet))))))
                          (if (eq? r 'quiet)
                              bytes
                              (lp (+ bytes (if (and (ok? r) (bytevector? (ok-value r)))
                                               (bytevector-length (ok-value r))
                                               0)))))))

                    ;; Drain Frame 1 (cooperatively streaming ~45 KiB on 200x60!), focus pane, drain Frame 2
                    (drain-quiet! 0.05)
                    (request-focus! (tty-session-focus-manager sess) 'ed-scm)
                    (drain-quiet! 0.05)

                    (define (send-and-await-frame! key-bv)
                      (let ((want-seq (+ (atomic-box-ref edit-seq-box) 1))
                            (t0 (monotonic-ns)))
                        (pty-write-all pty key-bv)
                        (let lp ((bytes 0) (seen-edit? #f))
                          (let ((r (perform-operation read-op)))
                            (if (and (ok? r) (bytevector? (ok-value r)))
                                (let* ((chunk (ok-value r))
                                       (n (bytevector-length chunk))
                                       (next-b (+ bytes n))
                                       (edited? (or seen-edit?
                                                    (>= (atomic-box-ref edit-seq-box) want-seq))))
                                  (if (and edited? (bv-contains-sync-end? chunk))
                                      (values (/ (- (monotonic-ns) t0) 1000000.0) next-b)
                                      (lp next-b edited?)))
                                (values (/ (- (monotonic-ns) t0) 1000000.0) bytes))))))

                    ;; Warmup
                    (do ((i 0 (+ i 1))) ((>= i %warmup-iters))
                      (send-and-await-frame! (if (even? i) %key-a-bv %key-del-bv)))
                    (drain-quiet! 0.03)
                    (gc)

                    (let ((total-bytes 0))
                      (let ((samples
                             (let lp ((i 0) (acc '()))
                               (if (>= i %measure-iters)
                                   acc
                                   (call-with-values
                                     (lambda ()
                                       (send-and-await-frame! (if (even? i) %key-a-bv %key-del-bv)))
                                     (lambda (ms nb)
                                       (set! total-bytes (+ total-bytes nb))
                                       (lp (+ i 1) (cons ms acc))))))))
                        (record-gate! label samples (quotient total-bytes %measure-iters)))))))))
          #:rows height #:cols width #:reap-timeout-ms 50))
       #:parallelism 1 #:hz 0 #:drain? #f))))

(run-real-pty-bench! "Real-PTY -nw 80x24 single 10k Scheme"      80  24 #f)
(run-real-pty-bench! "Real-PTY -nw 200x60 split 10k Scheme + C" 200 60 #t)

(format #t "=== M2D TTY Benchmark Gate: ~a (budget median<~,1fms, p95<~,1fms, 0 B clean idle) ===~%"
        (if all-gates-ok? "ALL PASSED" "FAILED")
        %median-budget-ms %p95-budget-ms)

(exit (if all-gates-ok? 0 1))
