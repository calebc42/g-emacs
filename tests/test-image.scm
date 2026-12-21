;;; guixmacs --- SRFI-64 unit & concurrency tests for (guixmacs image)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-64)
             (srfi srfi-1)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 control)
             (ice-9 exceptions)
             (ice-9 ports)
             (system vm program)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs env)
             (guixmacs kernel pool)
             (guixmacs kernel pty)
             (guixmacs image)
             (fibers)
             (fibers channels)
             (fibers operations)
             ((fibers timers) #:select (sleep-operation)))

;;; --- Clean SRFI-64 runner (no *.log files in CWD, explicit exit status) ---

(define (make-clean-runner)
  (let ((r (test-runner-null)))
    (test-runner-on-group-begin!
     r
     (lambda (_runner suite-name _count)
       (format #t "[GROUP] ~a~%" suite-name)))
    (test-runner-on-test-end!
     r
     (lambda (runner)
       (let ((kind (test-result-kind runner)))
         (when (memq kind '(fail xpass))
           (format (current-error-port)
                   "[~a] ~a: ~s~%"
                   (string-upcase (symbol->string kind))
                   (test-runner-test-name runner)
                   (test-result-alist runner))))))
    (test-runner-on-final!
     r
     (lambda (runner)
       (format #t "SRFI-64 summary: ~a passed, ~a failed, ~a xpass, ~a skipped~%"
               (test-runner-pass-count runner)
               (test-runner-fail-count runner)
               (test-runner-xpass-count runner)
               (test-runner-skip-count runner))))
    r))

(test-runner-factory make-clean-runner)

;;; --- Helpers ---

(define (raises-assertion? thunk)
  (with-exception-handler
    (lambda (ex)
      (and (error? ex)
           (assertion-failure? ex)
           (exception-with-message? ex)))
    (lambda ()
      (thunk)
      #f)
    #:unwind? #t))

(define (make-temp-dir prefix)
  (let ((dir (format #f "/tmp/~a-~a-~a" prefix (getpid) (monotonic-ns))))
    (mkdir dir #o700)
    dir))

(define (rm-rf-temp! path)
  (when (file-exists? path)
    (let ((st (false-if-exception (lstat path))))
      (when st
        (if (eq? (stat:type st) 'directory)
            (let ((d (opendir path)))
              (let loop ()
                (let ((entry (readdir d)))
                  (unless (eof-object? entry)
                    (unless (or (string=? entry ".") (string=? entry ".."))
                      (rm-rf-temp! (string-append path "/" entry)))
                    (loop))))
              (closedir d)
              (false-if-exception (rmdir path)))
            (false-if-exception (delete-file path)))))))

(define (write-text-file path content)
  (call-with-output-file path
    (lambda (p)
      (set-port-encoding! p "UTF-8")
      (display content p))))

(define (source-file-line-col src)
  (cond
   ((and (pair? src) (pair? (cdr src)) (pair? (cddr src)))
    (list (cadr src) (caddr src) (cdddr src)))
   ((and (vector? src) (>= (vector-length src) 3))
    (list (vector-ref src 0) (vector-ref src 1) (vector-ref src 2)))
   (else #f)))

;;; ============================================================================
;;; Suite start
;;; ============================================================================

(test-begin "guixmacs-image")

;;; --- Group 1: Basic eval, multi-values, capture & assertions ---

(test-group "basic-eval-and-validation"
  (let ((img (make-live-image)))
    (test-assert "live-image? true" (live-image? img))
    (test-assert "uptime non-negative" (>= (live-image-uptime-ns img) 0))
    (test-equal "default object-limit" 4096 (live-image-object-limit img))

    ;; Simple arithmetic
    (let ((res (image-eval-string img "(+ 20 22)")))
      (test-assert "arithmetic ok" (ok? res))
      (let ((out (ok-value res)))
        (test-equal "value" '(42) (eval-outcome-values out))
        (test-equal "forms-count" 1 (eval-outcome-forms-count out))
        (test-equal "module-name" '(guile-user) (eval-outcome-module-name out))
        (test-equal "value-refs len" 1 (length (eval-outcome-value-refs out)))
        (test-equal "value-ref type" 'number (object-ref-type (car (eval-outcome-value-refs out))))
        (test-equal "value-ref repr" "42" (object-ref-repr (car (eval-outcome-value-refs out))))
        (test-assert "object-ref resolves"
                     (equal? (ok 42)
                             (image-object-ref img (object-ref-id (car (eval-outcome-value-refs out))))))))

    ;; Multi-value return
    (let ((res (image-eval-string img "(values 1 'two \"three\")")))
      (test-assert "multi-value ok" (ok? res))
      (let ((out (ok-value res)))
        (test-equal "multi-values" '(1 two "three") (eval-outcome-values out))
        (test-equal "multi-value refs count" 3 (length (eval-outcome-value-refs out)))))

    ;; Empty / comment-only input
    (let ((res (image-eval-string img "  ; just a comment\n  \n")))
      (test-assert "empty ok" (ok? res))
      (let ((out (ok-value res)))
        (test-equal "empty forms-count" 0 (eval-outcome-forms-count out))
        (test-assert "empty value is unspecified"
                     (and (= (length (eval-outcome-values out)) 1)
                          (unspecified? (car (eval-outcome-values out)))))
        (test-equal "unspecified ref has #f id"
                    #f
                    (object-ref-id (car (eval-outcome-value-refs out))))))

    ;; stdout, stderr, and compiler warnings capture
    (let ((res (image-eval-string
                img
                "(begin (display \"hello-out\") (display \"hello-err\" (current-error-port)) (define (wfn) gm-definitely-unbound-xyz) 'done)"
                #:module (make-fresh-user-module))))
      (test-assert "capture ok" (ok? res))
      (let ((out (ok-value res)))
        (test-equal "stdout captured" "hello-out" (eval-outcome-stdout out))
        (test-equal "stderr captured" "hello-err" (eval-outcome-stderr out))
        (test-assert "warning captured"
                     (string-contains (eval-outcome-warnings out) "gm-definitely-unbound-xyz"))))

    ;; capture-output? #f passes through without capturing
    (let* ((sink (open-output-string))
           (res (parameterize ((current-output-port sink))
                  (image-eval-string img "(display \"passthrough\") 7"
                                     #:capture-output? #f))))
      (test-assert "passthrough ok" (ok? res))
      (test-equal "passthrough captured stdout empty" "" (eval-outcome-stdout (ok-value res)))
      (test-equal "passthrough reached outer port" "passthrough" (get-output-string sink))
      (close-port sink))

    ;; Invalid argument &assertion checks
    (test-assert "bad object-limit" (raises-assertion? (lambda () (make-live-image #:object-limit 0))))
    (test-assert "bad debugger-hook" (raises-assertion? (lambda () (make-live-image #:debugger-hook 123))))
    (test-assert "bad img" (raises-assertion? (lambda () (image-eval-string 'not-img "1"))))
    (test-assert "bad code" (raises-assertion? (lambda () (image-eval-string img 42))))
    (test-assert "NUL filename" (raises-assertion? (lambda () (image-eval-region img "1" #:filename "a\x00b"))))
    (test-assert "neg line" (raises-assertion? (lambda () (image-eval-region img "1" #:line -1))))
    (test-assert "neg col" (raises-assertion? (lambda () (image-eval-region img "1" #:col -1))))
    (test-assert "bad module" (raises-assertion? (lambda () (image-eval-region img "1" #:module "foo"))))
    (test-assert "bad object id" (raises-assertion? (lambda () (image-object-ref img 0))))
    (test-assert "bad reload mod-name" (raises-assertion? (lambda () (image-reload-module! img '()))))
    (test-assert "bad file-region range"
                 (raises-assertion? (lambda () (image-eval-file-region img "/tmp/x" 5 2))))
    (test-assert "async outside fibers"
                 (raises-assertion? (lambda () (image-eval-async img "1"))))))

;;; --- Group 2: Error taxonomy, formatted messages, narrowed frames & locals ---

(test-group "error-taxonomy-and-stack-frames"
  (let ((img (make-live-image))
        (mod (make-fresh-user-module)))
    ;; Read error
    (let ((res (image-eval-region img "(+ 1 2" #:module mod #:filename "bad-read.scm" #:line 10)))
      (test-assert "read-error is err" (err? res))
      (let ((e (err-error res)))
        (test-equal "kind read-error" 'read-error (eval-error-kind e))
        (test-assert "no raw ~A in message" (not (string-contains (eval-error-message e) "~A")))
        (test-assert "format-eval-error mentions read-error"
                     (string-contains (format-eval-error e) "read-error"))))

    ;; Compile / syntax error
    (let ((res (image-eval-region img "(let ((x)) x)" #:module mod #:filename "bad-syn.scm")))
      (test-assert "compile-error is err" (err? res))
      (let ((e (err-error res)))
        (test-equal "kind compile-error" 'compile-error (eval-error-kind e))
        (test-assert "no raw ~S in message" (not (string-contains (eval-error-message e) "~S")))))

    ;; Runtime error with narrowed stack frames & live captured local bindings
    ;; (non-tail call so local `z' stays live on the stack frame)
    (let ((res (image-eval-region
                img
                "(define (gm-inner-boom x)\n  (+ x \"nope\"))\n(define (gm-outer-call y)\n  (let ((z (+ y 1)))\n    (+ z (gm-inner-boom z))))\n(display \"before-boom\")\n(gm-outer-call 10)\n"
                #:module mod
                #:filename "boom-test.scm"
                #:line 20
                #:col 0)))
      (test-assert "runtime-error is err" (err? res))
      (let* ((e (err-error res))
             (frames (eval-error-frames e)))
        (test-equal "kind runtime-error" 'runtime-error (eval-error-kind e))
        (test-equal "stdout before crash preserved" "before-boom" (eval-error-stdout e))
        (test-assert "no raw ~A in runtime msg" (not (string-contains (eval-error-message e) "~A")))
        (test-assert "frames non-empty" (pair? frames))
        (test-assert "has boom-test.scm frame with authentic line >= 21"
                     (any (lambda (fr)
                            (and (equal? (stack-frame-filename fr) "boom-test.scm")
                                 (integer? (stack-frame-line fr))
                                 (>= (stack-frame-line fr) 21)))
                          frames))
        (test-assert "captured local binding resolvable via image-object-ref"
                     (any (lambda (fr)
                            (any (lambda (b)
                                   (let* ((ref (cdr b))
                                          (id (object-ref-id ref)))
                                     (and id
                                          (let ((r (image-object-ref img id)))
                                            (and (ok? r) (equal? (ok-value r) 11))))))
                                 (stack-frame-bindings fr)))
                          frames))))))

;;; --- Group 3: Live eval region & file-region source fidelity ---

(test-group "live-eval-region-source-fidelity"
  (let ((img (make-live-image))
        (mod (make-fresh-user-module)))
    (let ((res (image-eval-region
                img
                "(define (region-adder a b)\n  \"Adds two numbers.\"\n  (+ a b))\n"
                #:module mod
                #:filename "virtual/test.scm"
                #:line 40
                #:col 2)))
      (test-assert "region eval ok" (ok? res))
      (let* ((proc (module-ref mod 'region-adder))
             (src (source-file-line-col (program-source proc 0))))
        (test-equal "region docstring preserved" "Adds two numbers." (procedure-documentation proc))
        (test-equal "region source file:line:col" '("virtual/test.scm" 40 2) src)))

    ;; image-eval-file-region on a real temp file
    (let* ((tmp-dir (make-temp-dir "gm-img-region"))
           (fpath (string-append tmp-dir "/sample.scm")))
      (with-exception-handler
        (lambda (ex) (rm-rf-temp! tmp-dir) (raise-exception ex))
        (lambda ()
          (write-text-file
           fpath
           (string-append
            ";; line 1 comment\n"
            "(define skipped-val 1)\n"
            "(define (file-region-fn x)\n"
            "  \"From lines 3..5.\"\n"
            "  (* x 3))\n"
            "(define after-val 99)\n"))
          (let* ((rmod (make-fresh-user-module))
                 (res (image-eval-file-region img fpath 3 5 #:module rmod)))
            (test-assert "file-region eval ok" (ok? res))
            (test-assert "skipped-val not defined"
                         (not (module-bound? rmod 'skipped-val)))
            (test-assert "after-val not defined"
                         (not (module-bound? rmod 'after-val)))
            (let* ((proc (module-ref rmod 'file-region-fn))
                   (src (source-file-line-col (program-source proc 0))))
              (test-equal "file-region proc works" 21 (proc 7))
              (test-equal "file-region doc" "From lines 3..5." (procedure-documentation proc))
              ;; 1-based line 3 => 0-based port line 2
              (test-equal "file-region source loc" (list fpath 2 0) src)))
          ;; Out-of-range start-line returns err GM_EINVAL
          (let ((bad (image-eval-file-region img fpath 99 100 #:module (make-fresh-user-module))))
            (test-assert "out-of-range file-region is err" (err? bad))
            (test-equal "out-of-range errno is EINVAL"
                        GM_EINVAL
                        (kernel-error-errno (err-error bad)))))
        #:unwind? #t)
      (rm-rf-temp! tmp-dir))))

;;; --- Group 4: Live object table, FIFO eviction & cycle/size safety ---

(test-group "object-table-and-cycle-safety"
  (let ((img (make-live-image #:object-limit 4)))
    ;; #f stored value round-trips distinctly from missing ID
    (let* ((ref-false (image-register-object! img #f))
           (r1 (image-object-ref img (object-ref-id ref-false)))
           (r-miss (image-object-ref img 999999)))
      (test-assert "#f resolves ok" (and (ok? r1) (eq? (ok-value r1) #f)))
      (test-assert "missing id is err ENOENT"
                   (and (err? r-miss) (= (kernel-error-errno (err-error r-miss)) GM_ENOENT)))

      ;; FIFO eviction at object-limit = 4
      (let* ((ref2 (image-register-object! img 'v2))
             (ref3 (image-register-object! img 'v3))
             (ref4 (image-register-object! img 'v4))
             (ref5 (image-register-object! img 'v5))
             (evicted (image-object-ref img (object-ref-id ref-false)))
             (kept (image-object-ref img (object-ref-id ref2)))
             (recent (image-recent-objects img 10)))
        (test-assert "oldest object evicted" (err? evicted))
        (test-equal "second object still present" (ok 'v2) kept)
        (test-equal "recent count capped at 4" 4 (length recent))
        (test-equal "newest object first in recent"
                    (object-ref-id ref5)
                    (object-ref-id (car recent)))
        ;; Keep refs live / used
        (test-assert "ref3 and ref4 valid"
                     (and (ok? (image-object-ref img (object-ref-id ref3)))
                          (ok? (image-object-ref img (object-ref-id ref4)))))))

    ;; Cyclic list & 100 KB bytevector bounded repr
    (let* ((cyc (list 1 2 3))
           (_ (set-cdr! (cddr cyc) cyc))
           (big (make-bytevector 100000 65))
           (ref-cyc (image-register-object! img cyc))
           (ref-big (image-register-object! img big)))
      (test-equal "cyclic type tag" 'pair (object-ref-type ref-cyc))
      (test-assert "cyclic repr bounded" (<= (string-length (object-ref-repr ref-cyc)) 256))
      (test-equal "huge bv type tag" 'bytevector (object-ref-type ref-big))
      (test-assert "huge bv repr bounded" (<= (string-length (object-ref-repr ref-big)) 256)))))

;;; --- Group 5: Fibers continuation-barrier freedom ---

(test-group "fibers-continuation-barrier-freedom"
  (let* ((tmp-dir (make-temp-dir "gm-img-fibers"))
         (fpath (string-append tmp-dir "/hello.txt")))
    (write-text-file fpath "fibers-io-payload")
    (with-exception-handler
      (lambda (ex) (rm-rf-temp! tmp-dir) (raise-exception ex))
      (lambda ()
        (run-fibers
         (lambda ()
           (let ((img (make-live-image))
                 (mod (make-fresh-user-module)))
             ;; Sleep + channel suspension inside image-eval-region
             (let ((res (image-eval-region
                         img
                         "(use-modules (fibers) (fibers channels) (fibers timers))\n(let ((ch (make-channel)))\n  (spawn-fiber (lambda () (sleep 0.01) (put-message ch 77)))\n  (get-message ch))\n"
                         #:module mod
                         #:filename "fibers-chan.scm")))
               (test-assert "fibers sleep+channel eval ok" (ok? res))
               (test-equal "fibers sleep+channel value" '(77) (eval-outcome-values (ok-value res))))

             ;; <io-pool> read + <pty> spawn inside image-eval-region
             (let ((res (image-eval-region
                         img
                         (format #f
                                 "(use-modules (guixmacs result) (guixmacs utf8) (guixmacs kernel pool) (guixmacs kernel pty))\n(let ((file-txt (with-io-pool (lambda (p) (utf8->string-lossy (result-unwrap! (io-read-file p ~s))))))\n      (pty-txt (call-with-pty '(\"/bin/sh\" \"-c\" \"printf pty-ok\") (lambda (pty) (let ((txt (utf8->string-lossy (result-unwrap! (pty-read-all pty))))) (pty-wait pty) txt)))))\n  (list file-txt pty-txt))\n"
                                 fpath)
                         #:module (make-fresh-user-module)
                         #:filename "fibers-kernel.scm")))
               (test-assert "fibers io-pool+pty eval ok" (ok? res))
               (test-equal "fibers io-pool+pty values"
                           '(("fibers-io-payload" "pty-ok"))
                           (eval-outcome-values (ok-value res))))

             ;; Error thrown AFTER Fiber suspension still captures stack frames & locals
             (let ((res (image-eval-region
                         img
                         "(use-modules (fibers timers))\n(define (post-suspend-inner x) (+ x \"kaboom\"))\n(define (after-sleep-boom v)\n  (sleep 0.01)\n  (+ v (post-suspend-inner v)))\n(after-sleep-boom 1234)\n"
                         #:module (make-fresh-user-module)
                         #:filename "post-suspend-boom.scm"
                         #:line 5)))
               (test-assert "post-suspend error is err" (err? res))
               (let* ((e (err-error res))
                      (frames (eval-error-frames e)))
                 (test-equal "post-suspend kind" 'runtime-error (eval-error-kind e))
                 (test-assert "post-suspend captured frame"
                              (any (lambda (fr)
                                     (equal? (stack-frame-filename fr) "post-suspend-boom.scm"))
                                   frames))
                 (test-assert "post-suspend captured local 1234"
                              (any (lambda (fr)
                                     (any (lambda (b)
                                            (let ((id (object-ref-id (cdr b))))
                                              (and id (equal? (image-object-ref img id) (ok 1234)))))
                                          (stack-frame-bindings fr)))
                                   frames))))))
         #:parallelism 2 #:hz 100))
      #:unwind? #t)
    (rm-rf-temp! tmp-dir)))

;;; --- Group 6: Per-Fiber module isolation ---

(test-group "per-fiber-module-isolation"
  (run-fibers
   (lambda ()
     (let* ((img (make-live-image))
            (m1 (make-fresh-user-module))
            (m2 (make-fresh-user-module))
            (h1 (image-eval-async
                 img
                 "(use-modules (fibers timers))\n(define x 'from-m1)\n(sleep 0.02)\n(list x (module-name (current-module)))\n"
                 #:module m1))
            (h2 (image-eval-async
                 img
                 "(use-modules (fibers timers))\n(define x 'from-m2)\n(sleep 0.01)\n(list x (module-name (current-module)))\n"
                 #:module m2))
            (r1 (eval-handle-await h1))
            (r2 (eval-handle-await h2)))
       (test-assert "m1 async ok" (ok? r1))
       (test-assert "m2 async ok" (ok? r2))
       (test-equal "m1 saw own x" 'from-m1 (caar (eval-outcome-values (ok-value r1))))
       (test-equal "m2 saw own x" 'from-m2 (caar (eval-outcome-values (ok-value r2))))
       (test-equal "m1 module binding" 'from-m1 (module-ref m1 'x))
       (test-equal "m2 module binding" 'from-m2 (module-ref m2 'x))))
   #:parallelism 2 #:hz 100))

;;; --- Group 7: Interruptibility (CPU spin, sleep, cooperative cancel, completed handle) ---

(test-group "async-eval-interruptibility"
  (run-fibers
   (lambda ()
     (let ((img (make-live-image)))
       ;; 1. CPU infinite loop interrupted via preemption guard
       (let ((h (image-eval-async img "(let loop ((i 0)) (loop (+ i 1)))"
                                  #:module (make-fresh-user-module))))
         (sleep 0.02)
         (let ((t0 (monotonic-ns)))
           (eval-handle-interrupt! h)
           (let* ((res (eval-handle-await h))
                  (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
             (test-assert "cpu loop interrupted is err" (err? res))
             (test-equal "cpu loop kind is interrupted" 'interrupted (eval-error-kind (err-error res)))
             (test-assert "cpu loop interrupted within 200ms" (< dt-ms 200.0))
             ;; Wait briefly for preemption abort (25ms grace + ~10ms tick)
             (sleep 0.08)
             (test-assert "cpu loop handle done after preemption" (eval-handle-done? h)))))

       ;; 2. Long sleep interrupted immediately via choice-operation
       (let ((h (image-eval-async img "(use-modules (fibers timers)) (sleep 60) 'never"
                                  #:module (make-fresh-user-module))))
         (sleep 0.01)
         (let ((t0 (monotonic-ns)))
           (eval-handle-interrupt! h)
           (let* ((res (eval-handle-await h))
                  (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
             (test-assert "sleep interrupted is err" (err? res))
             (test-equal "sleep kind is interrupted" 'interrupted (eval-error-kind (err-error res)))
             (test-assert "sleep interrupted within 100ms" (< dt-ms 100.0)))))

       ;; 3. Cooperative (current-eval-cancel-operation) wakes immediately
       (let* ((coop-mod (make-fresh-user-module))
              (woke-ch (make-channel)))
         (module-define! coop-mod 'woke-ch woke-ch)
         (let* ((h (image-eval-async
                    img
                    "(use-modules (fibers operations) (fibers channels) (fibers timers) (guixmacs image))\n(let ((cancel-op (current-eval-cancel-operation)))\n  (perform-operation\n   (choice-operation\n    (wrap-operation cancel-op (lambda () (put-message woke-ch 'coop-canceled) 'canceled))\n    (wrap-operation (sleep-operation 60) (lambda () 'timeout)))))\n"
                    #:module coop-mod)))
           (sleep 0.01)
           (eval-handle-interrupt! h)
           (let ((msg (perform-operation
                       (choice-operation
                        (get-operation woke-ch)
                        (wrap-operation (sleep-operation 1.0) (lambda () 'timed-out))))))
             (test-equal "cooperative cancel-op fired" 'coop-canceled msg))))

       ;; 4. Interrupting an already-completed handle preserves its (ok ...) result
       (let* ((h (image-eval-async img "(+ 100 23)" #:module (make-fresh-user-module)))
              (r1 (eval-handle-await h)))
         (test-assert "completed handle ok" (ok? r1))
         (eval-handle-interrupt! h)
         (let ((r2 (eval-handle-await h)))
           (test-assert "re-await after interrupt still ok" (ok? r2))
           (test-equal "re-await value intact" '(123) (eval-outcome-values (ok-value r2)))
           (test-assert "completed handle interrupted? stays #f"
                        (not (eval-handle-interrupted? h)))))

       ;; 5. Fresh image has empty active-evals once fast evals finish
       (let* ((img2 (make-live-image))
              (h (image-eval-async img2 "(+ 1 2)" #:module (make-fresh-user-module))))
         (test-assert "fast eval ok" (ok? (eval-handle-await h)))
         (test-equal "active-evals empty after completion" '() (image-active-evals img2)))))
   #:parallelism 2 #:hz 100))

;;; --- Group 8: Live module hot-reload ---

(test-group "live-module-hot-reload"
  (let* ((img (make-live-image))
         (tmp-dir (make-temp-dir "gm-img-reload"))
         (mod-dir (string-append tmp-dir "/gm-test-hot-reload"))
         (mod-file (string-append mod-dir "/mod.scm"))
         (old-load-path %load-path))
    (mkdir mod-dir #o700)
    (with-exception-handler
      (lambda (ex)
        (set! %load-path old-load-path)
        (rm-rf-temp! tmp-dir)
        (raise-exception ex))
      (lambda ()
        (set! %load-path (cons tmp-dir old-load-path))
        ;; Write v1
        (write-text-file
         mod-file
         "(define-module (gm-test-hot-reload mod)\n  #:export (val fn))\n(define val 1)\n(define (fn x) (+ x val))\n")
        (let ((r1 (image-reload-module! img '(gm-test-hot-reload mod))))
          (test-assert "v1 load ok" (ok? r1))
          (let* ((mod-before (resolve-module '(gm-test-hot-reload mod)))
                 (caller (make-fresh-user-module)))
            (test-assert "caller import ok"
                         (ok? (image-eval-region
                               img
                               "(use-modules (gm-test-hot-reload mod))\n(define (call-fn x) (fn x))\n"
                               #:module caller)))
            (test-equal "v1 caller result" 6 ((module-ref caller 'call-fn) 5))

            ;; Overwrite with v2 (updated fn + new export fn2)
            (write-text-file
             mod-file
             "(define-module (gm-test-hot-reload mod)\n  #:export (val fn fn2))\n(define val 100)\n(define (fn x) (* x val))\n(define (fn2) 999)\n")
            (let ((r2 (image-reload-module! img '(gm-test-hot-reload mod))))
              (test-assert "v2 reload ok" (ok? r2))
              (let ((rep (ok-value r2))
                    (mod-after (resolve-module '(gm-test-hot-reload mod))))
                (test-assert "module identity preserved (eq?)" (eq? mod-before mod-after))
                (test-equal "v2 caller sees updated fn" 500 ((module-ref caller 'call-fn) 5))
                (test-equal "added-exports contains fn2" '(fn2) (reload-report-added-exports rep))
                (test-equal "removed-exports empty" '() (reload-report-removed-exports rep))
                (let ((c2 (image-eval-string img "(fn2)" #:module caller)))
                  (test-assert "caller sees new export fn2"
                               (and (ok? c2) (equal? '(999) (eval-outcome-values (ok-value c2))))))
                (test-assert "live-image-reloads recorded module"
                             (pair? (assoc '(gm-test-hot-reload mod) (live-image-reloads img))))))))

        ;; Reloading a nonexistent module returns err GM_ENOENT
        (let ((miss (image-reload-module! img '(gm-no-such-module-xyz foo))))
          (test-assert "missing module reload is err" (err? miss))
          (test-equal "missing module errno ENOENT"
                      GM_ENOENT
                      (kernel-error-errno (err-error miss)))))
      #:unwind? #t)
    (set! %load-path old-load-path)
    (rm-rf-temp! tmp-dir)))

;;; --- Group 9: debugger-hook invocation ---

(test-group "debugger-hook"
  (let* ((seen #f)
         (hook-img #f)
         (img (make-live-image
               #:debugger-hook (lambda (i ex frames)
                                 (set! hook-img i)
                                 (set! seen (list (live-image? i) (exception? ex) (pair? frames)))))))
    (let ((res (image-eval-region img "(define a 1)\n(define (boom x) (+ x \"bad\"))\n(boom a)\n"
                                  #:module (make-fresh-user-module)
                                  #:filename "hook-test.scm")))
      (test-assert "error returned" (err? res))
      (test-equal "runtime-error kind" 'runtime-error (eval-error-kind (err-error res)))
      (test-assert "debugger-hook received exact img" (eq? hook-img img))
      (test-equal "debugger-hook invoked with (img ex frames)" '(#t #t #t) seen))
    ;; Clearing hook works
    (set! seen #f)
    (set-live-image-debugger-hook! img #f)
    (test-equal "hook cleared" #f (live-image-debugger-hook img))
    (image-eval-region img "(define b 1)\n(define (boom2 x) (+ x \"bad2\"))\n(boom2 b)\n"
                       #:module (make-fresh-user-module))
    (test-equal "cleared hook not called" #f seen)))

;;; --- Group 10: Adversarial hardening regressions ---

(test-group "adversarial-hardening"
  ;; 1. Grace-window race & active-evals cleanup on cancellation
  (run-fibers
   (lambda ()
     (let* ((img (make-live-image))
            (m (make-fresh-user-module))
            (h (image-eval-async
                img
                "(use-modules (fibers timers)) (sleep 0.005) (define side-effect 'BOOM) 999"
                #:module m)))
       (sleep 0.001)
       (eval-handle-interrupt! h)
       (let ((r1 (eval-handle-await h)))
         (sleep 0.04)
         (let ((r2 (eval-handle-await h)))
           (test-assert "first await is err" (err? r1))
           (test-equal "first await kind interrupted" 'interrupted (eval-error-kind (err-error r1)))
           (test-assert "second await stays err" (err? r2))
           (test-equal "second await stays interrupted" 'interrupted (eval-error-kind (err-error r2)))
           (test-assert "cancelled eval did NOT execute side-effect"
                        (not (module-bound? m 'side-effect)))
           (test-equal "cancelled PROBE-D leaked 0 objects"
                       '() (image-recent-objects img)))))

     ;; 1b. Form-boundary cancellation prevents subsequent form execution & object leaks
     (let* ((img-fb (make-live-image))
            (m (make-fresh-user-module))
            (hbox (list #f)))
       (module-define! m 'hbox hbox)
       (let ((h (image-eval-async
                 img-fb
                 "(use-modules (guixmacs image))\n(eval-handle-interrupt! (car hbox))\n(define side-effect 'BOOM)\n999"
                 #:module m)))
         (set-car! hbox h)
         (let ((r1 (eval-handle-await h)))
           (sleep 0.04)
           (let ((r2 (eval-handle-await h)))
             (test-assert "form-boundary r1 interrupted"
                          (and (err? r1) (eq? (eval-error-kind (err-error r1)) 'interrupted)))
             (test-assert "form-boundary r2 stays interrupted"
                          (and (err? r2) (eq? (eval-error-kind (err-error r2)) 'interrupted)))
             (test-assert "form-boundary did not execute form 2 side-effect"
                          (not (module-bound? m 'side-effect)))
             (test-equal "form-boundary leaked 0 objects"
                         '() (image-recent-objects img-fb))))))

     ;; 1c. Cooperative cancellation: cleanup runs, late await stays 'interrupted, 0 leaked objects
     (let* ((img-c1 (make-live-image))
            (m (make-fresh-user-module))
            (woke-ch (make-channel)))
       (module-define! m 'woke-ch woke-ch)
       (let ((h (image-eval-async
                 img-c1
                 "(use-modules (fibers operations) (fibers channels) (fibers timers) (guixmacs image))\n(let ((cancel-op (current-eval-cancel-operation)))\n  (perform-operation\n   (choice-operation\n    (wrap-operation cancel-op (lambda () (put-message woke-ch 'coop-canceled) 'canceled))\n    (wrap-operation (sleep-operation 60) (lambda () 'timeout)))))\n"
                 #:module m)))
         (sleep 0.01)
         (eval-handle-interrupt! h)
         (let ((msg (perform-operation
                     (choice-operation
                      (get-operation woke-ch)
                      (wrap-operation (sleep-operation 1.0) (lambda () 'timed-out))))))
           (test-equal "coop late-await cleanup fired" 'coop-canceled msg))
         (sleep 0.02)
         (let ((r (eval-handle-await h)))
           (test-assert "coop late-await stays err" (err? r))
           (test-equal "coop late-await kind is interrupted"
                       'interrupted (eval-error-kind (err-error r)))
           (test-assert "coop late-await interrupted? #t" (eval-handle-interrupted? h))
           (test-equal "coop late-await leaked 0 objects"
                       '() (image-recent-objects img-c1)))))

     ;; 1d. Abandoned cooperative eval (read cancel-op then slept 60s) seals immediately without await
     (let* ((img-c2 (make-live-image))
            (h (image-eval-async
                img-c2
                "(use-modules (fibers timers) (guixmacs image))\n(define _ (current-eval-cancel-operation))\n(sleep 60)"
                #:module (make-fresh-user-module))))
       (sleep 0.01)
       (eval-handle-interrupt! h)
       (test-assert "abandoned coop eval done? #t immediately" (eval-handle-done? h))
       (test-assert "abandoned coop eval interrupted? #t" (eval-handle-interrupted? h))
       (test-equal "abandoned coop eval removed from active-evals"
                   '() (image-active-evals img-c2)))

     ;; 1e. Nested synchronous image-eval-region inside interrupted async eval cleans up outer ports
     (let* ((img-nest (make-live-image))
            (m (make-fresh-user-module))
            (res-box (list #f)))
       (module-define! m 'img-nest img-nest)
       (module-define! m 'res-box res-box)
       (let ((h (image-eval-async
                 img-nest
                 "(use-modules ((fibers) #:select (spawn-fiber)) (fibers timers) (ice-9 exceptions) (guixmacs image))\n(spawn-fiber (lambda () (sleep 0.04) (set-car! res-box (with-exception-handler (lambda (ex) (cons 'crashed ex)) (lambda () (display \"nested-bg-out\") 'ok) #:unwind? #t))))\n(image-eval-region img-nest \"(use-modules (fibers timers)) (sleep 60)\" #:module (make-fresh-user-module))"
                 #:module m)))
         (sleep 0.01)
         (eval-handle-interrupt! h)
         (let ((r (eval-handle-await h)))
           (test-assert "nested eval interrupted"
                        (and (err? r) (eq? (eval-error-kind (err-error r)) 'interrupted))))
         (sleep 0.06)
         (test-equal "nested interrupted outer capture port deactivated cleanly"
                     'ok (car res-box))))

     ;; 2. PROBE-E: Cancelled blocking (sleep 60) clears active-evals and marks done?
     (let* ((img-s (make-live-image))
            (h (image-eval-async img-s "(use-modules (fibers timers)) (sleep 60)"
                                 #:module (make-fresh-user-module))))
       (sleep 0.01)
       (eval-handle-interrupt! h)
       (let ((res (eval-handle-await h)))
         (sleep 0.05)
         (test-assert "cancelled sleep60 is interrupted"
                      (and (err? res) (eq? (eval-error-kind (err-error res)) 'interrupted)))
         (test-assert "cancelled sleep60 marked done? after 50ms" (eval-handle-done? h))
         (test-assert "cancelled sleep60 marked interrupted? after 50ms" (eval-handle-interrupted? h))
         (test-equal "cancelled sleep60 removed from active-evals" '() (image-active-evals img-s))
         (test-equal "cancelled sleep60 lookup returns #f" #f (image-lookup-eval img-s (eval-handle-id h)))))

     ;; 2b. Abandoned permanently-blocked (get-message (make-channel)) clears active-evals,
     ;;     marks done?, and detaches capture ports immediately
     (let* ((img-ab (make-live-image))
            (sink (open-output-string))
            (h (parameterize ((current-output-port sink))
                 (image-eval-async
                  img-ab
                  "(use-modules ((fibers) #:select (spawn-fiber)) (fibers timers) (fibers channels))\n(spawn-fiber (lambda () (sleep 0.03) (display \"BG-AFTER-ABANDON\") (force-output)))\n(display \"BEFORE-BLOCK\")\n(get-message (make-channel))"
                  #:module (make-fresh-user-module)))))
       (sleep 0.01)
       (eval-handle-interrupt! h)
       (let ((res (eval-handle-await h)))
         (sleep 0.05)
         (test-assert "abandoned get-message interrupted"
                      (and (err? res) (eq? (eval-error-kind (err-error res)) 'interrupted)))
         (test-assert "abandoned get-message done? #t" (eval-handle-done? h))
         (test-assert "abandoned get-message interrupted? #t" (eval-handle-interrupted? h))
         (test-equal "abandoned get-message removed from active-evals" '() (image-active-evals img-ab))
         (test-equal "abandoned get-message lookup returns #f" #f (image-lookup-eval img-ab (eval-handle-id h)))
         (test-assert "abandoned eval capture port detached for bg fiber"
                      (and (string-contains (get-output-string sink) "BG-AFTER-ABANDON") #t))
         (close-port sink)))

     ;; 2c. Idempotent double-interrupt + delayed wakeup finish! keeps handle sealed & pruned
     (let* ((img-id (make-live-image))
            (h (image-eval-async img-id "(use-modules (fibers timers)) (sleep 0.03) 'late"
                                 #:module (make-fresh-user-module))))
       (sleep 0.005)
       (eval-handle-interrupt! h)
       (eval-handle-interrupt! h)
       (test-assert "double-interrupt done? #t immediately" (eval-handle-done? h))
       (test-equal "double-interrupt active-evals empty immediately" '() (image-active-evals img-id))
       (sleep 0.06)
       (let ((res (eval-handle-await h)))
         (test-assert "delayed finish! stays interrupted"
                      (and (err? res) (eq? (eval-error-kind (err-error res)) 'interrupted)))
         (test-assert "delayed finish! done? stays #t" (eval-handle-done? h))
         (test-assert "delayed finish! interrupted? stays #t" (eval-handle-interrupted? h))
         (test-equal "delayed finish! active-evals stays empty" '() (image-active-evals img-id))))

     ;; 3. Spawned background fiber writing to stdout after eval finishes does not crash
     (let* ((img-bg (make-live-image))
            (m (make-fresh-user-module))
            (res-box (list #f)))
       (module-define! m 'res-box res-box)
       (let ((r (image-eval-region
                 img-bg
                 "(use-modules ((fibers) #:select (spawn-fiber)) (fibers timers) (ice-9 exceptions))\n(spawn-fiber (lambda () (sleep 0.02) (set-car! res-box (with-exception-handler (lambda (ex) (cons 'crashed ex)) (lambda () (display \"late-bg-output\") 'ok) #:unwind? #t))))\n'spawned"
                 #:module m)))
         (test-assert "spawning eval ok" (ok? r)))
       (sleep 0.06)
       (test-equal "background fiber display succeeded after eval returned" 'ok (car res-box))))
   #:parallelism 1 #:hz 100 #:drain? #f)

  ;; 3b. Parallelism=2 cancellation probes (PROBE-D, non-coop CPU cessation, coop grace-exceeded preemption)
  (run-fibers
   (lambda ()
     ;; PROBE-D under #:parallelism 2
     (let* ((img (make-live-image))
            (m (make-fresh-user-module))
            (h (image-eval-async
                img
                "(use-modules (fibers timers)) (sleep 0.005) (define side-effect 'BOOM) 999"
                #:module m)))
       (sleep 0.001)
       (eval-handle-interrupt! h)
       (let ((r1 (eval-handle-await h)))
         (sleep 0.04)
         (let ((r2 (eval-handle-await h)))
           (test-assert "p2 PROBE-D first await is err" (err? r1))
           (test-equal "p2 PROBE-D first await kind interrupted"
                       'interrupted (eval-error-kind (err-error r1)))
           (test-assert "p2 PROBE-D second await stays err" (err? r2))
           (test-equal "p2 PROBE-D second await stays interrupted"
                       'interrupted (eval-error-kind (err-error r2)))
           (test-assert "p2 PROBE-D did NOT execute side-effect"
                        (not (module-bound? m 'side-effect)))
           (test-equal "p2 PROBE-D leaked 0 objects"
                       '() (image-recent-objects img)))))

     ;; Non-cooperative CPU spin actually stops incrementing counter after interrupt
     (let* ((img-cpu (make-live-image))
            (m (make-fresh-user-module))
            (cnt (make-atomic-box 0)))
       (module-define! m 'cnt cnt)
       (let ((h (image-eval-async
                 img-cpu
                 "(use-modules (ice-9 atomic))\n(let lp () (atomic-box-set! cnt (+ 1 (atomic-box-ref cnt))) (lp))"
                 #:module m)))
         (sleep 0.02)
         (eval-handle-interrupt! h)
         (let ((r (eval-handle-await h)))
           (test-assert "non-coop cpu spin interrupted"
                        (and (err? r) (eq? (eval-error-kind (err-error r)) 'interrupted))))
         (sleep 0.04)
         (let ((c1 (atomic-box-ref cnt)))
           (sleep 0.04)
           (let ((c2 (atomic-box-ref cnt)))
             (test-assert "non-coop cpu counter ran before interrupt" (> c1 0))
             (test-equal "non-coop cpu counter stopped incrementing" c1 c2)))))

     ;; Cooperative eval exceeding 25ms grace window in CPU spin is force-preempted
     (let* ((img-ccpu (make-live-image))
            (m (make-fresh-user-module))
            (cnt (make-atomic-box 0)))
       (module-define! m 'cnt cnt)
       (let ((h (image-eval-async
                 img-ccpu
                 "(use-modules (ice-9 atomic) (guixmacs image))\n(define _ (current-eval-cancel-operation))\n(let lp () (atomic-box-set! cnt (+ 1 (atomic-box-ref cnt))) (lp))"
                 #:module m)))
         (sleep 0.02)
         (eval-handle-interrupt! h)
         (let ((r (eval-handle-await h)))
           (test-assert "coop cpu spin interrupted"
                        (and (err? r) (eq? (eval-error-kind (err-error r)) 'interrupted))))
         (sleep 0.08)
         (let ((c1 (atomic-box-ref cnt)))
           (sleep 0.04)
           (let ((c2 (atomic-box-ref cnt)))
             (test-assert "coop cpu counter ran before interrupt" (> c1 0))
             (test-equal "coop cpu counter stopped after grace window" c1 c2))))))
   #:parallelism 2 #:hz 100 #:drain? #f)

  ;; 4. Bounded error messages & bounded UTF-8 output capture
  (let ((img (make-live-image)))
    (let ((r (image-eval-string img "(+ (make-string 1000000 #\\Z) 1)"
                                #:module (make-fresh-user-module))))
      (test-assert "huge irritant error is err" (err? r))
      (test-assert "error message bounded <= 4200 chars"
                   (<= (string-length (eval-error-message (err-error r))) 4200)))
    ;; Huge symbol, huge bignum (O(1), no freeze), huge rational, huge msg, huge origin
    (let ((r (image-eval-string img "(error \"bad ~s\" (string->symbol (make-string 1000000 #\\S)))"
                                #:module (make-fresh-user-module))))
      (test-assert "huge symbol error is err" (err? r))
      (test-assert "huge symbol error bounded <= 4200 chars"
                   (<= (string-length (eval-error-message (err-error r))) 4200)))
    (let* ((big (expt 10 100000))
           (big-rat (/ big 3))
           (m-big (make-fresh-user-module)))
      (module-define! m-big 'big big)
      (module-define! m-big 'big-rat big-rat)
      (let* ((t0 (monotonic-ns))
             (r (image-eval-string img "(error \"num\" big)" #:module m-big))
             (r-raw (image-eval-string img "(scm-error 'misc-error #f \"num ~a\" (list big) #f)" #:module m-big))
             (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
        (test-assert "huge bignum error is err" (err? r))
        (test-assert "huge bignum error bounded <= 4200 chars"
                     (<= (string-length (eval-error-message (err-error r))) 4200))
        (test-assert "huge bignum uses #<bignum summary"
                     (and (string-contains (eval-error-message (err-error r)) "#<bignum") #t))
        (test-assert "huge bignum direct irritant uses #<bignum summary"
                     (and (err? r-raw)
                          (string-contains (eval-error-message (err-error r-raw)) "#<bignum")
                          #t))
        (test-assert "huge bignum formatted fast (< 500ms)" (< dt-ms 500.0)))
      (let ((r (image-eval-string img "(error \"rat\" big-rat)" #:module m-big)))
        (test-assert "huge rational error is err" (err? r))
        (test-assert "huge rational uses #<big-rational>"
                     (and (string-contains (eval-error-message (err-error r)) "#<big-rational>") #t))))
    (let ((r (image-eval-string img "(error (make-string 100000 #\\M))"
                                #:module (make-fresh-user-module))))
      (test-assert "huge msg error is err" (err? r))
      (test-assert "huge msg bounded <= 4200 chars"
                   (<= (string-length (eval-error-message (err-error r))) 4200)))
    (let ((r (image-eval-string
              img
              "(use-modules (ice-9 exceptions))\n(raise-exception (make-exception (make-exception-with-origin (make-string 100000 #\\O)) (make-exception-with-message \"hi\")))"
              #:module (make-fresh-user-module))))
      (test-assert "huge origin error is err" (err? r))
      (test-assert "huge origin bounded <= 4200 chars"
                   (<= (string-length (eval-error-message (err-error r))) 4200)))
    ;; ASCII byte cap
    (let ((r (image-eval-region img "(display (make-string 10000 #\\A)) 'done"
                                #:module (make-fresh-user-module)
                                #:max-output-bytes 256)))
      (test-assert "capped stdout eval ok" (ok? r))
      (test-assert "stdout truncated with notice"
                   (string-contains (eval-outcome-stdout (ok-value r)) "[output truncated]"))
      (test-assert "stdout length bounded"
                   (< (string-length (eval-outcome-stdout (ok-value r))) 400)))
    ;; 4-byte UTF-8 emoji cap measures UTF-8 bytes, not characters
    (let* ((r (image-eval-region img "(display (make-string 100 #\\x1F600)) 'done"
                                 #:module (make-fresh-user-module)
                                 #:max-output-bytes 20))
           (out (eval-outcome-stdout (ok-value r)))
           (notice "\n...[output truncated]")
           (prefix-len (- (string-length out) (string-length notice)))
           (prefix (substring out 0 prefix-len)))
      (test-assert "emoji capped stdout ok" (ok? r))
      (test-assert "emoji stdout ends with truncation notice" (string-suffix? notice out))
      (test-equal "emoji prefix is exactly 5 chars (20 UTF-8 bytes)" 5 (string-length prefix))
      (test-equal "emoji prefix UTF-8 bytes == 20" 20 (bytevector-length (string->utf8 prefix))))
    ;; Truncation lockout preserves prefix ordering (smaller writes after overflow do not slip in)
    (let ((r (image-eval-region img "(display \"abc\") (display (make-string 1 #\\x1F600)) (display \"z\") 'done"
                                #:module (make-fresh-user-module)
                                #:max-output-bytes 5)))
      (test-assert "lockout eval ok" (ok? r))
      (test-equal "lockout preserves exact prefix before notice"
                  "abc\n...[output truncated]"
                  (eval-outcome-stdout (ok-value r))))
    ;; Finite runaway small-write loop before runtime error bounds eval-error-stdout
    (let ((r (image-eval-region
              img
              "(do ((i 0 (+ i 1))) ((= i 50000)) (display \"AAAA\")) (+ 1 \"boom\")"
              #:module (make-fresh-user-module)
              #:max-output-bytes 1024)))
      (test-assert "runaway small-write error is err" (err? r))
      (let ((sout (eval-error-stdout (err-error r))))
        (test-assert "runaway error stdout truncated" (string-contains sout "[output truncated]"))
        (test-assert "runaway error stdout UTF-8 bytes bounded"
                     (<= (bytevector-length (string->utf8 sout)) 1060))))
    ;; Infinite runaway output loop under image-eval-async stops cleanly without OOM
    (let ((sink (open-output-string)))
      (parameterize ((current-output-port sink))
        (run-fibers
         (lambda ()
           (let ((h (image-eval-async img "(let loop () (display \"AAAA\") (loop))"
                                      #:module (make-fresh-user-module)
                                      #:max-output-bytes 1024)))
             (sleep 0.03)
             (let ((t0 (monotonic-ns)))
               (eval-handle-interrupt! h)
               (let* ((res (eval-handle-await h))
                      (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
                 (test-assert "runaway async output loop interrupted"
                              (and (err? res) (eq? (eval-error-kind (err-error res)) 'interrupted)))
                 (test-assert "runaway async output loop interrupted < 200ms" (< dt-ms 200.0))))))
         #:parallelism 2 #:hz 100 #:drain? #f))
      (close-port sink))
    ;; #:max-output-bytes validation on file/reload APIs
    (test-assert "image-load-file rejects max-output-bytes 0"
                 (raises-assertion? (lambda () (image-load-file img "/tmp/x.scm" #:max-output-bytes 0))))
    (test-assert "image-eval-file-region rejects max-output-bytes 0"
                 (raises-assertion? (lambda () (image-eval-file-region img "/tmp/x.scm" 1 1 #:max-output-bytes 0))))
    (test-assert "image-reload-module! rejects max-output-bytes 0"
                 (raises-assertion? (lambda () (image-reload-module! img '(guile-user) #:max-output-bytes 0))))

    ;; 5. Stack frames strip internal guixmacs/image.scm & boot-9.scm frames
    (let ((r (image-eval-region img "(define (u-boom x) (+ x \"bad\"))\n(u-boom 1)\n"
                                #:module (make-fresh-user-module)
                                #:filename "user-only.scm")))
      (test-assert "u-boom is err" (err? r))
      (let ((frames (eval-error-frames (err-error r))))
        (test-assert "no leaked guixmacs/image.scm frames"
                     (not (any (lambda (fr)
                                 (and (string? (stack-frame-filename fr))
                                      (string-suffix? "guixmacs/image.scm" (stack-frame-filename fr))))
                               frames)))))

    ;; 6. abort-to-prompt across image-eval-region restores current-module
    (let* ((tag (make-prompt-tag 'gm-test-outer))
           (m-target (make-fresh-user-module))
           (orig (current-module)))
      (module-define! m-target 'tag tag)
      (call-with-prompt tag
        (lambda ()
          (image-eval-region img "(use-modules (ice-9 control)) (abort-to-prompt tag 'out)"
                             #:module m-target))
        (lambda (_k _v) #f))
      (test-assert "current-module restored on prompt abort" (eq? (current-module) orig)))

    ;; 7. Fresh named module imports (guile), bignum line raises assertion, 0-value (values) ok
    (let ((rf (image-eval-string img "(+ 1 2)" #:module '(gm-adv-fresh-ok-test)))
          (rz (image-eval-string img "(values)" #:module (make-fresh-user-module))))
      (test-assert "fresh named module evals (+ 1 2) ok" (ok? rf))
      (test-equal "fresh named module value" '(3) (eval-outcome-values (ok-value rf)))
      (test-assert "0-value (values) ok" (ok? rz))
      (test-equal "0-value list empty" '() (eval-outcome-values (ok-value rz))))
    (test-assert "bignum line raises assertion"
                 (raises-assertion? (lambda () (image-eval-region img "1" #:line (expt 10 20)))))

    ;; 8. debugger-hook output does NOT contaminate eval-error-stdout
    (let* ((hook-sink (open-output-string))
           (img-hk (make-live-image
                    #:debugger-hook (lambda (_i _e _f) (display "FROM-HOOK"))))
           (res (parameterize ((current-output-port hook-sink))
                  (image-eval-region img-hk "(display \"FROM-EVAL\") (+ 1 \"bad\")"
                                     #:module (make-fresh-user-module)))))
      (test-assert "hook error ok" (err? res))
      (test-equal "eval-error-stdout excludes hook output" "FROM-EVAL"
                  (eval-error-stdout (err-error res)))
      (test-equal "hook output reached outer port" "FROM-HOOK" (get-output-string hook-sink))
      (close-port hook-sink))

    ;; 9. image-reload-module! & resolve-target-module traversal refusal, mismatch refusal,
    ;;    runtime export reconciliation (incl. define-public/rollback) & Fibers serialization
    (let* ((tmp-dir (make-temp-dir "gm-img-adv-rel"))
           (sub (string-append tmp-dir "/sub"))
           (escape-f (string-append tmp-dir "/escape.scm"))
           (pwned-f (string-append tmp-dir "/pwned.flag"))
           (wrong-pwned-f (string-append tmp-dir "/wrong-pwned.flag"))
           (mismatch-f (string-append sub "/gm-adv-mis.scm"))
           (wrong-f (string-append sub "/gm-adv-wrong.scm"))
           (multi-f (string-append sub "/gm-adv-multi.scm"))
           (drop-f (string-append sub "/gm-adv-drop.scm"))
           (serial-f (string-append sub "/gm-adv-serial.scm"))
           (other-f (string-append sub "/gm-adv-other-par.scm"))
           (old-lp %load-path))
      (mkdir sub #o700)
      (with-exception-handler
        (lambda (ex)
          (set! %load-path old-lp)
          (rm-rf-temp! tmp-dir)
          (raise-exception ex))
        (lambda ()
          (set! %load-path (cons sub old-lp))
          (write-text-file
           escape-f
           (format #f "(define-module (.. escape))\n(call-with-output-file ~s (lambda (p) (display \"pwned\" p)))\n"
                   pwned-f))
          (write-text-file mismatch-f "(define no-defmod 42)\n")
          (write-text-file
           wrong-f
           (format #f "(define-module (gm-adv-wrong-other) #:export (x))\n(define x 1)\n(call-with-output-file ~s (lambda (p) (display \"pwned\" p)))\n"
                   wrong-pwned-f))
          (write-text-file
           multi-f
           "(define-module (gm-adv-multi) #:export (a))\n(define a 1)\n(define-module (gm-adv-multi-other) #:export (b))\n(define b 2)\n")
          (write-text-file
           drop-f
           (string-append
            "(define-module (gm-adv-drop)\n"
            "  #:use-module ((srfi srfi-1) #:select (first second))\n"
            "  #:export (keep drop)\n"
            "  #:export-syntax (mac-keep mac-drop)\n"
            "  #:re-export (first second))\n"
            "(define keep 1)\n"
            "(define drop 2)\n"
            "(define-syntax-rule (mac-keep x) (+ x 10))\n"
            "(define-syntax-rule (mac-drop x) (+ x 20))\n"
            "(define-public (pub-keep x) (+ x keep))\n"
            "(define-public (pub-drop) 99)\n"
            "(define extra-drop 42)\n"
            "(export extra-drop)\n"))
          ;; All traversal / empty / dot / slash / NUL segment classes refused with GM_EINVAL
          (for-each
           (lambda (pair)
             (let* ((label (car pair))
                    (bad-mod (cdr pair))
                    (res (image-reload-module! img bad-mod)))
               (test-assert (string-append "reload refused: " label) (err? res))
               (test-equal (string-append "reload errno EINVAL: " label)
                           GM_EINVAL (kernel-error-errno (err-error res)))))
           (list (cons "leading .." (list (string->symbol "..") 'escape))
                 (cons "interior .." (list 'sub (string->symbol "..") 'escape))
                 (cons "dot ." (list (string->symbol ".") 'gm-adv-drop))
                 (cons "empty leading" (list (string->symbol "") 'gm-adv-drop))
                 (cons "empty sole" (list (string->symbol "")))
                 (cons "relative slash" (list (string->symbol "../escape")))
                 (cons "absolute slash" (list (string->symbol "/etc/passwd")))
                 (cons "embedded NUL" (list (string->symbol "foo\x00bar")))))
          ;; image-eval-region & image-eval-async also refuse traversal / NUL #:module specs
          (test-assert "image-eval-region rejects .. module"
                       (raises-assertion?
                        (lambda ()
                          (image-eval-region img "1" #:module (list (string->symbol "..") 'escape)))))
          (test-assert "image-eval-region rejects NUL module"
                       (raises-assertion?
                        (lambda ()
                          (image-eval-region img "1" #:module (list (string->symbol "foo\x00bar"))))))
          (run-fibers
           (lambda ()
             (test-assert "image-eval-async rejects .. module"
                          (raises-assertion?
                           (lambda ()
                             (image-eval-async img "1" #:module (list (string->symbol "..") 'escape))))))
           #:parallelism 1 #:hz 100 #:drain? #f)
          (test-assert "out-of-load-path escape.scm was NEVER executed"
                       (not (file-exists? pwned-f)))

          ;; Mismatched files refused with GM_EINVAL (PROBE-M)
          (let ((r-mis (image-reload-module! img '(gm-adv-mis))))
            (test-assert "mismatched module file refused" (err? r-mis))
            (test-equal "mismatch errno EINVAL" GM_EINVAL (kernel-error-errno (err-error r-mis)))
            (test-equal "mismatched module not created" #f (resolve-module '(gm-adv-mis) #f #:ensure #f))
            (test-equal "mismatched module not recorded in reloads" #f (assoc '(gm-adv-mis) (live-image-reloads img))))
          (let ((r-wrong (image-reload-module! img '(gm-adv-wrong))))
            (test-assert "wrong define-module refused" (err? r-wrong))
            (test-equal "wrong define-module EINVAL" GM_EINVAL (kernel-error-errno (err-error r-wrong)))
            (test-assert "wrong define-module body never executed" (not (file-exists? wrong-pwned-f))))
          (let ((r-multi (image-reload-module! img '(gm-adv-multi))))
            (test-assert "conflicting multi define-module refused" (err? r-multi))
            (test-equal "conflicting multi define-module EINVAL" GM_EINVAL (kernel-error-errno (err-error r-multi))))

          ;; Runtime export reconciliation: v1 load, unchanged v1b reload (define-public preserved!),
          ;; v2 export drop + add, v3 mid-reload error rollback, v4 dynamic set-current-module refusal
          (test-assert "drop v1 reload ok" (ok? (image-reload-module! img '(gm-adv-drop))))
          (let* ((mod-v1 (resolve-module '(gm-adv-drop) #f #:ensure #f))
                 (iface-v1 (module-public-interface mod-v1))
                 (caller (make-fresh-user-module)))
            (test-assert "caller imports gm-adv-drop"
                         (ok? (image-eval-region
                               img "(use-modules (gm-adv-drop))\n(define (call-pub x) (pub-keep x))\n"
                               #:module caller)))
            (test-equal "v1 caller pub-keep" 6 ((module-ref caller 'call-pub) 5))
            ;; Unchanged second reload MUST NOT drop define-public / export / re-export symbols
            (let ((r-v1b (image-reload-module! img '(gm-adv-drop))))
              (test-assert "unchanged second reload ok" (ok? r-v1b))
              (test-equal "unchanged reload added empty" '() (reload-report-added-exports (ok-value r-v1b)))
              (test-equal "unchanged reload removed empty" '() (reload-report-removed-exports (ok-value r-v1b)))
              (test-assert "define-public pub-keep preserved" (and (module-local-variable iface-v1 'pub-keep) #t))
              (test-assert "define-public pub-drop preserved" (and (module-local-variable iface-v1 'pub-drop) #t)))
            ;; v2 drops drop, mac-drop, second, pub-drop, extra-drop and adds added-fn
            (write-text-file
             drop-f
             (string-append
              "(define-module (gm-adv-drop)\n"
              "  #:use-module ((srfi srfi-1) #:select (first))\n"
              "  #:export (keep added-fn)\n"
              "  #:export-syntax (mac-keep)\n"
              "  #:re-export (first))\n"
              "(define keep 100)\n"
              "(define (added-fn) 555)\n"
              "(define-syntax-rule (mac-keep x) (+ x 200))\n"
              "(define-public (pub-keep x) (* x keep))\n"))
            (let ((r-v2 (image-reload-module! img '(gm-adv-drop))))
              (test-assert "drop v2 reload ok" (ok? r-v2))
              (test-assert "v2 preserves module eq? identity"
                           (eq? mod-v1 (resolve-module '(gm-adv-drop) #f #:ensure #f)))
              (test-assert "v2 preserves public interface eq? identity"
                           (eq? iface-v1 (module-public-interface mod-v1)))
              (test-equal "v2 added-exports reports added-fn"
                          '(added-fn) (reload-report-added-exports (ok-value r-v2)))
              (test-equal "v2 removed-exports reports all 5 dropped exports"
                          '(drop extra-drop mac-drop pub-drop second)
                          (reload-report-removed-exports (ok-value r-v2)))
              (test-equal "v2 existing caller sees updated pub-keep" 500 ((module-ref caller 'call-pub) 5))
              (let ((fresh-imp (make-fresh-user-module)))
                (test-assert "fresh importer loads v2"
                             (ok? (image-eval-string img "(use-modules (gm-adv-drop)) (added-fn)" #:module fresh-imp)))
                (test-assert "fresh importer sees pub-keep" (and (module-variable fresh-imp 'pub-keep) #t))
                (test-assert "fresh importer does NOT see drop" (not (module-variable fresh-imp 'drop)))
                (test-assert "fresh importer does NOT see pub-drop" (not (module-variable fresh-imp 'pub-drop)))
                (test-assert "fresh importer does NOT see second" (not (module-variable fresh-imp 'second)))
                (test-assert "fresh importer does NOT see extra-drop" (not (module-variable fresh-imp 'extra-drop)))))
            ;; v3 mid-reload runtime error rolls back staged interface cleanly
            (write-text-file
             drop-f
             "(define-module (gm-adv-drop) #:export (keep))\n(define keep 999)\n(error \"mid-reload-boom\")\n")
            (let ((r-v3 (image-reload-module! img '(gm-adv-drop))))
              (test-assert "v3 failed reload is err" (err? r-v3))
              (test-assert "v3 rollback preserves public interface eq?"
                           (eq? iface-v1 (module-public-interface mod-v1)))
              (test-assert "v3 rollback preserves added-fn export"
                           (and (module-local-variable iface-v1 'added-fn) #t))
              (test-assert "v3 rollback preserves pub-keep export"
                           (and (module-local-variable iface-v1 'pub-keep) #t)))
            ;; v4 dynamic set-current-module away from target module refused & rolled back
            (write-text-file
             drop-f
             "(define-module (gm-adv-drop) #:export (keep))\n(define keep 1)\n(set-current-module (resolve-module '(guile-user)))\n")
            (let ((r-v4 (image-reload-module! img '(gm-adv-drop))))
              (test-assert "v4 switched-module reload refused" (err? r-v4))
              (test-equal "v4 switched-module errno EINVAL" GM_EINVAL (kernel-error-errno (err-error r-v4)))
              (test-assert "v4 rollback preserves public interface eq?"
                           (eq? iface-v1 (module-public-interface mod-v1)))
              (test-assert "v4 rollback preserves pub-keep export"
                           (and (module-local-variable iface-v1 'pub-keep) #t))))

          ;; Per-module Fibers serialization + io-pool compatibility + concurrent distinct modules
          (let ((trace-mod (resolve-module '(gm-adv-trace-box)))
                (trace-box (make-atomic-box '())))
            (module-use! trace-mod (resolve-interface '(guile)))
            (unless (module-public-interface trace-mod)
              (set-module-public-interface! trace-mod (make-module)))
            (module-define! trace-mod 'record-trace!
                            (lambda (tag)
                              (let lp ()
                                (let ((cur (atomic-box-ref trace-box)))
                                  (unless (eq? (atomic-box-compare-and-swap! trace-box cur (cons tag cur)) cur)
                                    (lp))))))
            (module-export! trace-mod '(record-trace!))
            (write-text-file
             serial-f
             (string-append
              "(define-module (gm-adv-serial)\n"
              "  #:use-module (fibers timers)\n"
              "  #:use-module (gm-adv-trace-box)\n"
              "  #:export (v))\n"
              "(record-trace! 'enter)\n"
              "(sleep 0.025)\n"
              "(record-trace! 'exit)\n"
              "(define v 7)\n"))
            (write-text-file
             other-f
             "(define-module (gm-adv-other-par) #:export (w))\n(define w 11)\n")
            (run-fibers
             (lambda ()
               (let ((ch1 (make-channel))
                     (ch2 (make-channel))
                     (ch3 (make-channel)))
                 (spawn-fiber (lambda () (put-message ch1 (image-reload-module! img '(gm-adv-serial)))))
                 (spawn-fiber (lambda () (put-message ch2 (image-reload-module! img '(gm-adv-serial)))))
                 (spawn-fiber (lambda () (put-message ch3 (image-reload-module! img '(gm-adv-other-par)))))
                 (let ((r1 (get-message ch1))
                       (r2 (get-message ch2))
                       (r3 (get-message ch3)))
                   (test-assert "concurrent reload 1 ok" (ok? r1))
                   (test-assert "concurrent reload 2 ok" (ok? r2))
                   (test-assert "concurrent distinct module reload ok" (ok? r3))
                   (test-equal "same-module reloads strictly serialized (non-interleaved)"
                               '(enter exit enter exit)
                               (reverse (atomic-box-ref trace-box)))))
               ;; Reload using #:pool inside Fibers
               (with-io-pool
                (lambda (p)
                  (let ((rp (image-reload-module! img '(gm-adv-other-par) #:pool p)))
                    (test-assert "image-reload-module! with #:pool ok" (ok? rp))))))
             #:parallelism 2 #:hz 100 #:drain? #f)))
        #:unwind? #t)
      (set! %load-path old-lp)
      (rm-rf-temp! tmp-dir))))

;;; ============================================================================
;;; Exit with explicit status
;;; ============================================================================

(let* ((runner (test-runner-current))
       (fails (+ (test-runner-fail-count runner)
                 (test-runner-xpass-count runner))))
  (test-end "guixmacs-image")
  (exit (if (= fails 0) 0 1)))
