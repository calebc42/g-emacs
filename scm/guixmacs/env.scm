;;; guixmacs --- Runtime environment, monotonic clock, and WSL2/WSLg detection
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs env)
  #:use-module (srfi srfi-9)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
  #:use-module ((guixmacs result) #:select (raise-assertion-error))
  #:use-module ((guixmacs util) #:select (ascii-contains-ci?))
  #:export (<runtime-env>
            runtime-env?
            runtime-env-version
            runtime-env-guile-version
            runtime-env-guile-effective-version
            runtime-env-gc-backend
            runtime-env-whippet?
            runtime-env-kernel-abi
            runtime-env-wsl2?
            runtime-env-wslg?
            runtime-env-core-go-path
            runtime-env-rttime-limit
            whippet?
            gc-backend
            monotonic-ns
            monotonic-ms
            monotonic-seconds
            continuation-barrier-error?
            wsl2?
            wslg?
            wsl-9p-path?
            current-rttime-limit
            rttime-limit-zero?
            warn-if-zero-rttime-limit!
            detect-runtime-env
            format-runtime-summary))

(define-record-type <runtime-env>
  (%make-runtime-env version
                     guile-version
                     guile-effective-version
                     gc-backend
                     whippet?
                     kernel-abi
                     wsl2?
                     wslg?
                     core-go-path
                     rttime-limit)
  runtime-env?
  (version runtime-env-version)
  (guile-version runtime-env-guile-version)
  (guile-effective-version runtime-env-guile-effective-version)
  (gc-backend runtime-env-gc-backend)
  (whippet? runtime-env-whippet?)
  (kernel-abi runtime-env-kernel-abi)
  (wsl2? runtime-env-wsl2?)
  (wslg? runtime-env-wslg?)
  (core-go-path runtime-env-core-go-path)
  (rttime-limit runtime-env-rttime-limit))

(define (whippet?)
  (gm-kernel-whippet?))

(define (gc-backend)
  (if (gm-kernel-whippet?) 'whippet 'bdw-gc))

(define (monotonic-ns)
  (gm-monotonic-ns))

(define (monotonic-ms)
  (quotient (gm-monotonic-ns) 1000000))

(define (monotonic-seconds)
  (/ (gm-monotonic-ns) 1000000000.0))

(define (continuation-barrier-error? ex)
  (and (exception? ex)
       (exception-with-message? ex)
       (let ((msg (exception-message ex)))
         (and (string? msg)
              (ascii-contains-ci? msg "continuation barrier")))))

(define (non-empty-env? name)
  (let ((val (getenv name)))
    (and (string? val) (> (string-length val) 0))))

(define (read-proc-file path)
  (false-if-exception
   (call-with-input-file path
     (lambda (port)
       (let loop ((n 0) (acc '()))
         (if (>= n 512)
             (list->string (reverse acc))
             (let ((ch (read-char port)))
               (if (eof-object? ch)
                   (list->string (reverse acc))
                   (loop (+ n 1) (cons ch acc))))))))))

(define (wsl2?)
  (or (file-exists? "/dev/dxg")
      (non-empty-env? "WSL_DISTRO_NAME")
      (let ((rel (read-proc-file "/proc/sys/kernel/osrelease")))
        (and (string? rel)
             (or (ascii-contains-ci? rel "wsl")
                 (ascii-contains-ci? rel "microsoft-standard"))))))

(define (wslg?)
  (and (wsl2?)
       (file-exists? "/mnt/wslg")
       (or (non-empty-env? "WAYLAND_DISPLAY")
           (non-empty-env? "WSL_INTEROP"))))

(define (ascii-letter? ch)
  (or (and (char>=? ch #\a) (char<=? ch #\z))
      (and (char>=? ch #\A) (char<=? ch #\Z))))

(define (wsl-9p-path? path)
  (and (string? path)
       (>= (string-length path) 6)
       (string-prefix? "/mnt/" path)
       (ascii-letter? (string-ref path 5))
       (or (= (string-length path) 6)
           (char=? (string-ref path 6) #\/))))

;; Linux RLIMIT_RTTIME is resource 15. Do not pass Guile's 'rttime symbol:
;; through Guile 3.0.11 it resolves to the wrong resource.
(define %linux-rlimit-rttime 15)

(define (current-rttime-limit)
  (false-if-exception
   (call-with-values
     (lambda () (getrlimit %linux-rlimit-rttime))
     (lambda (soft _hard)
       (and (integer? soft) (exact? soft) (>= soft 0) soft)))))

(define (rttime-limit-zero?)
  (let ((lim (current-rttime-limit)))
    (and (integer? lim) (zero? lim))))

(define* (warn-if-zero-rttime-limit! #:optional
                                     (port (current-warning-port))
                                     (limit (current-rttime-limit)))
  (unless (output-port? port)
    (raise-assertion-error
     'warn-if-zero-rttime-limit!
     (format #f "port must be an output port, got ~s" port)))
  (unless (or (not limit)
              (and (integer? limit) (exact? limit) (>= limit 0)))
    (raise-assertion-error
     'warn-if-zero-rttime-limit!
     (format #f "limit must be #f or non-negative exact integer, got ~s" limit)))
  (if (and (integer? limit) (zero? limit))
      (begin
        (display
         (string-append
          "=====================================================================\n"
          "warning: guixmacs is starting with RLIMIT_RTTIME=0.\n"
          "Fibers preemption timers may cause Linux to SIGKILL this process\n"
          "(commonly inherited from PipeWire/rtkit).\n"
          "Mitigation: run with `prlimit --rttime=unlimited guixmacs ...`\n"
          "or adjust your limits.conf / PipeWire rtkit configuration.\n"
          "=====================================================================\n")
         port)
        (force-output port)
        #t)
      #f))

(define (detect-runtime-env)
  (let ((w2 (wsl2?)))
    (%make-runtime-env (gm-kernel-version)
                       (version)
                       (effective-version)
                       (gc-backend)
                       (whippet?)
                       (gm-kernel-abi-version)
                       w2
                       (and w2
                            (file-exists? "/mnt/wslg")
                            (or (non-empty-env? "WAYLAND_DISPLAY")
                                (non-empty-env? "WSL_INTEROP")))
                       (getenv "GUIXMACS_CORE_GO")
                       (current-rttime-limit))))

(define (format-runtime-summary env)
  (let ((rttime (runtime-env-rttime-limit env)))
    (string-append
     (format #f "guixmacs ~a~%" (runtime-env-version env))
     (format #f "  guile:      ~a (effective ~a)~%"
             (runtime-env-guile-version env)
             (runtime-env-guile-effective-version env))
     (format #f "  gc:         ~a~%" (runtime-env-gc-backend env))
     (format #f "  kernel-abi: ~a~%" (runtime-env-kernel-abi env))
     (format #f "  platform:   ~a~%"
             (cond
              ((runtime-env-wslg? env) "wsl2+wslg")
              ((runtime-env-wsl2? env) "wsl2")
              (else "linux")))
     (format #f "  rttime:     ~a~%"
             (cond
              ((not rttime) "unlimited")
              ((zero? rttime) "0 us (WARNING: Fibers preemption risk)")
              (else (format #f "~a us" rttime))))
     (format #f "  core.go:    ~a"
             (or (runtime-env-core-go-path env) "<default>")))))
