;;; guixmacs --- Runtime environment, monotonic clock, and WSL2/WSLg detection
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs env)
  #:use-module (srfi srfi-9)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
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
            whippet?
            gc-backend
            monotonic-ns
            monotonic-ms
            monotonic-seconds
            continuation-barrier-error?
            wsl2?
            wslg?
            wsl-9p-path?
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
                     core-go-path)
  runtime-env?
  (version runtime-env-version)
  (guile-version runtime-env-guile-version)
  (guile-effective-version runtime-env-guile-effective-version)
  (gc-backend runtime-env-gc-backend)
  (whippet? runtime-env-whippet?)
  (kernel-abi runtime-env-kernel-abi)
  (wsl2? runtime-env-wsl2?)
  (wslg? runtime-env-wslg?)
  (core-go-path runtime-env-core-go-path))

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

(define (ascii-downcase ch)
  (if (and (char>=? ch #\A) (char<=? ch #\Z))
      (integer->char (+ (char->integer ch) 32))
      ch))

(define (ascii-contains-ci? haystack needle)
  (let ((hlen (string-length haystack))
        (nlen (string-length needle)))
    (cond
     ((= nlen 0) #t)
     ((> nlen hlen) #f)
     (else
      (let ((limit (- hlen nlen)))
        (let outer ((i 0))
          (cond
           ((> i limit) #f)
           ((let inner ((j 0))
              (cond
               ((= j nlen) #t)
               ((char=? (ascii-downcase (string-ref haystack (+ i j)))
                        (ascii-downcase (string-ref needle j)))
                (inner (+ j 1)))
               (else #f)))
            #t)
           (else (outer (+ i 1))))))))))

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
                       (getenv "GUIXMACS_CORE_GO"))))

(define (format-runtime-summary env)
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
   (format #f "  core.go:    ~a"
           (or (runtime-env-core-go-path env) "<default>"))))
