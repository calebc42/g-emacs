;;; guixmacs --- Runtime environment & WSL2/WSLg capability detection
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs env)
  #:use-module (srfi srfi-9)
  #:use-module ((srfi srfi-13) #:select (string-contains-ci))
  #:use-module (ice-9 textual-ports)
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

(define (non-empty-env? name)
  (let ((val (getenv name)))
    (and (string? val) (> (string-length val) 0))))

(define (read-proc-version)
  (false-if-exception
   (call-with-input-file "/proc/version" get-string-all)))

(define (wsl2?)
  (or (file-exists? "/dev/dxg")
      (non-empty-env? "WSL_DISTRO_NAME")
      (let ((pv (read-proc-version)))
        (and (string? pv)
             (or (and (string-contains-ci pv "microsoft") #t)
                 (and (string-contains-ci pv "wsl") #t))))))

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
