;;; guixmacs --- Strict warning-as-error atomic per-module .go compiler
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (system base compile))

(fluid-set! %default-port-encoding "UTF-8")

(define (fail fmt . args)
  (apply format (current-error-port)
         (string-append "compile-go: " fmt "~%")
         args)
  (exit 1))

(define (safe-delete! path)
  (when (file-exists? path)
    (false-if-exception (delete-file path))))

(define (compile-strict! in-scm out-go)
  (let ((tmp-go (string-append out-go ".tmp." (number->string (getpid)))))
    (dynamic-wind
      (lambda () #f)
      (lambda ()
        (let ((warnings
               (call-with-output-string
                 (lambda (wport)
                   (parameterize ((current-warning-port wport))
                     (compile-file in-scm
                                   #:output-file tmp-go
                                   #:optimization-level 2
                                   #:opts '(#:warnings (arity-mismatch
                                                        unbound-variable
                                                        unused-variable
                                                        shadowed-toplevel))))))))
          (unless (string-null? warnings)
            (display warnings (current-error-port))
            (fail "failing due to compiler warnings in ~a" in-scm))
          (rename-file tmp-go out-go)
          (format #t "wrote `~a'~%" out-go)))
      (lambda ()
        (safe-delete! tmp-go)))))

(let ((args (cdr (command-line))))
  (unless (= (length args) 2)
    (fail "usage: compile-go.scm <input.scm> <output.go>"))
  (apply compile-strict! args))
