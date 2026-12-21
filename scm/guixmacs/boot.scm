;;; guixmacs --- Top-level Scheme boot entry point (zero eager Fibers import)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs boot)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs env)
  #:autoload (system repl repl) (start-repl)
  #:export (%expected-kernel-abi
            guixmacs-main))

(define %expected-kernel-abi 1)

(define (print-version)
  (format #t "guixmacs ~a (Guile ~a, ~a, kernel-abi ~a)~%"
          (gm-kernel-version)
          (effective-version)
          (gc-backend)
          (gm-kernel-abi-version)))

(define (print-help)
  (display
   (string-append
    "Usage: guixmacs [OPTION]\n"
    "\n"
    "Milestone 0 CLI options:\n"
    "  --boot-probe            Verify core.go & kernel ABI and exit immediately\n"
    "  --boot-probe=verbose    Print boot probe diagnostics and exit\n"
    "  --version               Print version, Guile, GC backend, and ABI\n"
    "  --info                  Print full runtime & platform capability summary\n"
    "  --eval EXPR             Evaluate Scheme expression(s) in (guile-user)\n"
    "  --run-script FILE ...   Execute Scheme script in (guile-user)\n"
    "  --repl                  Start interactive Guile REPL in (guile-user)\n"
    "  -h, --help              Display this help message\n")))

(define (eval-all-in-user-module expr-str)
  (save-module-excursion
   (lambda ()
     (set-current-module (resolve-module '(guile-user)))
     (call-with-input-string expr-str
       (lambda (port)
         (let loop ()
           (let ((form (read port)))
             (unless (eof-object? form)
               (eval form (current-module))
               (loop)))))))))

(define (run-script-in-user-module file rest-args)
  (save-module-excursion
   (lambda ()
     (set-current-module (resolve-module '(guile-user)))
     (set-program-arguments (cons file rest-args))
     (primitive-load file))))

(define (run-repl-in-user-module)
  (save-module-excursion
   (lambda ()
     (set-current-module (resolve-module '(guile-user)))
     (start-repl))))

(define (guixmacs-main args)
  (let ((abi (gm-kernel-abi-version)))
    (unless (= abi %expected-kernel-abi)
      (format (current-error-port)
              "guixmacs: kernel ABI mismatch: expected ~a, got ~a~%"
              %expected-kernel-abi abi)
      (exit 3)))
  (let ((rest (if (pair? args) (cdr args) '())))
    (cond
     ((null? rest)
      (print-version)
      (display "Milestone 0 kernel spine ready (run with --help for options).\n")
      0)
     ((and (null? (cdr rest)) (string=? (car rest) "--boot-probe"))
      0)
     ((and (null? (cdr rest)) (string=? (car rest) "--boot-probe=verbose"))
      (format #t "boot-probe ok: guixmacs ~a (Guile ~a, ~a, abi ~a)~%"
              (gm-kernel-version)
              (effective-version)
              (gc-backend)
              (gm-kernel-abi-version))
      0)
     ((and (null? (cdr rest)) (string=? (car rest) "--version"))
      (print-version)
      0)
     ((and (null? (cdr rest)) (string=? (car rest) "--info"))
      (display (format-runtime-summary (detect-runtime-env)))
      (newline)
      0)
     ((and (null? (cdr rest))
           (or (string=? (car rest) "--help")
               (string=? (car rest) "-h")))
      (print-help)
      0)
     ((and (string=? (car rest) "--eval")
           (pair? (cdr rest))
           (null? (cddr rest)))
      (eval-all-in-user-module (cadr rest))
      0)
     ((and (string=? (car rest) "--run-script")
           (pair? (cdr rest)))
      (run-script-in-user-module (cadr rest) (cddr rest))
      0)
     ((and (null? (cdr rest)) (string=? (car rest) "--repl"))
      (run-repl-in-user-module)
      0)
     (else
      (format (current-error-port)
              "guixmacs: unrecognized or malformed arguments: ~s~%"
              rest)
      (format (current-error-port) "Try 'guixmacs --help' for usage.~%")
      2))))
