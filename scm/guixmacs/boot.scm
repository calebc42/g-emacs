;;; guixmacs --- Top-level Scheme boot entry point (zero eager Fibers import)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs boot)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs env)
  #:autoload (guixmacs repl) (run-interactive-repl
                              run-repl-daemon
                              run-repl-client)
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
    "  --repl [--socket PATH | --socket=PATH]\n"
    "                          Start concurrent Fibers REPL (optional Unix socket)\n"
    "  --daemon [--socket PATH | --socket=PATH]\n"
    "                          Start headless Unix-socket S-exp RPC REPL daemon\n"
    "  --connect [--socket PATH | --socket=PATH | PATH]\n"
    "                          Attach interactive client to a running daemon\n"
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

(define (parse-optional-socket-flag tail allow-positional?)
  ;; Returns (values #t socket-path-or-#f) or (values #f #f) on malformed args.
  (cond
   ((null? tail)
    (values #t #f))
   ((and (string=? (car tail) "--socket")
         (pair? (cdr tail))
         (null? (cddr tail))
         (> (string-length (cadr tail)) 0))
    (values #t (cadr tail)))
   ((and (null? (cdr tail))
         (> (string-length (car tail)) 9)
         (string=? (substring (car tail) 0 9) "--socket="))
    (values #t (substring (car tail) 9)))
   ((and allow-positional?
         (null? (cdr tail))
         (> (string-length (car tail)) 0)
         (not (char=? (string-ref (car tail) 0) #\-)))
    (values #t (car tail)))
   (else
    (values #f #f))))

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
     ((string=? (car rest) "--repl")
      (call-with-values (lambda () (parse-optional-socket-flag (cdr rest) #f))
        (lambda (valid? sock)
          (if valid?
              (run-interactive-repl #:socket-path sock)
              (begin
                (format (current-error-port)
                        "guixmacs: malformed --repl arguments: ~s~%" rest)
                2)))))
     ((string=? (car rest) "--daemon")
      (call-with-values (lambda () (parse-optional-socket-flag (cdr rest) #f))
        (lambda (valid? sock)
          (if valid?
              (run-repl-daemon #:socket-path sock)
              (begin
                (format (current-error-port)
                        "guixmacs: malformed --daemon arguments: ~s~%" rest)
                2)))))
     ((string=? (car rest) "--connect")
      (call-with-values (lambda () (parse-optional-socket-flag (cdr rest) #t))
        (lambda (valid? sock)
          (if valid?
              (run-repl-client #:socket-path sock)
              (begin
                (format (current-error-port)
                        "guixmacs: malformed --connect arguments: ~s~%" rest)
                2)))))
     (else
      (format (current-error-port)
              "guixmacs: unrecognized or malformed arguments: ~s~%"
              rest)
      (format (current-error-port) "Try 'guixmacs --help' for usage.~%")
      2))))
