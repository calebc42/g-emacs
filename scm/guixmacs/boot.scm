;;; guixmacs --- Top-level Scheme boot entry point (zero eager Fibers import)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs boot)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs env)
  #:use-module ((guixmacs result) #:select (ok? ok-value err-error))
  #:autoload (guixmacs repl) (run-interactive-repl
                              run-repl-daemon
                              run-repl-client
                              run-repl-oneshot)
  #:autoload (guixmacs app tty) (tty-cli-config-socket-path
                                 tty-cli-config-listen?
                                 tty-cli-config-theme
                                 tty-cli-config-eval-exprs
                                 tty-cli-config-file-specs
                                 parse-tty-cli-args
                                 run-tty-workbench)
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
    "  --connect [--socket PATH] --eval EXPR [--module MOD] [--sexp]\n"
    "                          Evaluate EXPR once on a running daemon and exit\n"
    "  --rpc [--socket PATH] METHOD [PARAMS-SEXP]\n"
    "                          Invoke one-shot RPC method on a running daemon\n"
    "  -h, --help              Display this help message\n"
    "\n"
    "Milestone 2 Terminal UI (-nw) options:\n"
    "  -nw, --no-window-system [--listen | --socket PATH] [--theme dark|light]\n"
    "                          [--eval EXPR]... [--] [+LINE[:COL]] [FILE...]\n"
    "                          Launch interactive Compose terminal editor\n")))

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

(define (parse-single-datum str)
  "Read exactly one S-expression datum from STR; return `(values #t datum)' or `(values #f #f)'."
  (catch #t
    (lambda ()
      (call-with-input-string str
        (lambda (port)
          (let ((first (read port)))
            (if (eof-object? first)
                (values #f #f)
                (let ((second (read port)))
                  (if (eof-object? second)
                      (values #t first)
                      (values #f #f))))))))
    (lambda _args (values #f #f))))

(define (valid-module-list? x)
  (and (pair? x)
       (list? x)
       (let loop ((xs x))
         (or (null? xs)
             (and (symbol? (car xs)) (loop (cdr xs)))))))

(define (valid-rpc-method-sym? x)
  (and (symbol? x)
       (let* ((s (symbol->string x))
              (slash (string-index s #\/)))
         (and slash
              (> slash 0)
              (< (+ slash 1) (string-length s))))))

(define (parse-connect-args tail initial-sock)
  "Parse `--connect' arguments.
Returns `(values valid? sock eval-expr module sexp?)'."
  (let loop ((xs tail) (sock initial-sock) (eval-expr #f) (mod '(guile-user)) (mod-set? #f) (sexp? #f))
    (if (null? xs)
        (if (and (not eval-expr) (or mod-set? sexp?))
            (values #f #f #f #f #f)
            (values #t sock eval-expr mod sexp?))
        (let ((a (car xs)))
          (cond
           ((string=? a "--socket")
            (if (and (not sock) (pair? (cdr xs)) (> (string-length (cadr xs)) 0))
                (loop (cddr xs) (cadr xs) eval-expr mod mod-set? sexp?)
                (values #f #f #f #f #f)))
           ((and (>= (string-length a) 9) (string=? (substring a 0 9) "--socket="))
            (let ((v (substring a 9)))
              (if (and (not sock) (> (string-length v) 0))
                  (loop (cdr xs) v eval-expr mod mod-set? sexp?)
                  (values #f #f #f #f #f))))
           ((string=? a "--eval")
            (if (and (not eval-expr) (pair? (cdr xs)))
                (loop (cddr xs) sock (cadr xs) mod mod-set? sexp?)
                (values #f #f #f #f #f)))
           ((and (>= (string-length a) 7) (string=? (substring a 0 7) "--eval="))
            (if (not eval-expr)
                (loop (cdr xs) sock (substring a 7) mod mod-set? sexp?)
                (values #f #f #f #f #f)))
           ((string=? a "--module")
            (if (and (not mod-set?) (pair? (cdr xs)))
                (call-with-values (lambda () (parse-single-datum (cadr xs)))
                  (lambda (ok? d)
                    (if (and ok? (valid-module-list? d))
                        (loop (cddr xs) sock eval-expr d #t sexp?)
                        (values #f #f #f #f #f))))
                (values #f #f #f #f #f)))
           ((and (>= (string-length a) 9) (string=? (substring a 0 9) "--module="))
            (if (not mod-set?)
                (call-with-values (lambda () (parse-single-datum (substring a 9)))
                  (lambda (ok? d)
                    (if (and ok? (valid-module-list? d))
                        (loop (cdr xs) sock eval-expr d #t sexp?)
                        (values #f #f #f #f #f))))
                (values #f #f #f #f #f)))
           ((string=? a "--sexp")
            (loop (cdr xs) sock eval-expr mod mod-set? #t))
           ((and (not sock) (> (string-length a) 0) (not (char=? (string-ref a 0) #\-)))
            (loop (cdr xs) a eval-expr mod mod-set? sexp?))
           (else
            (values #f #f #f #f #f)))))))

(define (parse-rpc-args tail)
  "Parse `--rpc [--socket PATH] METHOD [PARAMS-SEXP]'.
Returns `(values valid? sock method params)'."
  (let loop ((xs tail) (sock #f) (pos '()))
    (if (null? xs)
        (let ((args (reverse pos)))
          (cond
           ((or (null? args) (> (length args) 2))
            (values #f #f #f #f))
           (else
            (call-with-values (lambda () (parse-single-datum (car args)))
              (lambda (mok? m)
                (if (not (and mok? (valid-rpc-method-sym? m)))
                    (values #f #f #f #f)
                    (if (null? (cdr args))
                        (values #t sock m '())
                        (call-with-values (lambda () (parse-single-datum (cadr args)))
                          (lambda (pok? p)
                            (if pok?
                                (values #t sock m p)
                                (values #f #f #f #f)))))))))))
        (let ((a (car xs)))
          (cond
           ((string=? a "--socket")
            (if (and (not sock) (pair? (cdr xs)) (> (string-length (cadr xs)) 0))
                (loop (cddr xs) (cadr xs) pos)
                (values #f #f #f #f)))
           ((and (>= (string-length a) 9) (string=? (substring a 0 9) "--socket="))
            (let ((v (substring a 9)))
              (if (and (not sock) (> (string-length v) 0))
                  (loop (cdr xs) v pos)
                  (values #f #f #f #f))))
           ((and (> (string-length a) 0) (char=? (string-ref a 0) #\-))
            (values #f #f #f #f))
           (else
            (loop (cdr xs) sock (cons a pos))))))))

(define (has-nw-flag? args)
  (let loop ((xs args))
    (cond
     ((null? xs) #f)
     ((string=? (car xs) "--") #f)
     ((or (string=? (car xs) "-nw")
          (string=? (car xs) "--no-window-system"))
      #t)
     (else (loop (cdr xs))))))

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
     ((has-nw-flag? rest)
      (let ((pres (parse-tty-cli-args rest)))
        (if (ok? pres)
            (let ((cfg (ok-value pres)))
              (run-tty-workbench #:socket-path (tty-cli-config-socket-path cfg)
                                 #:listen? (tty-cli-config-listen? cfg)
                                 #:theme (tty-cli-config-theme cfg)
                                 #:eval-exprs (tty-cli-config-eval-exprs cfg)
                                 #:file-specs (tty-cli-config-file-specs cfg)))
            (begin
              (format (current-error-port) "guixmacs: ~a~%" (err-error pres))
              2))))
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
     ((or (string=? (car rest) "--connect")
          (and (>= (string-length (car rest)) 10)
               (string=? (substring (car rest) 0 10) "--connect=")))
      (let* ((inline-sock (if (string=? (car rest) "--connect")
                              #f
                              (substring (car rest) 10)))
             (bad-inline? (and inline-sock (string-null? inline-sock))))
        (if bad-inline?
            (begin
              (format (current-error-port)
                      "guixmacs: malformed --connect arguments: ~s~%" rest)
              2)
            (call-with-values (lambda () (parse-connect-args (cdr rest) inline-sock))
              (lambda (valid? sock eval-expr mod sexp?)
                (cond
                 ((not valid?)
                  (format (current-error-port)
                          "guixmacs: malformed --connect arguments: ~s~%" rest)
                  2)
                 (eval-expr
                  (run-repl-oneshot #:socket-path sock
                                    #:mode 'eval
                                    #:code eval-expr
                                    #:module mod
                                    #:sexp? sexp?))
                 (else
                  (run-repl-client #:socket-path sock))))))))
     ((string=? (car rest) "--rpc")
      (call-with-values (lambda () (parse-rpc-args (cdr rest)))
        (lambda (valid? sock method params)
          (if valid?
              (run-repl-oneshot #:socket-path sock
                                #:mode 'rpc
                                #:method method
                                #:params params)
              (begin
                (format (current-error-port)
                        "guixmacs: malformed --rpc arguments: ~s~%" rest)
                2)))))
     (else
      (format (current-error-port)
              "guixmacs: unrecognized or malformed arguments: ~s~%"
              rest)
      (format (current-error-port) "Try 'guixmacs --help' for usage.~%")
      2))))
