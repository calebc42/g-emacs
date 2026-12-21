;;; guixmacs --- Deterministic single-file core.go ELF bytecode bundler
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (ice-9 ftw)
             (ice-9 ports)
             (ice-9 receive)
             (srfi srfi-1)
             (system base compile)
             (system base language))

(fluid-set! %default-port-encoding "UTF-8")

(define (fail fmt . args)
  (apply format (current-error-port) (string-append "bundle-go: " fmt "~%") args)
  (exit 1))

(define (strip-trailing-slashes dir)
  (let loop ((s dir))
    (if (and (> (string-length s) 1)
             (char=? (string-ref s (- (string-length s) 1)) #\/))
        (loop (substring s 0 (- (string-length s) 1)))
        s)))

(define (read-manifest manifest-path)
  (unless (file-exists? manifest-path)
    (fail "manifest not found: ~a" manifest-path))
  (let ((entries (call-with-input-file manifest-path read)))
    (unless (and (list? entries)
                 (not (null? entries))
                 (every string? entries))
      (fail "manifest ~a must contain a non-empty list of relative .scm path strings"
            manifest-path))
    (let loop ((rest entries) (seen '()))
      (when (pair? rest)
        (when (member (car rest) seen)
          (fail "duplicate entry in ~a: ~a" manifest-path (car rest)))
        (loop (cdr rest) (cons (car rest) seen))))
    entries))

(define (discover-scm-files scm-dir)
  (let* ((root (strip-trailing-slashes scm-dir))
         (prefix (string-append root "/"))
         (plen (string-length prefix))
         (pkg-root (string-append root "/guixmacs")))
    (unless (file-exists? pkg-root)
      (fail "source root not found: ~a" pkg-root))
    (sort
     (file-system-fold
      (lambda (name _stat _acc)
        (or (string=? name pkg-root)
            (not (string-prefix? "." (basename name)))))
      (lambda (name _stat acc)
        (let ((base (basename name)))
          (if (and (not (string-prefix? "." base))
                   (string-suffix? ".scm" base))
              (cons (if (string-prefix? prefix name)
                        (substring name plen)
                        name)
                    acc)
              acc)))
      (lambda (_name _stat acc) acc)
      (lambda (_name _stat acc) acc)
      (lambda (_name _stat acc) acc)
      (lambda (name _stat errno _acc)
        (fail "failed to scan ~a (errno ~a)" name errno))
      '()
      pkg-root)
     string<?)))

(define (validate-manifest-completeness manifest-entries scm-dir)
  (let ((root (strip-trailing-slashes scm-dir))
        (on-disk (discover-scm-files scm-dir)))
    (for-each
     (lambda (rel)
       (let ((full (string-append root "/" rel)))
         (unless (file-exists? full)
           (fail "manifest entry missing on disk: ~a" full))))
     manifest-entries)
    (let ((unlisted (lset-difference string=? on-disk manifest-entries)))
      (unless (null? unlisted)
        (fail "unmanifested .scm files under ~a/guixmacs: ~s" root unlisted)))))

(define (compile-manifest-to-bytecode manifest-entries scm-dir)
  (let* ((root (strip-trailing-slashes scm-dir))
         (from (lookup-language 'scheme))
         (joint (lookup-language 'tree-il))
         (to (lookup-language 'bytecode))
         (opts (list #:to-file? #t
                     #:warnings '(arity-mismatch
                                  unbound-variable
                                  unused-variable
                                  shadowed-toplevel)))
         (compile1 (compute-compiler from joint 2 (default-warning-level) opts))
         (reader (language-reader from))
         (joiner (language-joiner joint)))
    (let flp ((rest manifest-entries) (exps '()) (last-env #f))
      (if (null? rest)
          (begin
            (when (null? exps)
              (fail "no expressions compiled from manifest"))
            (let* ((final-env (or last-env (default-environment joint)))
                   (joined (joiner (reverse exps) final-env)))
              (compile joined
                       #:from joint
                       #:to to
                       #:env final-env
                       #:optimization-level 2
                       #:opts opts)))
          (let* ((rel (car rest))
                 (full (string-append root "/" rel)))
            (receive (exps* env*)
                (call-with-input-file full
                  (lambda (in)
                    (set-port-encoding! in "UTF-8")
                    (set-port-filename! in rel)
                    (let rlp ((exps exps)
                              (env last-env)
                              (cenv (default-environment from)))
                      (let ((form (reader in cenv)))
                        (if (eof-object? form)
                            (values exps env)
                            (receive (exp env* cenv*) (compile1 form cenv)
                              (rlp (cons exp exps) env* cenv*)))))))
              (flp (cdr rest) exps* env*)))))))

(define (safe-delete! path)
  (when (file-exists? path)
    (false-if-exception (delete-file path))))

(define (bundle-core! manifest-path scm-dir output-go)
  (let* ((entries (read-manifest manifest-path))
         (tmp-go (string-append output-go ".tmp"))
         (printer (language-printer (lookup-language 'bytecode))))
    (validate-manifest-completeness entries scm-dir)
    (dynamic-wind
      (lambda () #f)
      (lambda ()
        (let* ((bytecode #f)
               (warnings
                (call-with-output-string
                  (lambda (wport)
                    (parameterize ((current-warning-port wport))
                      (set! bytecode (compile-manifest-to-bytecode entries scm-dir)))))))
          (unless (string-null? warnings)
            (display warnings (current-error-port))
            (fail "failing due to compiler warnings"))
          (call-with-port (open-file tmp-go "wb")
            (lambda (out)
              (printer bytecode out)))
          (rename-file tmp-go output-go)
          (format #t "bundle-go: bundled ~a modules -> ~a~%"
                  (length entries) output-go)))
      (lambda ()
        (safe-delete! tmp-go)))))

(let ((args (cdr (command-line))))
  (unless (= (length args) 3)
    (fail "usage: bundle-go.scm <manifest.scm> <scm-dir> <output.go>"))
  (apply bundle-core! args))
