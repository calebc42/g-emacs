;;; guixmacs --- Deterministic single-file core.go ELF bytecode bundler
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Compiles each manifest module independently to an ELF bytecode image with
;;; authentic `guixmacs/<path>.scm' source locations (INV-B4), then links a
;;; single mmap'd `core.go' driver that loads each embedded `.rodata' ELF image
;;; zero-copy via `(system vm loader) load-thunk-from-memory'. This scales
;;; linearly O(sum |m_i|) on both Guile 3.0.11 and Guile 4.0 Whippet.

(use-modules (rnrs io ports)
             (ice-9 ftw)
             (ice-9 ports)
             (ice-9 receive)
             (srfi srfi-1)
             (system base compile)
             (system base language))

(fluid-set! %default-port-encoding "UTF-8")

(primitive-load (string-append (dirname (current-filename)) "/manifest-lib.scm"))

(define fail (make-tool-fail "bundle-go"))

(define (compile-manifest-to-bytecode manifest-entries scm-dir)
  (let* ((root (strip-trailing-slashes scm-dir))
         (from (lookup-language 'scheme))
         (joint (lookup-language 'tree-il))
         (to (lookup-language 'bytecode))
         (printer (language-printer to))
         (warning-types '(arity-mismatch
                          unbound-variable
                          unused-variable
                          shadowed-toplevel
                          format))
         (opts (list #:to-file? #t #:warnings warning-types))
         (compile1 (compute-compiler from joint 2 (default-warning-level) opts))
         (analyze1 ((language-analyzer joint) (default-warning-level) warning-types))
         (lower1 ((language-lowerer joint) 2 opts))
         (reader (language-reader from))
         (joiner (language-joiner joint)))
    (let flp ((rest manifest-entries) (mod-bvs '()) (last-env #f))
      (if (null? rest)
          (begin
            (when (null? mod-bvs)
              (fail "no expressions compiled from manifest"))
            (let ((driver-form
                   `(let ((load-mem (@ (system vm loader) load-thunk-from-memory)))
                      ,@(map (lambda (bv) `((load-mem ,bv))) (reverse mod-bvs)))))
              (compile driver-form
                       #:from from
                       #:to to
                       #:optimization-level 2
                       #:opts '(#:to-file? #t #:warnings ()))))
          (let* ((rel (car rest))
                 (full (string-append root "/" rel)))
            (receive (fexps env*)
                (call-with-input-file full
                  (lambda (in)
                    (set-port-encoding! in "UTF-8")
                    (set-port-filename! in rel)
                    (let rlp ((fexps '())
                              (env last-env)
                              (cenv (default-environment from)))
                      (let ((form (reader in cenv)))
                        (if (eof-object? form)
                            (values (reverse fexps) env)
                            (receive (exp env* cenv*) (compile1 form cenv)
                              (rlp (cons exp fexps) env* cenv*)))))))
              (let* ((menv (or env* (default-environment joint)))
                     (mtil (joiner fexps menv)))
                (analyze1 mtil menv)
                (let ((bc (compile (lower1 mtil menv)
                                   #:from joint
                                   #:to to
                                   #:env menv
                                   #:optimization-level 2
                                   #:opts '(#:to-file? #t #:warnings ()))))
                  (call-with-values (lambda () (open-bytevector-output-port))
                    (lambda (port get-bv)
                      (printer bc port)
                      (flp (cdr rest) (cons (get-bv) mod-bvs) menv)))))))))))

(define (bundle-core! manifest-path scm-dir output-go)
  (let* ((entries (read-manifest manifest-path fail))
         (tmp-go (string-append output-go ".tmp"))
         (printer (language-printer (lookup-language 'bytecode))))
    (validate-manifest-completeness entries scm-dir fail)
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
