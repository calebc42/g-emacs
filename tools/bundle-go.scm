;;; guixmacs --- Deterministic single-file core.go ELF bytecode bundler
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (ice-9 ftw)
             (ice-9 textual-ports)
             (srfi srfi-1)
             (system base compile))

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
      (lambda (_name _stat _acc) #t)
      (lambda (name _stat acc)
        (if (string-suffix? ".scm" name)
            (cons (if (string-prefix? prefix name)
                      (substring name plen)
                      name)
                  acc)
            acc))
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

(define (write-combined-source manifest-entries scm-dir combined-path)
  (let ((root (strip-trailing-slashes scm-dir)))
    (call-with-output-file combined-path
      (lambda (out)
        (display ";;; Auto-generated consolidated guixmacs core bundle\n" out)
        (for-each
         (lambda (rel)
           (let* ((full (string-append root "/" rel))
                  (src (call-with-input-file full get-string-all)))
             (format out "\n;; === ~a ===\n" rel)
             (display src out)
             (unless (or (string-null? src)
                         (char=? (string-ref src (- (string-length src) 1)) #\newline))
               (newline out))))
         manifest-entries)))))

(define (safe-delete! path)
  (when (file-exists? path)
    (false-if-exception (delete-file path))))

(define (bundle-core! manifest-path scm-dir output-go)
  (let* ((entries (read-manifest manifest-path))
         (combined-path (string-append output-go ".combined.scm"))
         (tmp-go (string-append output-go ".tmp")))
    (validate-manifest-completeness entries scm-dir)
    (dynamic-wind
      (lambda () #f)
      (lambda ()
        (write-combined-source entries scm-dir combined-path)
        (let ((warnings
               (call-with-output-string
                 (lambda (wport)
                   (parameterize ((current-warning-port wport))
                     (compile-file combined-path
                                   #:output-file tmp-go
                                   #:optimization-level 2
                                   #:opts (list #:warnings
                                                '(arity-mismatch
                                                  unbound-variable
                                                  unused-variable
                                                  shadowed-toplevel))))))))
          (unless (string-null? warnings)
            (display warnings (current-error-port))
            (fail "failing due to compiler warnings"))
          (rename-file tmp-go output-go)
          (format #t "bundle-go: bundled ~a modules -> ~a~%"
                  (length entries) output-go)))
      (lambda ()
        (safe-delete! combined-path)
        (safe-delete! tmp-go)))))

(let ((args (cdr (command-line))))
  (unless (= (length args) 3)
    (fail "usage: bundle-go.scm <manifest.scm> <scm-dir> <output.go>"))
  (apply bundle-core! args))
