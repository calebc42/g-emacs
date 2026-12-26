;;; guixmacs --- Clean-slate Guile Scheme Emacs
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs packages guixmacs)
  #:use-module ((guix licenses) #:prefix license:)
  #:use-module (gnu packages guile)
  #:use-module (gnu packages libunistring)
  #:use-module (gnu packages pkg-config)
  #:use-module (guix build-system gnu)
  #:use-module (guix gexp)
  #:use-module (guix packages)
  #:use-module (guix utils)
  #:use-module (guixmacs packages guile-whippet)
  #:use-module (guixmacs packages tree-sitter)
  #:use-module (srfi srfi-1)
  #:export (make-guixmacs-package
            guixmacs
            guixmacs-whippet))

(define (safe-canonicalize path)
  (and (string? path)
       (file-exists? path)
       (false-if-exception (canonicalize-path path))))

(define (guixmacs-source-root? dir)
  (and (string? dir)
       (not (string=? dir "/"))
       (not (string=? dir "/gnu/store"))
       (file-exists? (string-append dir "/Makefile"))
       (file-exists? (string-append dir "/c/launcher/main.c"))
       (file-exists? (string-append dir "/scm/manifest.scm"))))

(define %guixmacs-module-file
  (or (current-filename)
      "guixmacs/packages/guixmacs.scm"))

(define (resolve-guixmacs-source-dir)
  (let* ((env-dir (safe-canonicalize (getenv "GUIXMACS_SOURCE_DIR")))
         (mod-file (or (safe-canonicalize %guixmacs-module-file)
                       (safe-canonicalize
                        (search-path %load-path "guixmacs/packages/guixmacs.scm"))))
         (chan-root (and mod-file (dirname (dirname (dirname mod-file)))))
         (parent-root (and chan-root
                           (string=? (basename chan-root) "guix")
                           (dirname chan-root)))
         (cwd (safe-canonicalize (getcwd))))
    (cond
     ((guixmacs-source-root? env-dir) env-dir)
     ((guixmacs-source-root? chan-root) chan-root)
     ((guixmacs-source-root? parent-root) parent-root)
     ((guixmacs-source-root? cwd) cwd)
     (else #f))))

(define (make-guixmacs-source-predicate root-dir)
  (let ((prefix (string-append root-dir "/")))
    (lambda (file _stat)
      (let* ((rel (if (string-prefix? prefix file)
                      (substring file (string-length prefix))
                      file))
             (base (basename file)))
        (not (or (string=? rel ".git")
                 (string-prefix? ".git/" rel)
                 (string=? rel "build")
                 (string-prefix? "build/" rel)
                 (string=? rel "build-ubsan")
                 (string-prefix? "build-ubsan/" rel)
                 (string=? rel "devlog.org")
                 (string=? rel "docs")
                 (string-prefix? "docs/" rel)
                 (string=? rel "liturature.org")
                 (string=? base "result")
                 (string-prefix? "result-" base)
                 (string=? base ".guix-profile")
                 (string-prefix? ".guix-profile-" base)
                 (string-suffix? "~" base)
                 (and (>= (string-length base) 2)
                      (string-prefix? "#" base)
                      (string-suffix? "#" base))
                 (string-prefix? ".#" base)
                 (any (lambda (ext) (string-suffix? ext base))
                      '(".o" ".d" ".so" ".a" ".go" ".swp" ".swo"))))))))

(define (guixmacs-package-source name)
  (let ((root (resolve-guixmacs-source-dir)))
    (if root
        (local-file (assume-valid-file-name root)
                    (string-append name "-checkout")
                    #:recursive? #t
                    #:select? (make-guixmacs-source-predicate root))
        (computed-file
         (string-append name "-missing-source")
         #~(error "guixmacs source tree not found; build from a full git checkout, guix pull channel, or set GUIXMACS_SOURCE_DIR")))))

(define* (make-guixmacs-package #:key name guile-pkg fibers-pkg eff-ver whippet?)
  (package
    (name name)
    (version "0.1.0-m1")
    (source (guixmacs-package-source name))
    (build-system gnu-build-system)
    (native-inputs
     (list pkg-config guile-pkg libunistring))
    (inputs
     (list guile-pkg
           fibers-pkg
           libtree-sitter-runtime
           c-tree-sitter-c
           c-tree-sitter-scheme))
    (arguments
     (list
      #:parallel-tests? #f
      #:make-flags
      #~(list (string-append "PREFIX=" #$output)
              (string-append "CC=" #$(cc-for-target))
              (string-append "GUILE_PKG=" #$(if whippet? "guile-4.0" "guile-3.0"))
              (string-append "BAKED_GUILE_LOAD_PATH="
                             #$fibers-pkg "/share/guile/site/" #$eff-ver ":"
                             #$output "/share/guile/site/" #$eff-ver)
              (string-append "BAKED_GUILE_COMPILED_PATH="
                             #$fibers-pkg "/lib/guile/" #$eff-ver "/site-ccache:"
                             #$output "/lib/guile/" #$eff-ver "/site-ccache")
              (string-append "TS_GRAMMAR_PATHS="
                             #$c-tree-sitter-c "/lib/tree-sitter:"
                             #$c-tree-sitter-scheme "/lib/tree-sitter"))
      #:phases
      #~(modify-phases %standard-phases
          (delete 'configure)
          (add-before 'build 'set-build-env
            (lambda _
              (setenv "GUILE_AUTO_COMPILE" "0")
              #$@(if whippet?
                     #~((setenv "GUILE_GC_OPTIONS"
                                "heap-size-policy=growable,heap-size=128m,heap-expansiveness=3.0"))
                     #~())))
          (add-after 'make-dynamic-linker-cache 'verify-ld-so-cache
            (lambda* (#:key outputs #:allow-other-keys)
              (let ((cache (string-append (assoc-ref outputs "out")
                                          "/etc/ld.so.cache")))
                (unless (file-exists? cache)
                  (error "expected per-application ld.so.cache was not generated"
                         cache))))))))
    (home-page "https://guix.gnu.org/")
    (synopsis "Clean-slate Guile Scheme Emacs with non-reentrant C11 leaf microkernel")
    (description
     "guixmacs is a clean-slate, non-WebView, zero-Rust, zero-Elisp Scheme Emacs
built on GNU Guile, Fibers, a pure-C11 leaf microkernel, and full-source
bootstrappable GNU Guix packages.")
    (license license:gpl3+)))

(define-public guixmacs
  (make-guixmacs-package
   #:name "guixmacs"
   #:guile-pkg guile-3.0-latest
   #:fibers-pkg guile-fibers-3.0.11
   #:eff-ver "3.0"
   #:whippet? #f))

(define-public guixmacs-whippet
  (make-guixmacs-package
   #:name "guixmacs-whippet"
   #:guile-pkg guile-whippet
   #:fibers-pkg guile-fibers-whippet
   #:eff-ver "4.0"
   #:whippet? #t))
