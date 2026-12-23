;;; guixmacs --- Clean-slate Guile Scheme Emacs
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Split pure-C11 libtree-sitter runtime and GCC parser.c grammar builder.
;;; Deliberately avoids importing (gnu packages tree-sitter), (gnu packages node),
;;; or (guix build-system cargo) so zero Rust, Node.js, or ICU4C nodes enter
;;; the bag-emerged build graph.

(define-module (guixmacs packages tree-sitter)
  #:use-module ((guix licenses) #:prefix license:)
  #:use-module (guix build-system gnu)
  #:use-module (guix gexp)
  #:use-module (guix git-download)
  #:use-module (guix packages)
  #:use-module (guix utils)
  #:export (libtree-sitter-runtime
            make-c-tree-sitter-grammar
            c-tree-sitter-c
            c-tree-sitter-scheme))

(define-public libtree-sitter-runtime
  (package
    (name "libtree-sitter-runtime")
    (version "0.25.3")
    (source
     (origin
       (method git-fetch)
       (uri (git-reference
             (url "https://github.com/tree-sitter/tree-sitter")
             (commit (string-append "v" version))))
       (file-name (git-file-name name version))
       (sha256
        (base32 "0cck2wa17figxww7lb508sgwy9sbyqj89vxci07hiscr5sgdx9y5"))))
    (build-system gnu-build-system)
    (inputs '())
    (arguments
     (list
      #:tests? #f
      #:make-flags
      #~(list "AMALGAMATED=1"
              "STRIP="
              (string-append "PREFIX=" #$output)
              (string-append "CC=" #$(cc-for-target)))
      #:phases
      #~(modify-phases %standard-phases
          (delete 'configure)
          (add-after 'install 'delete-static-archive
            (lambda* (#:key outputs #:allow-other-keys)
              (let ((archive (string-append (assoc-ref outputs "out")
                                            "/lib/libtree-sitter.a")))
                (when (file-exists? archive)
                  (delete-file archive))))))))
    (home-page "https://tree-sitter.github.io/tree-sitter/")
    (synopsis "Pure-C11 Tree-sitter incremental parsing runtime library")
    (description
     "This package builds only the dependency-free ISO C11 @code{libtree-sitter}
amalgamated runtime (@file{lib/src/lib.c}) with its bundled header-only Unicode
macros, cleanly severed from the Rust @code{tree-sitter-cli}, Node.js, and ICU4C.")
    (license license:expat)))

(define* (make-c-tree-sitter-grammar
          lang description-text version repository-url hash
          #:key
          (commit (string-append "v" version))
          (grammar-dir ".")
          (license license:expat))
  "Return a pure-C11 Guix package compiling pre-generated @file{src/parser.c}
(and optional @file{src/scanner.c} / @file{src/scanner.cc}) directly with GCC,
with zero Rust or Node.js build dependencies."
  (let ((pkg-name (string-append "c-tree-sitter-" lang)))
    (package
      (name pkg-name)
      (version version)
      (source
       (origin
         (method git-fetch)
         (uri (git-reference
               (url repository-url)
               (commit commit)))
         (file-name (git-file-name pkg-name version))
         (sha256 (base32 hash))))
      (build-system gnu-build-system)
      (inputs '())
      (arguments
       (list
        #:tests? #f
        #:phases
        #~(modify-phases %standard-phases
            (delete 'configure)
            (delete 'check)
            (replace 'build
              (lambda _
                (with-directory-excursion #$grammar-dir
                  (let ((so-name (string-append "libtree-sitter-" #$lang ".so")))
                    (cond
                     ((file-exists? "src/scanner.cc")
                      (invoke #$(cc-for-target) "-std=c11" "-O2" "-g" "-fPIC"
                              "-fstack-protector-strong" "-fstack-clash-protection"
                              "-U_FORTIFY_SOURCE" "-D_FORTIFY_SOURCE=2"
                              "-Isrc" "-c" "src/parser.c" "-o" "parser.o")
                      (invoke #$(cxx-for-target) "-O2" "-g" "-fPIC" "-fno-exceptions"
                              "-fstack-protector-strong" "-fstack-clash-protection"
                              "-U_FORTIFY_SOURCE" "-D_FORTIFY_SOURCE=2"
                              "-Isrc" "-c" "src/scanner.cc" "-o" "scanner.o")
                      (invoke #$(cxx-for-target) "-shared"
                              "-Wl,-z,relro,-z,now" "-Wl,-z,noexecstack"
                              (string-append "-Wl,-soname," so-name)
                              "-o" so-name "parser.o" "scanner.o"))
                     ((file-exists? "src/scanner.c")
                      (invoke #$(cc-for-target) "-std=c11" "-O2" "-g" "-shared" "-fPIC"
                              "-fstack-protector-strong" "-fstack-clash-protection"
                              "-U_FORTIFY_SOURCE" "-D_FORTIFY_SOURCE=2"
                              "-Wl,-z,relro,-z,now" "-Wl,-z,noexecstack"
                              (string-append "-Wl,-soname," so-name)
                              "-Isrc" "src/parser.c" "src/scanner.c"
                              "-o" so-name))
                     (else
                      (invoke #$(cc-for-target) "-std=c11" "-O2" "-g" "-shared" "-fPIC"
                              "-fstack-protector-strong" "-fstack-clash-protection"
                              "-U_FORTIFY_SOURCE" "-D_FORTIFY_SOURCE=2"
                              "-Wl,-z,relro,-z,now" "-Wl,-z,noexecstack"
                              (string-append "-Wl,-soname," so-name)
                              "-Isrc" "src/parser.c"
                              "-o" so-name)))))))
            (replace 'install
              (lambda* (#:key outputs #:allow-other-keys)
                (let* ((out (assoc-ref outputs "out"))
                       (lib-dir (string-append out "/lib/tree-sitter"))
                       (queries-out (string-append out
                                                   "/share/tree-sitter/queries/"
                                                   #$lang))
                       (so-name (string-append "libtree-sitter-" #$lang ".so")))
                  (with-directory-excursion #$grammar-dir
                    (install-file so-name lib-dir))
                  (let ((qdir (cond
                               ((directory-exists?
                                 (string-append #$grammar-dir "/queries"))
                                (string-append #$grammar-dir "/queries"))
                               ((directory-exists? "queries")
                                "queries")
                               (else #f))))
                    (when qdir
                      (let ((prefix (string-append qdir "/")))
                        (for-each
                         (lambda (f)
                           (let* ((rel (if (string-prefix? prefix f)
                                           (substring f (string-length prefix))
                                           (basename f)))
                                  (rel-dir (dirname rel))
                                  (dest-dir (if (string=? rel-dir ".")
                                                queries-out
                                                (string-append queries-out "/" rel-dir))))
                             (install-file f dest-dir)))
                         (find-files qdir "\\.scm$")))))))))))
      (home-page repository-url)
      (synopsis (string-append "Pure-C11 Tree-sitter " description-text " grammar"))
      (description
       (string-append "Pre-generated Tree-sitter " description-text
                      " grammar compiled directly from @file{src/parser.c} "
                      "without Rust or Node.js."))
      (license license))))

(define-public c-tree-sitter-c
  (make-c-tree-sitter-grammar
   "c" "C"
   "0.24.1"
   "https://github.com/tree-sitter/tree-sitter-c"
   "19yc4g5fdibfqbn49ggywk9k2by78s8lrsjp1cx2lagb1dvxnv42"))

(define-public c-tree-sitter-scheme
  (make-c-tree-sitter-grammar
   "scheme" "Scheme (R5RS, R6RS, R7RS)"
   "0.24.7-1"
   "https://github.com/6cdh/tree-sitter-scheme"
   "108ln1j2fcsrphy6jp9bq3qravp42w4hqb4cvpzx6a3dslkpv116"))
