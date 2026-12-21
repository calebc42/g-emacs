;;; guixmacs --- Clean-slate Guile Scheme Emacs
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Top-level GNU Guix package entry point for `guix build -f guix.scm`,
;;; `guix shell -D -f guix.scm`, and `guix graph -t bag-emerged -f guix.scm`.

(let* ((raw-file (or (current-filename)
                     (string-append (getcwd) "/guix.scm")))
       (this-file (if (file-exists? raw-file)
                      (canonicalize-path raw-file)
                      raw-file))
       (channel-dir (string-append (dirname this-file) "/guix")))
  (unless (member channel-dir %load-path)
    (add-to-load-path channel-dir)))

(@ (guixmacs packages guixmacs) guixmacs)
