;;; guixmacs --- SRFI-64 unit test suite for Milestone 0 kernel spine
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-64)
             (srfi srfi-1)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 exceptions)
             (ice-9 fdes-finalizers)
             (ice-9 ftw)
             (ice-9 threads)
             (system base compile)
             (system vm program)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs util)
             (guixmacs env)
             (guixmacs contracts)
             (guixmacs kernel reactor)
             (guixmacs kernel pty)
             (guixmacs kernel pool)
             (fibers)
             (fibers channels)
             (fibers operations)
             (fibers timers))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-kernel.scm"))
                "/test-support.scm"))

;;; --- Test helpers ---

(define (raises-wrong-type-arg? thunk)
  (catch 'wrong-type-arg
    (lambda ()
      (thunk)
      #f)
    (lambda _args #t)))

(define (err-errno res)
  (and (err? res)
       (kernel-error? (err-error res))
       (kernel-error-errno (err-error res))))

(define (trim-crlf str)
  (let* ((len (string-length str))
         (start (let loop ((i 0))
                  (if (and (< i len)
                           (memv (string-ref str i) '(#\space #\tab #\return #\newline)))
                      (loop (+ i 1))
                      i)))
         (end (let loop ((i len))
                (if (and (> i start)
                         (memv (string-ref str (- i 1)) '(#\space #\tab #\return #\newline)))
                    (loop (- i 1))
                    i))))
    (substring str start end)))

(define (guile-signal sym fallback)
  (let ((m (resolve-module '(guile))))
    (if (module-bound? m sym)
        (module-ref m sym)
        fallback)))

(define (scrub-vm-stack n)
  (if (<= n 0)
      0
      (+ 1 (scrub-vm-stack (- n 1)))))

(define (open-pidfds)
  (let ((ents (or (scandir "/proc/self/fd") '())))
    (filter-map
     (lambda (name)
       (let ((fd (string->number name))
             (target (false-if-exception
                      (readlink (string-append "/proc/self/fd/" name)))))
         (and fd
              (string? target)
              (string=? target "anon_inode:[pidfd]")
              fd)))
     ents)))

(define (open-eventfds)
  (let ((ents (or (scandir "/proc/self/fd") '())))
    (filter-map
     (lambda (name)
       (let ((fd (string->number name))
             (target (false-if-exception
                      (readlink (string-append "/proc/self/fd/" name)))))
         (and fd
              (string? target)
              (string-contains target "[eventfd]")
              fd)))
     ents)))

(define (fibers-test-group name thunk)
  (test-begin name)
  (with-exception-handler
    (lambda (ex)
      (test-end name)
      (raise-exception ex))
    (lambda ()
      (call-with-values thunk
        (lambda vals
          (test-end name)
          (apply values vals))))
    #:unwind? #t))

(define (pty-read-first-line pty)
  (let ((dec (make-utf8-decoder #:mode 'lossy)))
    (let loop ((buf ""))
      (let ((nl (string-index buf #\newline)))
        (if nl
            (values (trim-crlf (substring buf 0 nl))
                    (substring buf (+ nl 1)))
            (let ((r (pty-read-chunk pty #:max-bytes 256)))
              (cond
               ((err? r) (values #f ""))
               ((eof-object? (ok-value r))
                (let ((fin (utf8-decoder-finish! dec)))
                  (values (trim-crlf (string-append buf (if (ok? fin) (ok-value fin) "")))
                          "")))
               (else
                (let* ((chunk (ok-value r))
                       (s (ok-value (utf8-decoder-feed! dec chunk))))
                  (loop (string-append buf s)))))))))))

;;; --- Begin suite ---

(test-begin "guixmacs-kernel")
(define main-runner (test-runner-current))

;;; ============================================================================
;;; Phase A: Pure / Non-Fibers Tests (Groups 1-4)
;;; ============================================================================

;;; --- Group 1: result & Error Taxonomy (INV-E1, INV-E2, INV-E3) ---
(test-group "result"
  (test-assert "ok? and result?" (and (ok? (ok 42)) (result? (ok 42)) (not (err? (ok 42)))))
  (test-assert "err? and result?" (and (err? (err 'e)) (result? (err 'e)) (not (ok? (err 'e)))))
  (test-assert "non-result" (not (result? 42)))
  (test-equal "ok-value" 42 (ok-value (ok 42)))
  (test-equal "err-error" 'e (err-error (err 'e)))

  (test-equal "result-map on ok" 84 (ok-value (result-map (lambda (x) (* x 2)) (ok 42))))
  (test-equal "result-map on err" 'e (err-error (result-map (lambda (x) (* x 2)) (err 'e))))
  (test-equal "result-map-err on err" 'wrapped
              (err-error (result-map-err (lambda (_) 'wrapped) (err 'e))))
  (test-equal "result-map-err on ok" 7 (ok-value (result-map-err (lambda (_) 'wrapped) (ok 7))))
  (test-equal "result-and-then ok" 10
              (ok-value (result-and-then (ok 7) (lambda (x) (ok (+ x 3))))))
  (test-equal "result-and-then err" 'fail
              (err-error (result-and-then (err 'fail) (lambda (_) (ok 99)))))
  (test-equal "result-or-else err" 99
              (ok-value (result-or-else (err 'fail) (lambda (_) (ok 99)))))
  (test-equal "result-or-else ok" 7
              (ok-value (result-or-else (ok 7) (lambda (_) (ok 99)))))
  (test-equal "result-unwrap-or ok" 7 (result-unwrap-or (ok 7) 0))
  (test-equal "result-unwrap-or err" 0 (result-unwrap-or (err 'x) 0))
  (test-equal "result-unwrap! ok" 42 (result-unwrap! (ok 42)))

  (test-assert "result-unwrap! raises compound &guixmacs-kernel-error (INV-E3)"
    (with-exception-handler
      (lambda (ex)
        (and (error? ex)
             (guixmacs-kernel-error? ex)
             (exception-with-message? ex)
             (kernel-error? (guixmacs-kernel-error-detail ex))
             (= (kernel-error-errno (guixmacs-kernel-error-detail ex)) GM_ENOENT)))
      (lambda ()
        (result-unwrap! (err (errno->kernel-error 'open GM_ENOENT)))
        #f)
      #:unwind? #t))

  (test-assert "raise-assertion-error satisfies INV-E2"
    (raises-assertion? (lambda () (raise-assertion-error 'test "bad arg"))))
  (test-assert "result-unwrap-or non-result raises compound &assertion"
    (raises-assertion? (lambda () (result-unwrap-or 42 #f))))
  (test-assert "result-map non-result raises compound &assertion"
    (raises-assertion? (lambda () (result-map identity 99))))

  (test-equal "result-match ok first multi-body" 12
              (result-match (ok 10)
                ((ok v) (+ v 1) (+ v 2))
                ((err e) e)))
  (test-equal "result-match err first multi-body" '(got boom)
              (result-match (err 'boom)
                ((err e) e (list 'got e))
                ((ok v) v)))

  (let ((res-mod (resolve-module '(guixmacs result))))
    (test-assert "result-match rejects empty ok body"
      (raises-any? (lambda () (eval '(result-match (ok 1) ((ok v)) ((err e) e)) res-mod))))
    (test-assert "result-match rejects empty err body"
      (raises-any? (lambda () (eval '(result-match (ok 1) ((ok v) v) ((err e))) res-mod))))
    (test-assert "result-match rejects non-identifier ok var"
      (raises-any? (lambda () (eval '(result-match (ok 1) ((ok 42) 1) ((err e) e)) res-mod))))
    (test-assert "result-match rejects non-identifier err var"
      (raises-any? (lambda () (eval '(result-match (ok 1) ((ok v) v) ((err 99) 2)) res-mod)))))

  (let ((ke-pos (errno->kernel-error 'read GM_EINVAL))
        (ke-neg (errno->kernel-error 'read (- GM_EINVAL))))
    (test-equal "errno->kernel-error positive" GM_EINVAL (kernel-error-errno ke-pos))
    (test-equal "errno->kernel-error negative" GM_EINVAL (kernel-error-errno ke-neg))
    (test-assert "format-kernel-error string"
      (and (string? (format-kernel-error ke-pos))
           (> (string-length (format-kernel-error ke-pos)) 0))))

  (test-equal "GM_EBADF" 9 GM_EBADF)
  (test-equal "GM_EINVAL" 22 GM_EINVAL)
  (test-equal "GM_ECANCELED" 125 GM_ECANCELED)
  (test-equal "GM_EFBIG" 27 GM_EFBIG)
  (test-equal "GM_ENOENT" 2 GM_ENOENT)
  (test-equal "GM_EACCES" 13 GM_EACCES)
  (test-equal "GM_ESRCH" 3 GM_ESRCH)
  (test-equal "GM_ECHILD" 10 GM_ECHILD)
  (test-equal "GM_EMFILE" 24 GM_EMFILE)
  (test-equal "GM_ENAMETOOLONG" 36 GM_ENAMETOOLONG)

  (test-assert "start-io-pool outside scheduler raises &assertion"
    (raises-assertion? (lambda () (start-io-pool))))
  (test-assert "await-fd-readable outside scheduler raises &assertion"
    (raises-assertion? (lambda () (await-fd-readable 0)))))

;;; --- Group 2: utf8 & Lossless <os-path> (INV-U1, INV-U2, INV-U3) ---
(test-group "utf8-and-os-path"
  (test-assert "utf8-valid? ASCII" (utf8-valid? (string->utf8 "hello")))
  (test-assert "utf8-valid? multibyte λ🚀" (utf8-valid? (string->utf8 "λ🚀")))
  (test-assert "utf8-valid? embedded NUL preserved" (utf8-valid? #vu8(97 0 98)))
  (test-assert "utf8-valid? rejects overlong" (not (utf8-valid? #vu8(#xC0 #xAF))))
  (test-assert "utf8-valid? rejects UTF-16 surrogate" (not (utf8-valid? #vu8(#xED #xA0 #x80))))
  (test-assert "utf8-valid? rejects > U+10FFFF" (not (utf8-valid? #vu8(#xF4 #x90 #x80 #x80))))
  (test-assert "utf8-valid? valid slice inside invalid bv"
    (utf8-valid? #vu8(#xFF 65 66 #xFF) 1 2))

  (call-with-values (lambda () (utf8-scan-prefix #vu8(#xE2 #x82)))
    (lambda (vlen status _step)
      (test-equal "utf8-scan-prefix incomplete len" 0 vlen)
      (test-equal "utf8-scan-prefix incomplete status" 'incomplete status)))

  (call-with-values (lambda () (utf8-scan-prefix #vu8(65 #xE0 #xA0 66)))
    (lambda (vlen status _step)
      (test-equal "utf8-scan-prefix invalid prefix len" 1 vlen)
      (test-equal "utf8-scan-prefix invalid status" 'invalid status)))

  (test-equal "utf8->string-lossy maximal-subpart U+FFFD"
              "\ufffdA"
              (utf8->string-lossy #vu8(#xE0 #xA0 65)))
  (test-equal "utf8->string-lossy preserves embedded NUL"
              3
              (string-length (utf8->string-lossy #vu8(97 0 98))))

  ;; F-04: gm_utf8_to_scm_lossy expansion + trailing ASCII/multibyte across stack & heap caps
  (let* ((tail (string->utf8 "Aλ€🚀Z"))
         (tlen (bytevector-length tail))
         (mk-mixed (lambda (nbad)
                     (let ((bv (make-bytevector (+ nbad tlen) #xFF)))
                       (bytevector-copy! tail 0 bv nbad tlen)
                       bv)))
         (s-stack (utf8->string-lossy (mk-mixed 100)))
         (s-heap  (utf8->string-lossy (mk-mixed 400))))
    (test-equal "utf8->string-lossy stack-cap expansion + trailing valid UTF-8 (F-04)"
                (string-append (make-string 100 #\xFFFD) "Aλ€🚀Z")
                s-stack)
    (test-equal "utf8->string-lossy heap-cap expansion + trailing valid UTF-8 (F-04)"
                (string-append (make-string 400 #\xFFFD) "Aλ€🚀Z")
                s-heap))

  (let ((r-ok (utf8->string-strict (string->utf8 "aλ")))
        (r-bad (utf8->string-strict #vu8(65 #xFF 66)))
        (r-slice (utf8->string-strict #vu8(#xFF 65 #xFF 66) 1 3)))
    (test-equal "utf8->string-strict ok" "aλ" (and (ok? r-ok) (ok-value r-ok)))
    (test-equal "utf8->string-strict err offset" 1
                (and (err? r-bad) (utf8-error-offset (err-error r-bad))))
    (test-equal "utf8->string-strict slice relative offset" 1
                (and (err? r-slice) (utf8-error-offset (err-error r-slice)))))

  ;; Streaming <utf8-decoder> 1-byte chunks across 1-, 2-, 3-, 4-byte code points
  (let* ((sample "aλ€🚀z")
         (bytes (string->utf8 sample))
         (blen (bytevector-length bytes))
         (dec-lossy (make-utf8-decoder #:mode 'lossy))
         (dec-strict (make-utf8-decoder #:mode 'strict)))
    (let loop ((i 0) (acc-l '()) (acc-s '()) (saw-pending? #f))
      (if (= i blen)
          (let ((fin-l (utf8-decoder-finish! dec-lossy))
                (fin-s (utf8-decoder-finish! dec-strict)))
            (test-assert "streaming decoder observed pending bytes" saw-pending?)
            (test-equal "streaming decoder lossy round-trip"
                        sample
                        (apply string-append (reverse (cons (ok-value fin-l) acc-l))))
            (test-equal "streaming decoder strict round-trip"
                        sample
                        (apply string-append (reverse (cons (ok-value fin-s) acc-s)))))
          (let ((rl (utf8-decoder-feed! dec-lossy bytes i 1))
                (rs (utf8-decoder-feed! dec-strict bytes i 1)))
            (loop (+ i 1)
                  (cons (ok-value rl) acc-l)
                  (cons (ok-value rs) acc-s)
                  (or saw-pending? (> (utf8-decoder-pending-count dec-lossy) 0))))))
    (test-assert "post-finish feed raises &assertion"
      (raises-assertion? (lambda () (utf8-decoder-feed! dec-lossy #vu8(65))))))

  ;; Truncated trailing sequence on finish
  (let ((dl (make-utf8-decoder #:mode 'lossy))
        (ds (make-utf8-decoder #:mode 'strict)))
    (utf8-decoder-feed! dl #vu8(#xF0 #x9F))
    (utf8-decoder-feed! ds #vu8(#xF0 #x9F))
    (test-equal "lossy finish truncated -> U+FFFD" "\ufffd" (ok-value (utf8-decoder-finish! dl)))
    (let ((fs (utf8-decoder-finish! ds)))
      (test-assert "strict finish truncated -> err <utf8-error>"
        (and (err? fs)
             (utf8-error? (err-error fs))
             (= (utf8-error-offset (err-error fs)) 0)))))

  ;; Immutable lossless <os-path>
  (let* ((raw-src (bytevector-copy #vu8(47 116 109 112 47 255 128)))
         (p-raw (bytevector->os-path raw-src))
         (p-utf8 (string->os-path "/tmp/λ")))
    (bytevector-u8-set! raw-src 0 65)
    (let ((out-bv (os-path-bytes p-raw)))
      (bytevector-u8-set! out-bv 0 66))
    (test-equal "os-path immutable against input & output mutation"
                #vu8(47 116 109 112 47 255 128)
                (os-path-bytes p-raw))
    (test-equal "os-path-byte-length" 7 (os-path-byte-length p-raw))
    (test-assert "os-path-utf8? false on non-UTF-8" (not (os-path-utf8? p-raw)))
    (test-assert "os-path->string returns (err <utf8-error>) on non-UTF-8"
      (let ((r (os-path->string p-raw)))
        (and (err? r) (utf8-error? (err-error r)))))
    (test-assert "os-path->display-string contains U+FFFD"
      (string-contains (os-path->display-string p-raw) "\ufffd"))
    (test-assert "os-path-utf8? true on UTF-8" (os-path-utf8? p-utf8))
    (test-equal "os-path->string ok on UTF-8" "/tmp/λ" (ok-value (os-path->string p-utf8)))
    (test-assert "bytevector->os-path rejects NUL"
      (raises-assertion? (lambda () (bytevector->os-path #vu8(97 0 98)))))
    (test-assert "string->os-path rejects NUL"
      (raises-assertion? (lambda () (string->os-path "a\x00b"))))
    (test-assert "os-path-join / dirname / basename / =?"
      (let ((joined (os-path-join "/tmp" "sub" "file.txt")))
        (and (os-path=? joined (string->os-path "/tmp/sub/file.txt"))
             (os-path=? (os-path-dirname joined) (string->os-path "/tmp/sub"))
             (os-path=? (os-path-basename joined) (string->os-path "file.txt")))))
    (test-assert "raw-command-line-paths returns non-empty list of <os-path>"
      (let ((argv (raw-command-line-paths)))
        (and (pair? argv) (every os-path? argv))))
    (test-assert "getenv-os-path returns <os-path> for PATH and #f for missing"
      (and (os-path? (getenv-os-path "PATH"))
           (not (getenv-os-path "GUIXMACS_DEFINITELY_UNSET_ENV_9999"))))

    ;; F-06: gm-getenv-bytes snapshot-before-allocate & edge cases
    (let ((large-val (make-string 2500 #\Z)))
      (dynamic-wind
        (lambda ()
          (setenv "GM_F06_EMPTY" "")
          (setenv "GM_F06_SMALL" "hello-f06")
          (setenv "GM_F06_LARGE" large-val))
        (lambda ()
          (test-equal "gm-getenv-bytes empty value -> #vu8() (F-06)"
                      #vu8() (gm-getenv-bytes "GM_F06_EMPTY"))
          (test-equal "gm-getenv-bytes stack-path value matches (F-06)"
                      (string->utf8 "hello-f06") (gm-getenv-bytes "GM_F06_SMALL"))
          (test-equal "gm-getenv-bytes heap-dynwind value matches (F-06)"
                      (string->utf8 large-val) (gm-getenv-bytes "GM_F06_LARGE"))
          (test-equal "gm-getenv-bytes empty name -> #f (F-06)"
                      #f (gm-getenv-bytes ""))
          (test-equal "gm-getenv-bytes name with '=' -> #f (F-06)"
                      #f (gm-getenv-bytes "GM_F06_SMALL=hello-f06"))
          (test-assert "gm-getenv-bytes rejects NUL in bytevector name (F-06)"
            (raises-any? (lambda () (gm-getenv-bytes #vu8(71 77 0 65))))))
        (lambda ()
          (setenv "GM_F06_EMPTY" #f)
          (setenv "GM_F06_SMALL" #f)
          (setenv "GM_F06_LARGE" #f))))))

;;; --- Group 3: env & core.go Source Locations (INV-B4, INV-B5) ---
(test-group "env-and-core-go"
  (let ((env (detect-runtime-env)))
    (test-assert "runtime-env?" (runtime-env? env))
    (test-equal "kernel ABI is 1" 1 (runtime-env-kernel-abi env))
    (test-equal "gc-backend matches whippet?"
                (if (whippet?) 'whippet 'bdw-gc)
                (gc-backend))
    (test-assert "format-runtime-summary non-empty string"
      (let ((s (format-runtime-summary env)))
        (and (string? s) (> (string-length s) 10))))
    (test-assert "wsl2? boolean" (boolean? (wsl2?)))
    (test-assert "wslg? boolean" (boolean? (wslg?)))
    (test-assert "wsl-9p-path? true on /mnt/c/foo" (wsl-9p-path? "/mnt/c/foo"))
    (test-assert "wsl-9p-path? false on /tmp/foo" (not (wsl-9p-path? "/tmp/foo")))
    (test-assert "wsl-9p-path? false on /mnt/wslg" (not (wsl-9p-path? "/mnt/wslg"))))

  (let* ((t1 (monotonic-ns))
         (t2 (monotonic-ns))
         (ms (monotonic-ms))
         (sec (monotonic-seconds)))
    (test-assert "monotonic-ns positive exact integer" (and (integer? t1) (exact? t1) (> t1 0)))
    (test-assert "monotonic-ns non-decreasing" (>= t2 t1))
    (test-assert "monotonic-ms positive" (> ms 0))
    (test-assert "monotonic-seconds positive" (> sec 0)))

  (test-assert "continuation-barrier-error? true case-insensitive"
    (continuation-barrier-error?
     (make-exception-with-message "Cannot suspend across Continuation Barrier")))
  (test-assert "continuation-barrier-error? false on unrelated exception"
    (not (continuation-barrier-error? (make-exception-with-message "other"))))
  (test-assert "continuation-barrier-error? false on non-exception"
    (not (continuation-barrier-error? "continuation barrier")))

  (let ((uses (map module-name (module-uses (resolve-module '(guixmacs env))))))
    (test-assert "(guixmacs env) does not eagerly use (srfi srfi-13)"
      (not (member '(srfi srfi-13) uses)))
    (test-assert "(guixmacs env) does not eagerly use (ice-9 textual-ports)"
      (not (member '(ice-9 textual-ports) uses))))

  ;; RLIMIT_RTTIME detection, formatting & INV-E2 checks
  (let* ((lim (current-rttime-limit))
         (env (detect-runtime-env))
         (summary (format-runtime-summary env)))
    (test-assert "current-rttime-limit is #f or exact non-neg int"
      (or (not lim) (and (integer? lim) (exact? lim) (>= lim 0))))
    (test-assert "rttime-limit-zero? is boolean" (boolean? (rttime-limit-zero?)))
    (test-equal "runtime-env-rttime-limit matches current-rttime-limit"
      lim (runtime-env-rttime-limit env))
    (test-assert "format-runtime-summary includes rttime:"
      (and (string-contains summary "rttime:") #t))
    (let* ((p0 (open-output-string))
           (w0 (warn-if-zero-rttime-limit! p0 0))
           (s0 (get-output-string p0))
           (pf (open-output-string))
           (wf (warn-if-zero-rttime-limit! pf #f))
           (sf (get-output-string pf))
           (ppos (open-output-string))
           (wpos (warn-if-zero-rttime-limit! ppos 200000))
           (spos (get-output-string ppos)))
      (close-port p0)
      (close-port pf)
      (close-port ppos)
      (test-equal "warn-if-zero-rttime-limit! returns #t for 0" #t w0)
      (test-assert "zero rttime warning mentions RLIMIT_RTTIME"
        (and (string-contains s0 "RLIMIT_RTTIME") #t))
      (test-assert "zero rttime warning mentions prlimit"
        (and (string-contains s0 "prlimit") #t))
      (test-equal "warn-if-zero-rttime-limit! returns #f for #f" #f wf)
      (test-equal "unlimited rttime emits no text" "" sf)
      (test-equal "warn-if-zero-rttime-limit! returns #f for 200000" #f wpos)
      (test-equal "positive rttime emits no text" "" spos))
    (test-assert "warn-if-zero-rttime-limit! rejects non-port"
      (raises-assertion? (lambda () (warn-if-zero-rttime-limit! "not-a-port" 0))))
    (test-assert "warn-if-zero-rttime-limit! rejects negative limit"
      (raises-assertion? (lambda () (warn-if-zero-rttime-limit! (current-error-port) -1))))
    (test-assert "warn-if-zero-rttime-limit! rejects string limit"
      (raises-assertion? (lambda () (warn-if-zero-rttime-limit! (current-error-port) "0"))))

    ;; Subprocess --info with real RLIMIT_RTTIME=0 (non-Fibers, exits 0 cleanly)
    (let* ((bin (or (false-if-exception (readlink "/proc/self/exe"))
                    (string-append (getcwd) "/build/guixmacs")))
           (pp (pipe))
           (rport (car pp))
           (wport (cdr pp))
           (pid (primitive-fork)))
      (if (= pid 0)
          (begin
            (close-port rport)
            (dup2 (port->fdes wport) 1)
            (close-port wport)
            (setrlimit 15 0 0)
            (execl bin bin "--info")
            (primitive-exit 127))
          (begin
            (close-port wport)
            (let ((out (let lp ((acc '()))
                         (let ((ch (read-char rport)))
                           (if (eof-object? ch)
                               (list->string (reverse acc))
                               (lp (cons ch acc)))))))
              (close-port rport)
              (let ((wp (waitpid pid)))
                (test-equal "--info with RLIMIT_RTTIME=0 exits 0" 0 (status:exit-val (cdr wp)))
                (test-assert "--info reports 0 us (WARNING"
                  (and (string-contains out "0 us (WARNING") #t))))))))

  (let ((src (program-source result-unwrap-or 0)))
    (test-assert "core.go preserves authentic guixmacs/result.scm source location (INV-B4)"
      (and (pair? src)
           (pair? (cdr src))
           (string? (cadr src))
           (string=? (cadr src) "guixmacs/result.scm")))))

;;; --- Group 4: contracts & Wire Schemas ---
(define-contract kv-store
  (get self key)
  (put self key val))

(define-implementation alist-kv kv-store
  ((get self key) (assoc-ref self key))
  ((put self key val) (acons key val self)))

(define-wire-schema rpc-v2 2
  (open (path #t #f) (readonly? #f #f))
  (ping (seq #t 0)))

(test-group "contracts"

  (test-assert "contract? and implementation?" (and (contract? kv-store) (implementation? alist-kv)))
  (test-assert "implements? true" (implements? alist-kv kv-store))
  (test-assert "contract-ref returns procedure" (procedure? (contract-ref alist-kv 'get)))
  (test-equal "contract-invoke get" 42 (contract-invoke alist-kv 'get '((a . 42)) 'a))
  (test-equal "contract-invoke put" '((b . 7)) (contract-invoke alist-kv 'put '() 'b 7))

  ;; Anti-spoofing across distinct modules defining same-named contract
  (eval '(begin
           (define-module (test-contract-mod-a)
             #:use-module (guixmacs contracts)
             #:export (dup-c impl-a))
           (define-contract dup-c (ping x))
           (define-implementation impl-a dup-c ((ping x) x)))
        (resolve-module '(guile-user)))
  (eval '(begin
           (define-module (test-contract-mod-b)
             #:use-module (guixmacs contracts)
             #:export (dup-c))
           (define-contract dup-c (ping x)))
        (resolve-module '(guile-user)))

  (let ((ca (module-ref (resolve-module '(test-contract-mod-a)) 'dup-c))
        (ia (module-ref (resolve-module '(test-contract-mod-a)) 'impl-a))
        (cb (module-ref (resolve-module '(test-contract-mod-b)) 'dup-c)))
    (test-assert "implements? matches own contract" (implements? ia ca))
    (test-assert "implements? rejects spoofed same-name contract" (not (implements? ia cb))))

  ;; Contravariant arity with case-lambda, lambda*, and rest-arg lambda
  (let ((flex-impl
         (make-implementation
          'flex-kv
          kv-store
          (list
           (cons 'get (case-lambda ((s k) (assoc-ref s k))
                                   ((s k default) (or (assoc-ref s k) default))))
           (cons 'put (lambda* (s k v #:optional _tag) (acons k v s)))))))
    (test-assert "case-lambda & lambda* satisfy fixed contract arity"
      (implements? flex-impl kv-store)))

  (test-assert "narrow arity rejected by make-implementation"
    (raises-assertion?
     (lambda ()
       (make-implementation
        'bad-kv
        kv-store
        (list (cons 'get (lambda (only-one) only-one))
              (cons 'put (lambda (s k v) (acons k v s))))))))

  ;; Compile-time enforcement across #:prefix import
  (eval '(begin
           (define-module (test-pref-def)
             #:use-module (guixmacs contracts)
             #:export (c-rend))
           (define-contract c-rend
             (draw surface x y)
             (flush surface)))
        (resolve-module '(guile-user)))

  (test-assert "prefixed import valid define-implementation succeeds"
    (begin
      (eval '(begin
               (define-module (test-pref-use-ok)
                 #:use-module (guixmacs contracts)
                 #:use-module ((test-pref-def) #:prefix r:)
                 #:export (ok-r))
               (define-implementation ok-r r:c-rend
                 ((draw s x y) (list s x y))
                 ((flush s) s)))
            (resolve-module '(guile-user)))
      (let ((c (module-ref (resolve-module '(test-pref-def)) 'c-rend))
            (i (module-ref (resolve-module '(test-pref-use-ok)) 'ok-r)))
        (implements? i c))))

  (test-assert "prefixed import rejects wrong arity at compile/expand time"
    (raises-any?
     (lambda ()
       (eval '(begin
                (define-module (test-pref-use-bad)
                  #:use-module (guixmacs contracts)
                  #:use-module ((test-pref-def) #:prefix r:))
                (define-implementation bad-r r:c-rend
                  ((draw s x) (list s x))
                  ((flush s) s)))
             (resolve-module '(guile-user))))))

  ;; Wire schemas
  (let* ((enc (wire-encode rpc-v2 'open '((path . "/tmp/a"))))
         (dec (and (ok? enc) (wire-decode rpc-v2 (ok-value enc)))))
    (test-assert "wire-encode fills default fields"
      (and (ok? enc)
           (equal? (ok-value enc) '(open 2 ((path . "/tmp/a") (readonly? . #f))))))
    (test-assert "wire-decode round-trip"
      (and (ok? dec)
           (equal? (ok-value dec) '(open (path . "/tmp/a") (readonly? . #f))))))

  (test-equal "wire-encode rejects unknown/typo field with GM_EINVAL"
              GM_EINVAL
              (err-errno (wire-encode rpc-v2 'open '((paht . "/typo")))))
  (test-equal "wire-encode rejects duplicate field with GM_EINVAL"
              GM_EINVAL
              (err-errno (wire-encode rpc-v2 'open '((path . "/a") (path . "/b")))))
  (test-equal "wire-encode rejects missing required field with GM_EINVAL"
              GM_EINVAL
              (err-errno (wire-encode rpc-v2 'open '())))

  (let ((unk (wire-decode rpc-v2 '(future-op 5 ((x . 1))))))
    (test-assert "wire-decode unknown tag yields <wire-unknown> preserving version"
      (and (ok? unk)
           (wire-unknown? (ok-value unk))
           (eq? (wire-unknown-tag (ok-value unk)) 'future-op)
           (equal? (wire-unknown-payload (ok-value unk)) '((x . 1)))
           (= (wire-unknown-version (ok-value unk)) 5))))

  (test-equal "wire-decode rejects negative version"
              GM_EINVAL
              (err-errno (wire-decode rpc-v2 '(ping -1 ((seq . 1))))))
  (test-equal "wire-decode #:strict-version? #t rejects version mismatch"
              GM_EINVAL
              (err-errno (wire-decode rpc-v2 '(ping 1 ((seq . 1))) #:strict-version? #t)))
  (test-equal "wire-decode #:min-version / #:max-version enforced"
              GM_EINVAL
              (err-errno (wire-decode rpc-v2 '(ping 4 ((seq . 1))) #:min-version 1 #:max-version 3)))

  (let ((cmod (resolve-module '(guixmacs contracts))))
    (test-assert "define-wire-schema rejects duplicate tags"
      (raises-any? (lambda () (eval '(define-wire-schema s1 1 (a (x #t 0)) (a (y #t 0))) cmod))))
    (test-assert "define-wire-schema rejects duplicate fields"
      (raises-any? (lambda () (eval '(define-wire-schema s2 1 (a (x #t 0) (x #f 1))) cmod))))
    (test-assert "define-wire-schema rejects negative version"
      (raises-any? (lambda () (eval '(define-wire-schema s3 -1 (a (x #t 0))) cmod))))))

;;; ============================================================================
;;; Group 4b: Unicode Width & UAX #29 C11 Primitives (G3/G4/G5)
;;; ============================================================================

(test-group "unicode-width-and-uax29-primitives"
  (test-equal "ASCII printable width 1" 1 (gm-unicode-char-width #\A))
  (test-equal "C0/C1 controls width 0"
              '(0 0 0 0 0)
              (map gm-unicode-char-width '(#x0000 #x0007 #x001B #x007F #x0085)))
  (test-equal "combining/format marks missing before G4 now width 0"
              '(0 0 0 0 0 0 0 0 0 0 0 0)
              (map gm-unicode-char-width
                   '(#x00AD ; soft hyphen
                     #x0591 ; Hebrew accent etnahta
                     #x05BD ; Hebrew point meteg
                     #x064B ; Arabic fathatan
                     #x065F ; Arabic wavy hamza below
                     #x0901 ; Devanagari candrabindu (Mn)
                     #x093C ; Devanagari nukta (Mn)
                     #x094D ; Devanagari virama (Mn)
                     #x1161 ; Hangul jungseong A (V)
                     #x11A8 ; Hangul jongseong kiyeok (T)
                     #x2060 ; word joiner
                     #xFEFF))) ; BOM
  (test-equal "Devanagari spacing marks (Mc) width 1"
              '(1 1)
              (map gm-unicode-char-width '(#x0903 #x093F)))
  (test-equal "CJK/Hangul-L/Emoji width 2"
              '(2 2 2 2)
              (map gm-unicode-char-width '(#x1100 #x6F22 #xAC00 #x1F980)))
  (test-equal "ZWJ family emoji measures as 2 cells"
              '(5 . 2)
              (gm-string-measure-graphemes "👨\u200D👩\u200D👧" 0 #f))
  (test-equal "flag pair measures as 2 cells, double flags as 4"
              '(4 . 4)
              (gm-string-measure-graphemes "🇺🇸🇯🇵" 0 #f))
  (test-equal "skin-tone emoji measures as 2 cells"
              '(2 . 2)
              (gm-string-measure-graphemes "👋🏻" 0 #f))
  (test-equal "VS16 heart is 2 cells, VS15 heart is 1 cell"
              '(2 1)
              (list (cdr (gm-string-measure-graphemes "\u2764\uFE0F" 0 #f))
                    (cdr (gm-string-measure-graphemes "\u2764\uFE0E" 0 #f))))
  (test-equal "default breaks after space, hyphen, ZWSP (not NBSP or WJ)"
              '(8 16 17)
              (gm-string-default-breaks "foo\u00A0bar-baz\u2060qux \u200B!")))

;;; ============================================================================
;;; Phase B: Fibers Scheduler Tests (Groups 5-10)
;;; ============================================================================

(define tmp-dir
  (string-append (or (getenv "TMPDIR") "/tmp")
                 "/guixmacs-unit-"
                 (number->string (getpid))))

(system* "rm" "-rf" tmp-dir)
(mkdir tmp-dir)

(setenv "GMF06" "TRUNCATED_POISON")
(setenv "GM_F06_INHERIT" "f06-ok-value")

(with-exception-handler
  (lambda (ex)
    (setenv "GMF06" #f)
    (setenv "GM_F06_INHERIT" #f)
    (system* "rm" "-rf" tmp-dir)
    (raise-exception ex))
  (lambda ()
    (let* ((f02-src (string-append tmp-dir "/f02-imm.scm"))
           (f02-go  (string-append tmp-dir "/f02-imm.go"))
           (_ (begin
                (call-with-output-file f02-src
                  (lambda (port)
                    (display "(list #vu8(11 22 33 44 55 66 77 88) #vu8() #vu8(65 66 67 10))\n"
                             port)))
                (compile-file f02-src #:output-file f02-go)))
           (f02-lits (load-compiled f02-go))
           (f02-go-bv8 (car f02-lits))
           (f02-go-bv0 (cadr f02-lits))
           (f02-go-ascii (caddr f02-lits))
           (f02-heap-lit-fn (compile '(lambda () #vu8(10 20 30 40 50 60 70 80)))))
    (run-fibers
     (lambda ()
       (parameterize ((test-runner-current main-runner))

         ;;; --- Group 5: eventfd (Fibers CML) ---
         (fibers-test-group "eventfd"
          (lambda ()
           (call-with-event-signal
            (lambda (ev)
              (test-assert "event-signal? and valid fd" (and (event-signal? ev) (>= (event-signal-fd ev) 0)))
              (test-assert "event-signal! delta accumulation"
                (and (ok? (event-signal! ev 2))
                     (ok? (event-signal! ev 3))
                     (equal? (ok-value (event-signal-drain! ev)) 5)))
              (let ((ch (make-channel)))
                (spawn-fiber
                 (lambda ()
                   (perform-operation (sleep-operation 0.002))
                   (event-signal! ev 7)
                   (put-message ch 'sent)))
                (let ((woke (await-event-signal ev)))
                  (get-message ch)
                  (test-equal "cross-fiber await-event-signal" 7 (ok-value woke))))))

           ;; INV-F4: choice-operation non-loss (unselected eventfd keeps unread counter)
           (call-with-event-signal
            (lambda (ev1)
              (call-with-event-signal
               (lambda (ev2)
                 (event-signal! ev1 1)
                 (event-signal! ev2 1)
                 (let ((picked
                        (perform-operation
                         (choice-operation
                          (wrap-operation (event-signal-operation ev1) (lambda (r) (cons 'ev1 r)))
                          (wrap-operation (event-signal-operation ev2) (lambda (r) (cons 'ev2 r)))))))
                   (let* ((other (if (eq? (car picked) 'ev1) ev2 ev1))
                          (rem (event-signal-drain! other)))
                     (test-assert "choice-operation picked one eventfd" (ok? (cdr picked)))
                     (test-equal "unselected eventfd retains unread event (INV-F4)"
                                 1 (ok-value rem))))))))

           ;; Double-close idempotency and post-close EBADF
           (let ((ev (ok-value (make-event-signal))))
             (test-assert "first close-event-signal! ok" (ok? (close-event-signal! ev)))
             (test-assert "second close-event-signal! idempotent ok" (ok? (close-event-signal! ev)))
             (test-equal "post-close event-signal! returns GM_EBADF"
                         GM_EBADF (err-errno (event-signal! ev 1)))
             (test-equal "post-close event-signal-drain! returns GM_EBADF"
                         GM_EBADF (err-errno (event-signal-drain! ev))))))

         ;;; --- Group 6: timerfd (Fibers CML) ---
         (fibers-test-group "timerfd"
          (lambda ()
           (call-with-monotonic-timer
            (lambda (tm)
              (test-assert "monotonic-timer?" (monotonic-timer? tm))
              (let ((t0 (monotonic-ns)))
                (test-assert "one-shot timer-arm-ms!" (ok? (timer-arm-ms! tm 5)))
                (let ((r (await-timer tm))
                      (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
                  (test-assert "one-shot await-timer >= 1" (and (ok? r) (>= (ok-value r) 1)))
                  (test-assert "one-shot elapsed >= 3 ms" (>= dt-ms 3.0))))
              (test-assert "periodic timer-arm-ms!" (ok? (timer-arm-ms! tm 3 3)))
              (let ((r1 (await-timer tm))
                    (r2 (await-timer tm)))
                (test-assert "periodic tick 1" (and (ok? r1) (>= (ok-value r1) 1)))
                (test-assert "periodic tick 2" (and (ok? r2) (>= (ok-value r2) 1))))
              (test-assert "timer-disarm!" (ok? (timer-disarm! tm)))))

           ;; choice-operation nack cancellation
           (call-with-monotonic-timer
            (lambda (tm)
              (call-with-event-signal
               (lambda (ev)
                 (timer-arm-ms! tm 500)
                 (event-signal! ev 1)
                 (let ((winner
                        (perform-operation
                         (choice-operation
                          (wrap-operation (timer-operation tm) (lambda (_) 'timer))
                          (wrap-operation (event-signal-operation ev) (lambda (_) 'event))))))
                   (test-equal "choice-operation cancels slow timer via nack" 'event winner))))))

           (let ((tm (ok-value (make-monotonic-timer))))
             (close-timer! tm)
             (test-equal "post-close timer-arm-ms! returns GM_EBADF"
                         GM_EBADF (err-errno (timer-arm-ms! tm 5))))

           ;; F-11: Large uint64 timer clamping & empty bytevector zero-length slice safety
           (call-with-monotonic-timer
            (lambda (tm)
              (test-assert "timer-arm-ns! clamps uint64 max without overflow (F-11)"
                (ok? (timer-arm-ns! tm #xffffffffffffffff #x7fffffffffffffff)))
              (test-assert "timer-disarm! after clamped uint64 arm succeeds (F-11)"
                (ok? (timer-disarm! tm)))))
           (let ((empty-bv (make-bytevector 0)))
             (test-equal "gm-utf8-valid? on empty bv (F-11)" #t (gm-utf8-valid? empty-bv 0 0))
             (test-equal "gm-utf8-decode-lossy on empty bv (F-11)" "" (gm-utf8-decode-lossy empty-bv 0 0))
             (test-equal "gm-utf8-decode-strict on empty bv (F-11)" "" (gm-utf8-decode-strict empty-bv 0 0))
             (test-equal "gm-utf8-scan-prefix on empty bv (F-11)" 0 (gm-utf8-scan-prefix empty-bv 0 0))
             (test-equal "gm-utf8-trailing-incomplete on empty bv (F-11)"
                         0 (gm-utf8-trailing-incomplete empty-bv 0 0)))))

         ;;; --- Group 7: epoll (<fd-multiplexer>) ---
         (fibers-test-group "epoll"
          (lambda ()
           (call-with-fd-multiplexer
            (lambda (mux)
              (call-with-event-signal
               (lambda (ev1)
                 (call-with-event-signal
                  (lambda (ev2)
                    (test-equal "idle mux-poll-ready! returns 0 (non-blocking)"
                                0 (ok-value (mux-poll-ready! mux)))
                    (test-assert "mux-add! ev1" (ok? (mux-add! mux (event-signal-fd ev1) GM_EPOLLIN)))
                    (test-assert "mux-add! ev2" (ok? (mux-add! mux (event-signal-fd ev2) GM_EPOLLIN)))
                    (let ((ch (make-channel)))
                      (spawn-fiber
                       (lambda ()
                         (perform-operation (sleep-operation 0.002))
                         (event-signal! ev2 1)
                         (put-message ch 'done)))
                      (let ((n (await-mux-ready mux)))
                        (get-message ch)
                        (test-assert "await-mux-ready reports ready count >= 1"
                          (and (ok? n) (>= (ok-value n) 1)))
                        (test-equal "mux-ready-fd matches ev2"
                                    (event-signal-fd ev2) (mux-ready-fd mux 0))
                        (test-assert "mux-ready-events has GM_EPOLLIN"
                          (not (= 0 (logand (mux-ready-events mux 0) GM_EPOLLIN))))))
                    (event-signal-drain! ev2)
                    (test-assert "mux-mod! ev1"
                      (ok? (mux-mod! mux (event-signal-fd ev1) (logior GM_EPOLLIN GM_EPOLLET))))
                    (test-assert "mux-del! ev2" (ok? (mux-del! mux (event-signal-fd ev2))))
                    (event-signal! ev2 1)
                    (test-equal "deleted fd no longer reported by mux-poll-ready!"
                                0 (ok-value (mux-poll-ready! mux)))))))))

           (let ((mux (ok-value (make-fd-multiplexer))))
             (close-fd-multiplexer! mux)
             (test-equal "post-close mux-poll-ready! returns GM_EBADF"
                         GM_EBADF (err-errno (mux-poll-ready! mux))))

           ;; F-02: gm-epoll-poll! rejects immutable .go and bytecode bytevectors
           ;; without SIGSEGV, constant-pool corruption, or consuming EPOLLET edges
           (call-with-event-signal
            (lambda (ev)
              (let ((epfd (gm-epoll-create)))
                (with-exception-handler
                  (lambda (ex)
                    (false-if-exception (close-fd! epfd))
                    (raise-exception ex))
                  (lambda ()
                    (test-equal "gm-epoll-ctl! add EPOLLET eventfd (F-02)"
                                0 (gm-epoll-ctl! epfd GM_EPOLL_CTL_ADD
                                                 (event-signal-fd ev)
                                                 (logior GM_EPOLLIN GM_EPOLLET)))
                    (test-assert "signal eventfd before immutable poll (F-02)"
                      (ok? (event-signal! ev 1)))
                    (test-assert "gm-epoll-poll! rejects .go immutable fds-bv (F-02)"
                      (raises-wrong-type-arg?
                       (lambda () (gm-epoll-poll! epfd f02-go-bv8 (make-bytevector 8 0)))))
                    (test-assert "gm-epoll-poll! rejects .go immutable events-bv (F-02)"
                      (raises-wrong-type-arg?
                       (lambda () (gm-epoll-poll! epfd (make-bytevector 8 0) f02-go-bv8))))
                    (test-assert "gm-epoll-poll! rejects 0-length .go immutable fds-bv (F-02)"
                      (raises-wrong-type-arg?
                       (lambda () (gm-epoll-poll! epfd f02-go-bv0 (make-bytevector 8 0)))))
                    (test-assert "gm-epoll-poll! rejects heap bytecode constant-pool bv (F-02)"
                      (raises-wrong-type-arg?
                       (lambda () (gm-epoll-poll! epfd (f02-heap-lit-fn) (make-bytevector 8 0)))))
                    (test-equal "heap bytecode constant-pool bv uncorrupted after gm-epoll-poll! (F-02)"
                                #vu8(10 20 30 40 50 60 70 80) (f02-heap-lit-fn))
                    (let ((mut-fds (make-bytevector 8 0))
                          (mut-evs (make-bytevector 8 0)))
                      (test-equal "EPOLLET edge preserved after rejected gm-epoll-poll! calls (F-02)"
                                  1 (gm-epoll-poll! epfd mut-fds mut-evs)))
                    (close-fd! epfd))
                  #:unwind? #t))))

            ;; F-08: Bounded <fd-multiplexer> capacity & checked ready-batch indexing
            (test-equal "GM_EPOLL_MAX_BATCH equals 256 (F-08)" 256 GM_EPOLL_MAX_BATCH)
            (test-assert "make-fd-multiplexer rejects capacity 0 (F-08)"
              (raises-assertion? (lambda () (make-fd-multiplexer 0))))
            (test-assert "make-fd-multiplexer rejects capacity -1 (F-08)"
              (raises-assertion? (lambda () (make-fd-multiplexer -1))))
            (test-assert "make-fd-multiplexer rejects capacity > GM_EPOLL_MAX_BATCH (F-08)"
              (raises-assertion? (lambda () (make-fd-multiplexer (+ GM_EPOLL_MAX_BATCH 1)))))
            (test-assert "make-fd-multiplexer rejects huge capacity 10^9 without OOM (F-08)"
              (raises-assertion? (lambda () (make-fd-multiplexer (expt 10 9)))))
            (test-assert "make-fd-multiplexer rejects inexact capacity 1.5 (F-08)"
              (raises-assertion? (lambda () (make-fd-multiplexer 1.5))))
            (test-assert "make-fd-multiplexer rejects non-integer capacity (F-08)"
              (raises-assertion? (lambda () (make-fd-multiplexer 'bad))))
            (call-with-fd-multiplexer
             (lambda (m1)
               (test-equal "make-fd-multiplexer accepts min capacity 1 (F-08)" 1 (mux-capacity m1)))
             #:capacity 1)
            (call-with-fd-multiplexer
             (lambda (mmax)
               (test-equal "make-fd-multiplexer accepts max capacity 256 (F-08)"
                           GM_EPOLL_MAX_BATCH (mux-capacity mmax)))
             #:capacity GM_EPOLL_MAX_BATCH)

            (call-with-event-signal
             (lambda (ev1)
               (call-with-event-signal
                (lambda (ev2)
                  (let ((mux (ok-value (make-fd-multiplexer 4))))
                    ;; Before any poll: ready-count = 0, index 0 must NOT return 0 (STDIN_FILENO)
                    (test-equal "fresh mux-ready-count is 0 (F-08)" 0 (mux-ready-count mux))
                    (test-assert "unpolled mux-ready-fd 0 raises assertion (F-08)"
                      (raises-assertion? (lambda () (mux-ready-fd mux 0))))
                    (test-assert "unpolled mux-ready-events 0 raises assertion (F-08)"
                      (raises-assertion? (lambda () (mux-ready-events mux 0))))

                    (mux-add! mux (event-signal-fd ev1) GM_EPOLLIN)
                    (mux-add! mux (event-signal-fd ev2) GM_EPOLLIN)

                    ;; Poll with 2 ready FDs
                    (event-signal! ev1 1)
                    (event-signal! ev2 1)
                    (test-equal "poll 2 ready FDs returns 2 (F-08)" 2 (ok-value (mux-poll-ready! mux)))
                    (test-equal "mux-ready-count is 2 after 2-ready poll (F-08)" 2 (mux-ready-count mux))
                    (let ((f0 (mux-ready-fd mux 0))
                          (f1 (mux-ready-fd mux 1)))
                      (test-assert "ready indices 0..1 return ev1 and ev2 (F-08)"
                        (or (and (= f0 (event-signal-fd ev1)) (= f1 (event-signal-fd ev2)))
                            (and (= f0 (event-signal-fd ev2)) (= f1 (event-signal-fd ev1))))))
                    (test-assert "ready-events index 0..1 valid (F-08)"
                      (and (not (= 0 (logand (mux-ready-events mux 0) GM_EPOLLIN)))
                           (not (= 0 (logand (mux-ready-events mux 1) GM_EPOLLIN)))))
                    (test-assert "mux-ready-fd rejects negative idx -1 (F-08)"
                      (raises-assertion? (lambda () (mux-ready-fd mux -1))))
                    (test-assert "mux-ready-fd rejects idx == ready-count (F-08)"
                      (raises-assertion? (lambda () (mux-ready-fd mux 2))))
                    (test-assert "mux-ready-fd rejects idx > ready-count (F-08)"
                      (raises-assertion? (lambda () (mux-ready-fd mux 3))))
                    (test-assert "mux-ready-events rejects inexact idx 1.0 (F-08)"
                      (raises-assertion? (lambda () (mux-ready-events mux 1.0))))

                    ;; Shrink batch from 2 -> 1: stale slot 1 must become inaccessible
                    (event-signal-drain! ev1)
                    (event-signal-drain! ev2)
                    (event-signal! ev1 1)
                    (test-equal "poll 1 ready FD returns 1 (F-08)" 1 (ok-value (mux-poll-ready! mux)))
                    (test-equal "mux-ready-count shrinks to 1 (F-08)" 1 (mux-ready-count mux))
                    (test-equal "shrunk batch index 0 returns ev1 (F-08)"
                                (event-signal-fd ev1) (mux-ready-fd mux 0))
                    (test-assert "shrunk batch stale slot 1 raises assertion (F-08)"
                      (raises-assertion? (lambda () (mux-ready-fd mux 1))))
                    (test-assert "shrunk batch stale events slot 1 raises assertion (F-08)"
                      (raises-assertion? (lambda () (mux-ready-events mux 1))))

                    ;; Shrink batch from 1 -> 0: slot 0 must become inaccessible
                    (event-signal-drain! ev1)
                    (test-equal "poll 0 ready FDs returns 0 (F-08)" 0 (ok-value (mux-poll-ready! mux)))
                    (test-equal "mux-ready-count resets to 0 (F-08)" 0 (mux-ready-count mux))
                    (test-assert "zero-ready batch slot 0 raises assertion (F-08)"
                      (raises-assertion? (lambda () (mux-ready-fd mux 0))))

                    ;; Populated batch followed by close-fd-multiplexer! resets ready-count to 0
                    (event-signal! ev2 1)
                    (test-equal "poll 1 ready FD before close (F-08)" 1 (ok-value (mux-poll-ready! mux)))
                    (test-equal "mux-ready-count is 1 before close (F-08)" 1 (mux-ready-count mux))
                    (close-fd-multiplexer! mux)
                    (test-equal "close-fd-multiplexer! resets mux-ready-count to 0 (F-08)"
                                0 (mux-ready-count mux))
                    (test-assert "post-close mux-ready-fd 0 raises assertion (F-08)"
                      (raises-assertion? (lambda () (mux-ready-fd mux 0))))
                    (test-assert "post-close mux-ready-events 0 raises assertion (F-08)"
                      (raises-assertion? (lambda () (mux-ready-events mux 0)))))))))

            ;; F-08 / INV-E2: Contract validation on non-<fd-multiplexer> arguments
            (test-assert "mux-fd rejects non-multiplexer (F-08)"
              (raises-assertion? (lambda () (mux-fd 'not-a-mux))))
            (test-assert "mux-capacity rejects non-multiplexer (F-08)"
              (raises-assertion? (lambda () (mux-capacity 'not-a-mux))))
            (test-assert "mux-ready-count rejects non-multiplexer (F-08)"
              (raises-assertion? (lambda () (mux-ready-count 'not-a-mux))))
            (test-assert "mux-ready-fd rejects non-multiplexer (F-08)"
              (raises-assertion? (lambda () (mux-ready-fd 'not-a-mux 0))))
            (test-assert "mux-ready-events rejects non-multiplexer (F-08)"
              (raises-assertion? (lambda () (mux-ready-events 'not-a-mux 0))))
            (test-assert "close-fd-multiplexer! rejects non-multiplexer (F-08)"
              (raises-assertion? (lambda () (close-fd-multiplexer! 'not-a-mux))))))

         ;;; --- Group 8: signalfd (SIGUSR1, SIGINT, forbidden signals — INV-F5) ---
         (fibers-test-group "signalfd"
          (lambda ()
           (call-with-signal-watcher
            (list GM_SIGUSR1)
            (lambda (w)
              (test-assert "signal-watcher?" (signal-watcher? w))
              (test-equal "idle signal-watcher-read! returns #f"
                          #f (ok-value (signal-watcher-read! w)))
              (let ((ch (make-channel)))
                (spawn-fiber
                 (lambda ()
                   (perform-operation (sleep-operation 0.002))
                   (kill (getpid) SIGUSR1)
                   (put-message ch 'sent)))
                (let ((r (await-signal w)))
                  (get-message ch)
                  (test-assert "await-signal receives SIGUSR1 with self pid"
                    (and (ok? r)
                         (signal-info? (ok-value r))
                         (= (signal-info-signo (ok-value r)) GM_SIGUSR1)
                         (= (signal-info-pid (ok-value r)) (getpid))))))))

           (call-with-signal-watcher
            (list GM_SIGINT)
            (lambda (w)
              (let ((ch (make-channel)))
                (spawn-fiber
                 (lambda ()
                   (perform-operation (sleep-operation 0.002))
                   (kill (getpid) SIGINT)
                   (put-message ch 'sent)))
                (let ((r (await-signal w)))
                  (get-message ch)
                  (test-assert "await-signal catches SIGINT under parallel Fibers (INV-F5)"
                    (and (ok? r)
                         (= (signal-info-signo (ok-value r)) GM_SIGINT)))))))

           (let ((sigpwr (guile-signal 'SIGPWR 30))
                 (sigxcpu (guile-signal 'SIGXCPU 24))
                 (sigalrm (guile-signal 'SIGALRM 14))
                 (sigpipe (guile-signal 'SIGPIPE 13))
                 (sigabrt (guile-signal 'SIGABRT 6))
                 (sigquit (guile-signal 'SIGQUIT 3)))
             (test-equal "reject SIGKILL" GM_EINVAL (err-errno (make-signal-watcher (list SIGKILL))))
             (test-equal "reject SIGSTOP" GM_EINVAL (err-errno (make-signal-watcher (list SIGSTOP))))
             (test-equal "reject SIGSEGV" GM_EINVAL (err-errno (make-signal-watcher (list SIGSEGV))))
             (test-equal "reject SIGPWR" GM_EINVAL (err-errno (make-signal-watcher (list sigpwr))))
             (test-equal "reject SIGXCPU" GM_EINVAL (err-errno (make-signal-watcher (list sigxcpu))))
             ;; F-07: Allowlist enforcement & gm-signalfd-unblock! removal (INV-F5)
             (test-assert "gm-signalfd-unblock! not exported from (guixmacs kernel raw) (F-07)"
               (not (module-bound? (resolve-interface '(guixmacs kernel raw))
                                   'gm-signalfd-unblock!)))
             (test-assert "gm-signalfd-unblock! not defined in (guixmacs kernel raw) (F-07)"
               (not (module-bound? (resolve-module '(guixmacs kernel raw))
                                   'gm-signalfd-unblock!)))
             (test-assert "accept all 7 boot-blocked managed signals (F-07)"
               (ok? (call-with-signal-watcher
                     (list GM_SIGINT GM_SIGTERM GM_SIGHUP GM_SIGCHLD
                           GM_SIGWINCH GM_SIGUSR1 GM_SIGUSR2)
                     (lambda (w) (ok (signal-watcher? w))))))
             (test-equal "reject non-boot-blocked SIGALRM (F-07)"
                         GM_EINVAL (err-errno (make-signal-watcher (list sigalrm))))
             (test-equal "reject non-boot-blocked SIGPIPE (F-07)"
                         GM_EINVAL (err-errno (make-signal-watcher (list sigpipe))))
             (test-equal "reject non-boot-blocked SIGABRT (F-07)"
                         GM_EINVAL (err-errno (make-signal-watcher (list sigabrt))))
             (test-equal "reject non-boot-blocked SIGQUIT (F-07)"
                         GM_EINVAL (err-errno (make-signal-watcher (list sigquit))))
             (test-equal "reject signal 0 (F-07)"
                         GM_EINVAL (err-errno (make-signal-watcher (list 0))))
             (test-equal "reject negative signal -1 (F-07)"
                         GM_EINVAL (err-errno (make-signal-watcher (list -1)))))

           ;; F-07: Stale g_sfd_entries purge when recycled FD has default_bits == 0
           (let ((child-expr
                  "(begin
                     (use-modules (guixmacs kernel raw))
                     (sigaction GM_SIGINT SIG_DFL)
                     (gc)
                     (usleep 5000)
                     (let retry ((attempt 0))
                       (when (>= attempt 8) (exit 98))
                       (let ((fd1 (gm-signalfd-create (list GM_SIGINT))))
                         (when (< fd1 0) (exit 97))
                         (gm-fd-close! fd1)
                         (let ((fd2 (gm-signalfd-create (list GM_SIGUSR1))))
                           (when (< fd2 0) (exit 97))
                           (if (not (= fd1 fd2))
                               (begin
                                 (gm-signalfd-release-fd! fd1)
                                 (gm-signalfd-release-fd! fd2)
                                 (gm-fd-close! fd2)
                                 (retry (+ attempt 1)))
                               (begin
                                 (kill (getpid) GM_SIGINT)
                                 (usleep 500000)
                                 (gm-signalfd-release-fd! fd2)
                                 (gm-fd-close! fd2)
                                 (exit 88)))))))"))
             (call-with-pty
              (list "/proc/self/exe" "--eval" child-expr)
              (lambda (p)
                (let ((st (pty-wait p #:timeout-ms 5000)))
                  (test-assert "stale g_sfd_entries purge re-arms watchdog SIGINT delivery (F-07)"
                    (and (ok? st)
                         (eq? (pty-status-state (ok-value st)) 'signaled)
                         (= (pty-status-code (ok-value st)) GM_SIGINT)))))))

           ;; F-07: Watcher registration/teardown churn vs SIGINT delivery under parallel Fibers
           (let ((stop-churn (make-atomic-box #f))
                 (churn-err (make-atomic-box #f))
                 (churn-done (make-channel))
                 (caught-count 0))
             (spawn-fiber
              (lambda ()
                (let lp ((k 0))
                  (unless (atomic-box-ref stop-churn)
                    (let ((r (make-signal-watcher
                              (if (even? k) (list GM_SIGUSR1) (list GM_SIGINT)))))
                      (if (ok? r)
                          (close-signal-watcher! (ok-value r))
                          (atomic-box-set! churn-err r)))
                    (when (= (modulo k 8) 0)
                      (perform-operation (sleep-operation 0.0005)))
                    (lp (+ k 1))))
                (put-message churn-done 'done)))
             (let lp ((i 0))
               (when (< i 20)
                 (call-with-signal-watcher
                  (list GM_SIGINT)
                  (lambda (w)
                    (kill (getpid) GM_SIGINT)
                    (let ((r (await-signal w)))
                      (when (and (ok? r)
                                 (= (signal-info-signo (ok-value r)) GM_SIGINT))
                        (set! caught-count (+ caught-count 1))))))
                 (lp (+ i 1))))
             (atomic-box-set! stop-churn #t)
             (get-message churn-done)
             (test-equal "watcher churn sibling encountered zero errors (F-07)"
                         #f (atomic-box-ref churn-err))
             (test-equal "watcher churn delivered all 20 SIGINT signals without loss (F-07)"
                         20 caught-count))))

         ;;; --- Group 9: pty (stty size + resize + echo/UTF-8 + exit/signal + max-bytes) ---
         (fibers-test-group "pty"
          (lambda ()
           ;; Race-free stty size + live resize handshake
           (call-with-pty
            '("sh" "-c" "stty -echo; stty size; read _l; stty size")
            (lambda (p)
              (call-with-values (lambda () (pty-read-first-line p))
                (lambda (line1 leftover)
                  (test-equal "initial PTY stty size 24x80" "24 80" line1)
                  (test-assert "pty-resize! 40x120 with xpixels/ypixels"
                    (ok? (pty-resize! p 40 120 #:xpixels 960 #:ypixels 640)))
                  (test-assert "pty-write-all unblocks child" (ok? (pty-write-all p "go\n")))
                  (let* ((rest-r (pty-read-all p))
                         (rest-str (string-append leftover (utf8->string-lossy (ok-value rest-r))))
                         (st (pty-wait p)))
                    (test-equal "resized PTY stty size 40x120" "40 120" (trim-crlf rest-str))
                    (test-assert "stty child exited 0"
                      (and (ok? st)
                           (eq? (pty-status-state (ok-value st)) 'exited)
                           (= (pty-status-code (ok-value st)) 0)))))))
            #:rows 24 #:cols 80)

           ;; Bidirectional UTF-8 echo (race-free READY handshake after stty -echo)
           (call-with-pty
            '("sh" "-c" "stty -echo; printf 'READY\\n'; IFS= read -r line; printf 'ECHO:%s\\n' \"$line\"")
            (lambda (p)
              (call-with-values (lambda () (pty-read-first-line p))
                (lambda (ready leftover)
                  (test-equal "PTY echo child ready" "READY" ready)
                  (test-assert "pty-write-all UTF-8 string"
                    (ok? (pty-write-all p "hello-guixmacs-λ\n")))
                  (let* ((out (pty-read-all p))
                         (text (and (ok? out)
                                    (trim-crlf
                                     (string-append leftover
                                                    (utf8->string-lossy (ok-value out))))))
                         (st (pty-wait p)))
                    (test-equal "PTY echo UTF-8 round-trip" "ECHO:hello-guixmacs-λ" text)
                    (test-assert "echo child exited 0"
                      (and (ok? st)
                           (eq? (pty-status-state (ok-value st)) 'exited)
                           (= (pty-status-code (ok-value st)) 0))))))))

           ;; Bounded pty-read-all #:max-bytes
           (call-with-pty
            '("sh" "-c" "printf 12345")
            (lambda (p)
              (let ((r (pty-read-all p #:max-bytes 5)))
                (test-equal "pty-read-all exact max-bytes ok"
                            (string->utf8 "12345") (and (ok? r) (ok-value r)))
                (pty-wait p))))

           (call-with-pty
            '("sh" "-c" "printf 123456")
            (lambda (p)
              (let ((r (pty-read-all p #:max-bytes 5)))
                (test-equal "pty-read-all overflow -> GM_EFBIG" GM_EFBIG (err-errno r))
                (pty-wait p))))

           (call-with-pty
            '("sh" "-c" "true")
            (lambda (p)
              (let ((r (pty-read-all p #:max-bytes 0)))
                (test-equal "pty-read-all max-bytes=0 empty -> #vu8()"
                            0 (and (ok? r) (bytevector-length (ok-value r))))
                (pty-wait p))))

           (call-with-pty
            '("sh" "-c" "printf x")
            (lambda (p)
              (let ((r (pty-read-all p #:max-bytes 0)))
                (test-equal "pty-read-all max-bytes=0 non-empty -> GM_EFBIG"
                            GM_EFBIG (err-errno r))
                (pty-wait p))))

           ;; Non-zero exit status and signal termination + timeout
           (call-with-pty
            '("sh" "-c" "exit 42")
            (lambda (p)
              (let ((st (pty-wait p)))
                (test-assert "pty-wait exit 42"
                  (and (ok? st)
                       (eq? (pty-status-state (ok-value st)) 'exited)
                       (= (pty-status-code (ok-value st)) 42))))))

           (call-with-pty
            '("sh" "-c" "sleep 30")
            (lambda (p)
              (let ((tmo (pty-wait p #:timeout-ms 15)))
                (test-equal "pty-wait timeout on running child"
                            'timeout (and (ok? tmo) (pty-status-state (ok-value tmo)))))
              (test-assert "pty-kill! SIGTERM" (ok? (pty-kill! p SIGTERM)))
              (let ((st (pty-wait p)))
                (test-assert "pty-wait signaled SIGTERM"
                  (and (ok? st)
                       (eq? (pty-status-state (ok-value st)) 'signaled)
                       (= (pty-status-code (ok-value st)) SIGTERM))))))

           ;; Resize bounds validation (Scheme + C) and closed PTY EBADF
           (let ((p (ok-value (pty-spawn '("sh" "-c" "sleep 5")))))
             (test-assert "pty-resize! rejects rows=0"
               (raises-assertion? (lambda () (pty-resize! p 0 80))))
             (test-assert "pty-resize! rejects cols=65536"
               (raises-assertion? (lambda () (pty-resize! p 24 65536))))
             (test-assert "pty-resize! rejects xpixels=-1"
               (raises-assertion? (lambda () (pty-resize! p 24 80 #:xpixels -1))))
             (test-assert "pty-resize! rejects ypixels=65536"
               (raises-assertion? (lambda () (pty-resize! p 24 80 #:ypixels 65536))))
             (test-assert "pty-read-all rejects negative max-bytes"
               (raises-assertion? (lambda () (pty-read-all p #:max-bytes -1))))
             (test-assert "gm-pty-resize! C rejects xpix=-1"
               (raises-any? (lambda () (gm-pty-resize! (pty-fd p) 24 80 -1 0))))
             (test-assert "gm-pty-resize! C rejects ypix=65536"
               (raises-any? (lambda () (gm-pty-resize! (pty-fd p) 24 80 0 65536))))
             (pty-kill! p SIGKILL)
             (pty-wait p)
             (pty-close! p)
             (test-equal "closed pty-resize! returns GM_EBADF"
                         GM_EBADF (err-errno (pty-resize! p 24 80))))

           ;; F-04: resolve_executable_at PATH_MAX & overflow bounds
           (let ((huge-seg (make-string 4100 #\x))
                 (sys-path (or (getenv "PATH") "/bin:/usr/bin")))
             (test-equal "pty-spawn overlong bare argv[0] -> GM_ENAMETOOLONG (F-04)"
                         GM_ENAMETOOLONG
                         (err-errno (pty-spawn (list huge-seg))))
             (test-equal "pty-spawn overlong slash argv[0] -> GM_ENAMETOOLONG (F-04)"
                         GM_ENAMETOOLONG
                         (err-errno (pty-spawn (list (string-append "/" huge-seg)))))
             (test-equal "pty-spawn overlong-only PATH -> GM_ENAMETOOLONG (F-04)"
                         GM_ENAMETOOLONG
                         (err-errno (pty-spawn '("sh" "-c" "true")
                                               #:env (list (string-append "PATH=" huge-seg)))))
             (test-assert "pty-spawn skips overlong PATH segment and resolves later entry (F-04)"
               (ok? (call-with-pty
                     '("sh" "-c" "exit 0")
                     (lambda (p) (pty-wait p))
                     #:env (list (string-append "PATH=" huge-seg ":" sys-path))))))

           ;; F-05: External waitpid (ECHILD) sticky GM_PTY_LOST state, pidfd_send_signal,
           ;; and zombie reap-before-kill (never signaling recycled PIDs/PGIDs)
           (let* ((before-pfds (open-pidfds))
                  (p (ok-value (pty-spawn '("sh" "-c" "exit 0")))))
             (pty-read-all p)
             (let ((wp (waitpid (pty-pid p))))
               (test-equal "external waitpid reaped PTY child (F-05)"
                           (pty-pid p) (car wp)))
             (test-equal "pty-kill! group?=#t on externally-reaped child -> GM_ESRCH (F-05)"
                         GM_ESRCH (err-errno (pty-kill! p SIGTERM #:group? #t)))
             (test-equal "pty-kill! group?=#f on externally-reaped child -> GM_ESRCH (F-05)"
                         GM_ESRCH (err-errno (pty-kill! p SIGTERM #:group? #f)))
             (test-equal "pty-wait on externally-reaped child -> GM_ECHILD (F-05)"
                         GM_ECHILD (err-errno (pty-wait p)))
             (test-equal "second pty-waitpid-now returns sticky GM_ECHILD (F-05)"
                         GM_ECHILD (err-errno (pty-waitpid-now p)))
             (pty-close! p)
             (test-equal "pidfd closed immediately on ECHILD (F-05 / INV-F2)"
                         '() (lset-difference = (open-pidfds) before-pfds)))

           (call-with-values
               (lambda () (gm-pty-spawn '("sh" "-c" "exit 0") #f #f 24 80))
             (lambda (raw _err)
               (let ((fd (gm-pty-detach-fd! raw))
                     (pfd (gm-pty-detach-pidfd! raw)))
                 (when (>= fd 0) (close-fd! fd))
                 (when (>= pfd 0) (close-fd! pfd)))
               (waitpid (gm-pty-pid raw))
               (let* ((t0 (monotonic-ns))
                      (rc (gm-pty-reap-terminate! raw 250))
                      (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
                 (test-equal "gm-pty-reap-terminate! returns #t on ECHILD (F-05)" #t rc)
                 (test-assert "gm-pty-reap-terminate! did not spin/sleep 250ms on ECHILD (F-05)"
                   (< dt-ms 100.0)))
               (gm-pty-close! raw)))

           (call-with-pty
            '("sh" "-c" "sleep 30")
            (lambda (p)
              (test-assert "pty-kill! #:group? #f SIGTERM via pidfd_send_signal (F-05)"
                (ok? (pty-kill! p SIGTERM #:group? #f)))
              (let ((st (pty-wait p)))
                (test-assert "pty-wait reports signaled SIGTERM after #:group? #f kill (F-05)"
                  (and (ok? st)
                       (eq? (pty-status-state (ok-value st)) 'signaled)
                       (= (pty-status-code (ok-value st)) SIGTERM))))))

           (call-with-pty
            '("sh" "-c" "exit 7")
            (lambda (p)
              (define (pid-zombie? pid)
                (let ((fd (false-if-exception
                           (open-fdes (string-append "/proc/" (number->string pid) "/stat")
                                      (logior O_RDONLY O_NONBLOCK)))))
                  (if (not fd)
                      #f
                      (let* ((bv (make-bytevector 256 0))
                             (n (gm-pty-read! fd bv 0 256)))
                        (close-fdes fd)
                        (and (integer? n) (> n 0)
                             (string-contains (gm-utf8-decode-lossy bv 0 n) ") Z ")
                             #t)))))
              (pty-read-all p)
              (let wait-z ((k 0))
                (when (and (< k 40) (not (pid-zombie? (pty-pid p))))
                  (perform-operation (sleep-operation 0.005))
                  (wait-z (+ k 1))))
              (test-equal "pty-kill! on unreaped zombie reaps first and returns GM_ESRCH (F-05)"
                          GM_ESRCH (err-errno (pty-kill! p SIGKILL)))
              (let ((st (pty-wait p)))
                (test-assert "subsequent pty-wait preserves zombie exit code 7 (F-05)"
                  (and (ok? st)
                       (eq? (pty-status-state (ok-value st)) 'exited)
                       (= (pty-status-code (ok-value st)) 7))))))

           ;; F-02: gm-pty-read! rejects immutable .go and bytecode bytevectors
           ;; without SIGSEGV, constant-pool corruption, or draining PTY bytes;
           ;; read-only gm-pty-write! and gm-utf8-* accept .go immutable literals
           (test-assert "gm-utf8-valid? accepts .go immutable bytevector (F-02)"
             (gm-utf8-valid? f02-go-ascii 0 4))
           (test-equal "gm-utf8-decode-lossy accepts .go immutable bytevector (F-02)"
                       "ABC\n" (gm-utf8-decode-lossy f02-go-ascii 0 4))
           (test-assert "gm-utf8-decode-strict accepts .go immutable bytevector (F-02)"
             (call-with-values
                 (lambda () (gm-utf8-decode-strict f02-go-ascii 0 4))
               (lambda (s bad) (and (not bad) (string=? s "ABC\n")))))
           (call-with-pty
            '("sh" "-c" "stty -echo; printf 'R\\n'; IFS= read -r line; printf 'GOT:%s\\n' \"$line\"")
            (lambda (p)
              (await-fd-readable (pty-fd p))
              (test-assert "gm-pty-read! rejects .go immutable bv without SIGSEGV (F-02)"
                (raises-wrong-type-arg?
                 (lambda () (gm-pty-read! (pty-fd p) f02-go-bv8 0 8))))
              (test-assert "gm-pty-read! rejects 0-length .go immutable bv (F-02)"
                (raises-wrong-type-arg?
                 (lambda () (gm-pty-read! (pty-fd p) f02-go-bv0 0 0))))
              (test-assert "gm-pty-read! rejects heap bytecode constant-pool bv (F-02)"
                (raises-wrong-type-arg?
                 (lambda () (gm-pty-read! (pty-fd p) (f02-heap-lit-fn) 0 4))))
              (test-equal "heap bytecode constant-pool bv uncorrupted after gm-pty-read! (F-02)"
                          #vu8(10 20 30 40 50 60 70 80) (f02-heap-lit-fn))
              (call-with-values (lambda () (pty-read-first-line p))
                (lambda (ready leftover)
                  (test-equal "PTY unread bytes preserved after rejected gm-pty-read! (F-02)"
                              "R" ready)
                  (test-equal "gm-pty-write! accepts .go immutable bytevector (F-02)"
                              4 (gm-pty-write! (pty-fd p) f02-go-ascii 0 4))
                  (let* ((out (pty-read-all p))
                         (txt (and (ok? out)
                                   (trim-crlf
                                    (string-append leftover
                                                   (utf8->string-lossy (ok-value out)))))))
                    (test-equal "PTY received .go immutable bytevector payload (F-02)"
                                "GOT:ABC" txt)
                    (pty-wait p))))))

           ;; F-01 / INV-F2: unclosed <pty> collected by GC runs close-fdes
           ;; (triggering Guile fdes-finalizers) on both master_fd and pidfd
           ;; rather than raw C close(2) in pty_finalizer.
           (let ((master-fin-box (make-atomic-box #f))
                 (pidfd-fin-box (make-atomic-box #f)))
             (define (spawn-unclosed-pty!)
               (let* ((before-pfds (open-pidfds))
                      (p (ok-value (pty-spawn '("sh" "-c" "true"))))
                      (mfd-num (pty-fd p))
                      (after-pfds (open-pidfds))
                      (new-pfds (lset-difference = after-pfds before-pfds)))
                 (add-fdes-finalizer!
                  mfd-num
                  (lambda (_fd) (atomic-box-set! master-fin-box #t)))
                 (if (pair? new-pfds)
                     (add-fdes-finalizer!
                      (car new-pfds)
                      (lambda (_fd) (atomic-box-set! pidfd-fin-box #t)))
                     (atomic-box-set! pidfd-fin-box 'unsupported))
                 #f))
             (spawn-unclosed-pty!)
             (scrub-vm-stack 256)
             (let wait-gc ((attempt 0))
               (when (and (< attempt 50)
                          (not (and (atomic-box-ref master-fin-box)
                                    (atomic-box-ref pidfd-fin-box))))
                 (make-bytevector 1024 0)
                 (gc)
                 (perform-operation (sleep-operation 0.010))
                 (wait-gc (+ attempt 1))))
             (test-assert "GC of unclosed <pty> runs fdes-finalizer on master_fd (F-01 / INV-F2)"
               (eq? (atomic-box-ref master-fin-box) #t))
             (test-assert "GC of unclosed <pty> runs fdes-finalizer on pidfd (F-01 / INV-F2)"
               (and (atomic-box-ref pidfd-fin-box) #t)))

           ;; F-01-R1: adopt-managed-fd! single-owner handoff & negative/abort safety
           (test-assert "adopt-managed-fd! rejects non-procedure (F-01-R1)"
             (raises-assertion? (lambda () (adopt-managed-fd! 42))))
           (test-assert "adopt-managed-fd! rejects non-integer detach return (F-01-R1)"
             (raises-assertion? (lambda () (adopt-managed-fd! (lambda () 'bad)))))
           (let ((neg-mfd (adopt-managed-fd! (lambda () -1))))
             (test-equal "adopt-managed-fd! -1 leaves fd at -1 (F-01-R1)"
                         -1 (managed-fd-fd neg-mfd))
             (test-assert "managed-fd-close! on -1 adopted mfd is ok no-op (F-01-R1)"
               (ok? (managed-fd-close! neg-mfd))))
           (test-assert "adopt-managed-fd! propagates detach-thunk exception cleanly (F-01-R1)"
             (raises-assertion?
              (lambda ()
                (adopt-managed-fd!
                 (lambda () (raise-assertion-error 'test "detach boom"))))))
           (let ((adopted-fin-box (make-atomic-box #f)))
             (define (alloc-unclosed-adopted-evfd!)
               (let ((evfd (gm-eventfd-create 0)))
                 (add-fdes-finalizer!
                  evfd
                  (lambda (_fd) (atomic-box-set! adopted-fin-box #t)))
                 (adopt-managed-fd! (lambda () evfd))
                 #f))
             (alloc-unclosed-adopted-evfd!)
             (scrub-vm-stack 256)
             (let wait-adopt-gc ((k 0))
               (when (and (< k 50) (not (atomic-box-ref adopted-fin-box)))
                 (make-bytevector 1024 0)
                 (gc)
                 (perform-operation (sleep-operation 0.005))
                 (wait-adopt-gc (+ k 1))))
             (test-assert "GC of unclosed adopt-managed-fd! runs fdes-finalizer (F-01-R1)"
               (eq? (atomic-box-ref adopted-fin-box) #t)))

           ;; F-01-R1: system-async-mark cancellation bombardment across pty-spawn
           ;; verifies zero two-owner / recycled-FD double-close on canary descriptors
           (let ((before-pfds (open-pidfds))
                 (canaries (list->vector
                            (map (lambda (_) (ok-value (make-event-signal)))
                                 '(0 1 2 3 4 5 6 7))))
                 (cancel-tag (make-prompt-tag 'f01-r1-cancel))
                 (armed-box (make-atomic-box #f))
                 (target-thr-box (make-atomic-box #f))
                 (stop-bomber-box (make-atomic-box #f))
                 (bomber-done (make-channel))
                 (canary-err #f))
             (spawn-fiber
              (lambda ()
                (let lp ()
                  (unless (atomic-box-ref stop-bomber-box)
                    (let ((thr (atomic-box-ref target-thr-box)))
                      (when (and thr (atomic-box-ref armed-box))
                        (system-async-mark
                         (lambda ()
                           (when (and (eq? (current-thread) thr)
                                      (eq? (atomic-box-compare-and-swap! armed-box #t #f) #t))
                             (abort-to-prompt cancel-tag 'interrupted)))
                         thr)))
                    (perform-operation (sleep-operation 0.0005))
                    (lp)))
                (put-message bomber-done 'done)))
             (let lp ((i 0))
               (when (< i 24)
                 (let ((outcome
                        (call-with-prompt
                         cancel-tag
                         (lambda ()
                           (dynamic-wind
                             (lambda () #f)
                             (lambda ()
                               (atomic-box-set! target-thr-box (current-thread))
                               (atomic-box-set! armed-box #t)
                               (let ((r (pty-spawn '("sh" "-c" "true"))))
                                 (atomic-box-set! armed-box #f)
                                 r))
                             (lambda ()
                               (atomic-box-set! armed-box #f))))
                         (lambda (_k tag) tag))))
                   (when (and (result? outcome) (ok? outcome))
                     (let ((p (ok-value outcome)))
                       (pty-close! p)
                       (pty-wait p)))
                   (let* ((slot (modulo i 8))
                          (old-ev (vector-ref canaries slot)))
                     (unless (and (ok? (event-signal! old-ev 1))
                                  (ok? (event-signal-drain! old-ev))
                                  (ok? (close-event-signal! old-ev)))
                       (set! canary-err (list 'clobbered-canary i)))
                     (let ((fresh (make-event-signal)))
                       (if (ok? fresh)
                           (vector-set! canaries slot (ok-value fresh))
                           (set! canary-err (list 'fresh-failed fresh)))))
                   (when (= (modulo i 6) 5)
                     (scrub-vm-stack 128)
                     (gc))
                   (lp (+ i 1)))))
             (atomic-box-set! stop-bomber-box #t)
             (get-message bomber-done)
             (scrub-vm-stack 256)
             (let drain-gc ((k 0))
               (when (and (< k 50)
                          (or (< k 3)
                              (not (null? (lset-difference = (open-pidfds) before-pfds)))))
                 (make-bytevector 1024 0)
                 (gc)
                 (perform-operation (sleep-operation 0.005))
                 (drain-gc (+ k 1))))
             (let lp ((slot 0))
               (when (< slot 8)
                 (let ((ev (vector-ref canaries slot)))
                   (unless (and (ok? (event-signal! ev 1))
                                (ok? (event-signal-drain! ev))
                                (ok? (close-event-signal! ev)))
                     (set! canary-err (list 'final-clobbered slot))))
                 (lp (+ slot 1))))
             (test-equal "zero canary FD double-closes under async pty-spawn interrupts (F-01-R1)"
                         #f canary-err)
             (test-equal "zero leaked pidfds after async-interrupted pty-spawn + GC (F-01-R1)"
                         '() (lset-difference = (open-pidfds) before-pfds)))

           ;; F-01-R2: Direct integer-FD O_NONBLOCK enforcement on gm-pty-read! / gm-pty-write!
           (let* ((pp (pipe))
                  (rport (car pp))
                  (wport (cdr pp))
                  (rfd (fileno rport))
                  (wfd (fileno wport))
                  (bv (make-bytevector 8 65)))
             (with-exception-handler
               (lambda (ex)
                 (false-if-exception (close-port rport))
                 (false-if-exception (close-port wport))
                 (raise-exception ex))
               (lambda ()
                 (test-equal "gm-pty-read! rejects negative direct fd -> -GM_EBADF (F-01-R2)"
                             (- GM_EBADF) (gm-pty-read! -1 bv 0 4))
                 (test-equal "gm-pty-write! rejects negative direct fd -> -GM_EBADF (F-01-R2)"
                             (- GM_EBADF) (gm-pty-write! -1 bv 0 4))
                 (test-equal "gm-pty-read! rejects closed direct fd even count=0 -> -GM_EBADF (F-01-R2)"
                             (- GM_EBADF) (gm-pty-read! 999999 bv 0 0))
                 (test-equal "gm-pty-write! rejects closed direct fd even count=0 -> -GM_EBADF (F-01-R2)"
                             (- GM_EBADF) (gm-pty-write! 999999 bv 0 0))
                 (test-equal "gm-pty-read! rejects blocking pipe fd -> -GM_EINVAL (F-01-R2 / INV-C2)"
                             (- GM_EINVAL) (gm-pty-read! rfd bv 0 4))
                 (test-equal "gm-pty-read! count=0 rejects blocking pipe fd -> -GM_EINVAL (F-01-R2)"
                             (- GM_EINVAL) (gm-pty-read! rfd bv 0 0))
                 (test-equal "gm-pty-write! rejects blocking pipe fd -> -GM_EINVAL (F-01-R2 / INV-C2)"
                             (- GM_EINVAL) (gm-pty-write! wfd bv 0 4))
                 (test-equal "gm-pty-write! count=0 rejects blocking pipe fd -> -GM_EINVAL (F-01-R2)"
                             (- GM_EINVAL) (gm-pty-write! wfd bv 0 0))
                 (test-equal "gm-fd-set-nonblock! rfd succeeds (F-01-R2)"
                             0 (gm-fd-set-nonblock! rfd))
                 (test-equal "gm-fd-set-nonblock! wfd succeeds (F-01-R2)"
                             0 (gm-fd-set-nonblock! wfd))
                 (test-equal "gm-pty-read! on empty O_NONBLOCK fd returns #f (EAGAIN) (F-01-R2)"
                             #f (gm-pty-read! rfd bv 0 4))
                 (test-equal "gm-pty-write! on O_NONBLOCK fd writes 4 bytes (F-01-R2)"
                             4 (gm-pty-write! wfd (string->utf8 "PING") 0 4))
                 (let ((rbv (make-bytevector 4 0)))
                   (test-equal "gm-pty-read! on O_NONBLOCK fd reads 4 bytes (F-01-R2)"
                               4 (gm-pty-read! rfd rbv 0 4))
                   (test-equal "gm-pty-read! O_NONBLOCK payload matches (F-01-R2)"
                               (string->utf8 "PING") rbv))
                 (close-port rport)
                 (close-port wport))
               #:unwind? #t))

           ;; F-01-R3: 3-state lock-free pump-managed-fd-guardian! ('idle / 'pumping / 'again)
           (let ((pump-guardian! (@@ (guixmacs kernel reactor) pump-managed-fd-guardian!))
                 (pump-state-box (@@ (guixmacs kernel reactor) %managed-fd-pump-state)))
             (pump-guardian!)
             (test-equal "pump-managed-fd-guardian! rests in 'idle (F-01-R3)"
                         'idle (atomic-box-ref pump-state-box))
             ;; Simulate Thread A preempted right after draining guardian to #f
             ;; and right before CAS('pumping -> 'idle).
             (dynamic-wind
               (lambda () #f)
               (lambda ()
                 (test-equal "claim 'idle -> 'pumping succeeds (F-01-R3)"
                             'idle (atomic-box-compare-and-swap! pump-state-box 'idle 'pumping))
                 (pump-guardian!)
                 (test-equal "concurrent pump-managed-fd-guardian! upgrades 'pumping -> 'again (F-01-R3)"
                             'again (atomic-box-ref pump-state-box))
                 (pump-guardian!)
                 (test-equal "second concurrent arrival preserves 'again without blocking (F-01-R3)"
                             'again (atomic-box-ref pump-state-box)))
               (lambda ()
                 (atomic-box-set! pump-state-box 'idle)))
             (pump-guardian!)

             ;; Re-entrant / nested pump-managed-fd-guardian! inside #:before-close hook
             (let ((saw-before-box (make-atomic-box #f))
                   (saw-after-box (make-atomic-box #f))
                   (hook-fin-box (make-atomic-box #f)))
               (define (alloc-hooked-mfd!)
                 (let ((evfd (gm-eventfd-create 0)))
                   (add-fdes-finalizer!
                    evfd
                    (lambda (_fd) (atomic-box-set! hook-fin-box #t)))
                   (adopt-managed-fd!
                    (lambda () evfd)
                    #:before-close
                    (lambda (fd)
                      (atomic-box-set! saw-before-box (atomic-box-ref pump-state-box))
                      (pump-guardian!)
                      (atomic-box-set! saw-after-box (atomic-box-ref pump-state-box))
                      fd))
                   #f))
               (alloc-hooked-mfd!)
               (scrub-vm-stack 256)
               (let wait-hook-gc ((k 0))
                 (when (and (< k 50) (not (atomic-box-ref hook-fin-box)))
                   (make-bytevector 1024 0)
                   (gc)
                   (perform-operation (sleep-operation 0.005))
                   (wait-hook-gc (+ k 1))))
               (test-assert "re-entrant #:before-close mfd ran fdes-finalizer (F-01-R3)"
                 (eq? (atomic-box-ref hook-fin-box) #t))
               (test-assert "re-entrant #:before-close observed active pump state (F-01-R3)"
                 (and (memq (atomic-box-ref saw-before-box) '(pumping again)) #t))
               (test-equal "re-entrant pump-managed-fd-guardian! transitioned to 'again (F-01-R3)"
                           'again (atomic-box-ref saw-after-box))
               (test-equal "outer pump loop re-drained and settled back to 'idle (F-01-R3)"
                           'idle (atomic-box-ref pump-state-box)))

             ;; Parallel multi-fiber GC + pump-managed-fd-guardian! wave stress
             (let ((closed-count-box (make-atomic-box 0))
                   (w1 (make-channel))
                   (w2 (make-channel)))
               (define (atomic-inc-closed!)
                 (let lp ()
                   (let ((old (atomic-box-ref closed-count-box)))
                     (unless (eqv? (atomic-box-compare-and-swap!
                                    closed-count-box old (+ old 1))
                                   old)
                       (lp)))))
               (define (alloc-unclosed-wave! n)
                 (let lp ((i 0))
                   (when (< i n)
                     (let ((evfd (gm-eventfd-create 0)))
                       (add-fdes-finalizer!
                        evfd
                        (lambda (_fd) (atomic-inc-closed!)))
                       (adopt-managed-fd! (lambda () evfd)))
                     (lp (+ i 1))))
                 #f)
               (spawn-fiber
                (lambda ()
                  (let lp ((w 0))
                    (when (< w 8)
                      (alloc-unclosed-wave! 2)
                      (scrub-vm-stack 64)
                      (gc)
                      (pump-guardian!)
                      (perform-operation (sleep-operation 0.002))
                      (lp (+ w 1))))
                  (put-message w1 'done)))
               (spawn-fiber
                (lambda ()
                  (let lp ((w 0))
                    (when (< w 8)
                      (alloc-unclosed-wave! 2)
                      (scrub-vm-stack 64)
                      (pump-guardian!)
                      (gc)
                      (pump-guardian!)
                      (perform-operation (sleep-operation 0.002))
                      (lp (+ w 1))))
                  (put-message w2 'done)))
               (get-message w1)
               (get-message w2)
               (scrub-vm-stack 256)
               (let drain-waves ((k 0))
                 (when (and (< k 50) (< (atomic-box-ref closed-count-box) 32))
                   (make-bytevector 1024 0)
                   (gc)
                   (pump-guardian!)
                   (perform-operation (sleep-operation 0.005))
                   (drain-waves (+ k 1))))
               (test-equal "parallel multi-fiber guardian pump closed all 32 adopted eventfds (F-01-R3)"
                           32 (atomic-box-ref closed-count-box))
               (test-equal "pump-managed-fd-guardian! settled at 'idle after parallel waves (F-01-R3)"
                           'idle (atomic-box-ref pump-state-box))))

           ;; F-01-R5: Raw gm-pty-close! detaches and closes pidfd immediately (before GC)
           ;; while preserving post-close gm-pty-waitpid reaping
           (let ((before-pfds (open-pidfds)))
             (call-with-values
                 (lambda ()
                   (gm-pty-spawn '("sh" "-c" "trap '' HUP; printf R; IFS= read -r _x || true; exit 19")
                                 #f #f 24 80))
               (lambda (raw _err)
                 ;; Wait for 1-byte readiness signal so `trap '' HUP` is installed
                 ;; and child is guaranteed live in `read` when gm-pty-close! runs.
                 (let ((rbv (make-bytevector 8 0)))
                   (let wait-ready ((k 0))
                     (let ((n (gm-pty-read! raw rbv 0 8)))
                       (when (and (not n) (< k 60))
                         (await-fd-readable (gm-pty-fd raw))
                         (wait-ready (+ k 1))))))
                 (let ((spawn-pfd (gm-pty-pidfd raw)))
                   (when (>= spawn-pfd 0)
                     (test-assert "gm-pty-spawn opened tracked pidfd (F-01-R5)"
                       (pair? (lset-difference = (open-pidfds) before-pfds))))
                   (test-equal "gm-pty-close! returns 0 (F-01-R5)"
                               0 (gm-pty-close! raw))
                   (test-equal "gm-pty-close! immediately detaches master_fd to -1 (F-01-R5)"
                               -1 (gm-pty-fd raw))
                   (test-equal "gm-pty-close! immediately detaches pidfd to -1 (F-01-R5)"
                               -1 (gm-pty-pidfd raw))
                   (test-equal "gm-pty-close! closes pidfd immediately before GC (F-01-R5)"
                               '() (lset-difference = (open-pidfds) before-pfds))
                   (let wait-sh ((k 0))
                     (call-with-values (lambda () (gm-pty-waitpid raw))
                       (lambda (st code)
                         (if (and (eq? st 'running) (< k 60))
                             (begin
                               (perform-operation (sleep-operation 0.005))
                               (wait-sh (+ k 1)))
                             (begin
                               (test-equal "post-close gm-pty-waitpid reaps exited state (F-01-R5)"
                                           'exited st)
                               (test-equal "post-close gm-pty-waitpid preserves exit code 19 (F-01-R5)"
                                           19 code))))))))))

           ;; F-01: Guardian resurrection vs concurrent async pty_finalizer race
           (let ((g (make-guardian))
                 (seen-raw-box (make-atomic-box 0))
                 (seen-pty-box (make-atomic-box 0))
                 (race-err-box (make-atomic-box #f)))
             (define (atomic-inc! box)
               (let lp ()
                 (let ((old (atomic-box-ref box)))
                   (unless (eqv? (atomic-box-compare-and-swap! box old (+ old 1)) old)
                     (lp)))))
             (define (alloc-guarded-ptys! count)
               (let lp ((i 0))
                 (when (< i count)
                   (call-with-values
                       (lambda () (gm-pty-spawn '("sh" "-c" "true") #f #f 24 80))
                     (lambda (raw _err)
                       (when raw (g (cons 'raw raw)))))
                   (let ((p (ok-value (pty-spawn '("sh" "-c" "true")))))
                     (g (cons 'pty p)))
                   (lp (+ i 1))))
               #f)
             (define (drain-pty-guardian!)
               (let lp ()
                 (let ((item (g)))
                   (when item
                     (with-exception-handler
                       (lambda (ex) (atomic-box-set! race-err-box ex))
                       (lambda ()
                         (if (eq? (car item) 'raw)
                             (let ((raw (cdr item)))
                               (gm-pty-fd raw)
                               (gm-pty-pid raw)
                               (let ((fd (gm-pty-detach-fd! raw))
                                     (pfd (gm-pty-detach-pidfd! raw)))
                                 (when (>= fd 0) (close-fd! fd))
                                 (when (>= pfd 0) (close-fd! pfd))
                                 (gm-pty-waitpid raw)
                                 (gm-pty-close! raw)
                                 (atomic-inc! seen-raw-box)))
                             (let ((p (cdr item)))
                               (pty-fd p)
                               (pty-pid p)
                               (pty-waitpid-now p)
                               (pty-close! p)
                               (atomic-inc! seen-pty-box))))
                       #:unwind? #t)
                     (lp)))))
             (alloc-guarded-ptys! 8)
             (scrub-vm-stack 256)
             (let ((w1 (make-channel))
                   (w2 (make-channel)))
               (spawn-fiber
                (lambda ()
                  (let lp ((k 0))
                    (when (and (< k 50)
                               (< (+ (atomic-box-ref seen-raw-box)
                                     (atomic-box-ref seen-pty-box))
                                  16))
                      (make-bytevector 1024 0)
                      (gc)
                      (drain-pty-guardian!)
                      (perform-operation (sleep-operation 0.005))
                      (lp (+ k 1))))
                  (put-message w1 'done)))
               (spawn-fiber
                (lambda ()
                  (let lp ((k 0))
                    (when (and (< k 50)
                               (< (+ (atomic-box-ref seen-raw-box)
                                     (atomic-box-ref seen-pty-box))
                                  16))
                      (drain-pty-guardian!)
                      (perform-operation (sleep-operation 0.003))
                      (lp (+ k 1))))
                  (put-message w2 'done)))
               (get-message w1)
               (get-message w2))
             (scrub-vm-stack 256)
             (gc)
             (perform-operation (sleep-operation 0.010))
             (test-equal "guardian vs pty_finalizer concurrency zero errors (F-01)"
                         #f (atomic-box-ref race-err-box))
             (test-equal "guardian resurrected all raw <gm-pty> instances (F-01)"
                         8 (atomic-box-ref seen-raw-box))
             (test-equal "guardian resurrected all <pty> instances (F-01)"
                         8 (atomic-box-ref seen-pty-box)))

           ;; F-03: Vtable encapsulation & opaque handle table forgery / tampering defense
           (let ((raw-pub (resolve-interface '(guixmacs kernel raw)))
                 (pty-pub (resolve-interface '(guixmacs kernel pty))))
             (test-assert "<gm-pty> is not exported by (guixmacs kernel raw) (F-03)"
               (not (module-bound? raw-pub '<gm-pty>)))
             (test-assert "<gm-pool> is not exported by (guixmacs kernel raw) (F-03)"
               (not (module-bound? raw-pub '<gm-pool>)))
             (test-assert "pty-raw is not exported by (guixmacs kernel pty) (F-03)"
               (not (module-bound? pty-pub 'pty-raw))))

           (call-with-values
               (lambda () (gm-pty-spawn '("sh" "-c" "true") #f #f 24 80))
             (lambda (raw _err)
               (let* ((vt (struct-vtable raw))
                      (real-tok (struct-ref/unboxed raw 0))
                      (forged-dead (make-struct/no-tail vt #xdeadbeef))
                      (forged-zero (make-struct/no-tail vt 0)))
                 (test-assert "live <gm-pty> slot 0 holds non-zero opaque handle (F-03)"
                   (> real-tok 0))
                 (test-assert "gm-pty-fd rejects forged #xdeadbeef handle (F-03)"
                   (raises-wrong-type-arg? (lambda () (gm-pty-fd forged-dead))))
                 (test-assert "gm-pty-pid rejects forged #xdeadbeef handle (F-03)"
                   (raises-wrong-type-arg? (lambda () (gm-pty-pid forged-dead))))
                 (test-assert "gm-pty-read! rejects forged #xdeadbeef handle (F-03)"
                   (raises-wrong-type-arg?
                    (lambda () (gm-pty-read! forged-dead (make-bytevector 8 0) 0 8))))
                 (test-assert "gm-pty-write! rejects forged #xdeadbeef handle (F-03)"
                   (raises-wrong-type-arg?
                    (lambda () (gm-pty-write! forged-dead (make-bytevector 8 0) 0 8))))
                 (test-assert "gm-pty-close! rejects forged #xdeadbeef handle (F-03)"
                   (raises-wrong-type-arg? (lambda () (gm-pty-close! forged-dead))))
                 (test-equal "gm-pty-fd treats zeroed handle as finalized -1 (F-03)"
                             -1 (gm-pty-fd forged-zero))
                 (struct-set!/unboxed raw 0 #x12345678)
                 (test-assert "gm-pty-fd rejects in-place tampered slot 0 (F-03)"
                   (raises-wrong-type-arg? (lambda () (gm-pty-fd raw))))
                 (struct-set!/unboxed raw 0 real-tok)
                 (let ((fd (gm-pty-detach-fd! raw))
                       (pfd (gm-pty-detach-pidfd! raw)))
                   (test-assert "restored <gm-pty> handle operates normally (F-03)"
                     (>= fd 0))
                   (when (>= fd 0) (close-fd! fd))
                   (when (>= pfd 0) (close-fd! pfd))
                   (gm-pty-waitpid raw)
                   (gm-pty-close! raw)))))

           (let ((orig-holder (make-vector 1 #f)))
             (define (spawn-and-clone-pty!)
               (call-with-values
                   (lambda () (gm-pty-spawn '("sh" "-c" "true") #f #f 24 80))
                 (lambda (r2 _e2)
                   (let ((fd (gm-pty-detach-fd! r2))
                         (pfd (gm-pty-detach-pidfd! r2)))
                     (when (>= fd 0) (close-fd! fd))
                     (when (>= pfd 0) (close-fd! pfd)))
                   (gm-pty-waitpid r2)
                   (vector-set! orig-holder 0 r2)
                   (make-struct/no-tail (struct-vtable r2)
                                        (struct-ref/unboxed r2 0))
                   #f)))
             (spawn-and-clone-pty!)
             (scrub-vm-stack 256)
             (let wait-clone-gc ((k 0))
               (when (and (< k 40)
                          (not (raises-wrong-type-arg?
                                (lambda () (gm-pty-fd (vector-ref orig-holder 0))))))
                 (make-bytevector 1024 0)
                 (gc)
                 (perform-operation (sleep-operation 0.005))
                 (wait-clone-gc (+ k 1))))
             (test-assert "cloned <gm-pty> token invalidated without UAF after clone GC (F-03)"
               (raises-wrong-type-arg?
                (lambda () (gm-pty-fd (vector-ref orig-holder 0)))))
             (vector-set! orig-holder 0 #f)
             (scrub-vm-stack 256)
             (gc)
             (perform-operation (sleep-operation 0.010))
             (test-assert "forged and cloned <gm-pty> handles finalized without crash (F-03)"
               #t))

           ;; F-06: Multi-thread bytevector NUL TOCTOU & lossless environ snapshot
           (let ((shared-bv (bytevector-copy (string->utf8 "GMF06_VAL_ABCDEF")))
                 (stop-mut-box (make-atomic-box #f))
                 (mut-done (make-channel))
                 (bad-ospath-box (make-atomic-box #f))
                 (bad-getenv-box (make-atomic-box #f))
                 (bad-pty-box (make-atomic-box #f)))
             (define (bv-has-zero? bv)
               (let ((n (bytevector-length bv)))
                 (let lp ((i 0))
                   (cond
                    ((>= i n) #f)
                    ((= (bytevector-u8-ref bv i) 0) #t)
                    (else (lp (+ i 1)))))))
             (define (cleanup-f06!)
               (atomic-box-set! stop-mut-box #t))
             (with-exception-handler
               (lambda (ex)
                 (cleanup-f06!)
                 (raise-exception ex))
               (lambda ()
                 (spawn-fiber
                  (lambda ()
                    (let lp ((k 0))
                      (unless (atomic-box-ref stop-mut-box)
                        (bytevector-u8-set! shared-bv 5 (if (even? k) 0 95))
                        (when (= (modulo k 256) 0)
                          (perform-operation (sleep-operation 0.0002)))
                        (lp (+ k 1))))
                    (put-message mut-done 'done)))
                 ;; 1. bytevector->os-path TOCTOU stress
                 (let lp ((i 0))
                   (when (< i 400)
                     (with-exception-handler
                       (lambda (ex)
                         (unless (and (error? ex) (assertion-failure? ex))
                           (atomic-box-set! bad-ospath-box (list 'unexpected-ex ex))))
                       (lambda ()
                         (let* ((p (bytevector->os-path shared-bv))
                                (bs (os-path-bytes p)))
                           (when (or (not (= (bytevector-length bs) 16))
                                     (bv-has-zero? bs))
                             (atomic-box-set! bad-ospath-box (list 'smuggled-nul bs)))))
                       #:unwind? #t)
                     (lp (+ i 1))))
                 ;; 2. gm-getenv-bytes (gm_scm_to_c_bytes) TOCTOU stress against GMF06 poison canary
                 (let lp ((i 0))
                   (when (< i 400)
                     (with-exception-handler
                       (lambda (_ex) #f)
                       (lambda ()
                         (let ((v (gm-getenv-bytes shared-bv)))
                           (when v
                             (atomic-box-set! bad-getenv-box (list 'truncated-lookup v)))))
                       #:unwind? #t)
                     (lp (+ i 1))))
                 ;; 3. pty-spawn coerce-pty-c-arg + gm_scm_to_c_bytes TOCTOU stress
                 (let lp ((i 0))
                   (when (< i 12)
                     (with-exception-handler
                       (lambda (ex)
                         (unless (and (error? ex) (assertion-failure? ex))
                           (atomic-box-set! bad-pty-box (list 'unexpected-ex ex))))
                       (lambda ()
                         (call-with-pty
                          (list "sh" "-c" "printf '%s' \"$1\"" "sh" shared-bv)
                          (lambda (p)
                            (let* ((out (pty-read-all p))
                                   (txt (and (ok? out) (trim-crlf (utf8->string-lossy (ok-value out))))))
                              (pty-wait p)
                              (unless (equal? txt "GMF06_VAL_ABCDEF")
                                (atomic-box-set! bad-pty-box (list 'corrupt-arg txt)))))))
                       #:unwind? #t)
                     (lp (+ i 1))))
                 (atomic-box-set! stop-mut-box #t)
                 (get-message mut-done)
                 (test-equal "bytevector->os-path zero NUL smuggling under concurrent mutation (F-06)"
                             #f (atomic-box-ref bad-ospath-box))
                 (test-equal "gm-getenv-bytes zero NUL truncation under concurrent mutation (F-06)"
                             #f (atomic-box-ref bad-getenv-box))
                 (test-equal "pty-spawn zero NUL truncation or unexpected error under mutation (F-06)"
                             #f (atomic-box-ref bad-pty-box))

                 ;; 4. pty-spawn #:env #f inherits via C environ snapshot; #:env '() clears env
                 (call-with-pty
                  '("sh" "-c" "printf '%s' \"$GM_F06_INHERIT\"")
                  (lambda (p)
                    (let* ((out (pty-read-all p))
                           (txt (and (ok? out) (trim-crlf (utf8->string-lossy (ok-value out))))))
                      (pty-wait p)
                      (test-equal "pty-spawn #:env #f inherits env via C snapshot (F-06)"
                                  "f06-ok-value" txt))))
                 (call-with-pty
                  '("sh" "-c" "printf '[%s]' \"$GM_F06_INHERIT\"")
                  (lambda (p)
                    (let* ((out (pty-read-all p))
                           (txt (and (ok? out) (trim-crlf (utf8->string-lossy (ok-value out))))))
                      (pty-wait p)
                      (test-equal "pty-spawn #:env '() clears inherited env (F-06)"
                                  "[]" txt)))
                  #:env '())

                 ;; 5. Concurrent pty-spawn #:env #f alongside gm-getenv-bytes + GC pressure
                 (let ((env-err-box (make-atomic-box #f))
                       (c1 (make-channel))
                       (c2 (make-channel)))
                   (spawn-fiber
                    (lambda ()
                      (let lp ((i 0))
                        (when (< i 6)
                          (call-with-pty
                           '("sh" "-c" "printf '%s' \"$GM_F06_INHERIT\"")
                           (lambda (p)
                             (let* ((out (pty-read-all p))
                                    (txt (and (ok? out) (trim-crlf (utf8->string-lossy (ok-value out))))))
                               (pty-wait p)
                               (unless (equal? txt "f06-ok-value")
                                 (atomic-box-set! env-err-box (list 'pty-mismatch i txt))))))
                          (lp (+ i 1))))
                      (put-message c1 'done)))
                   (spawn-fiber
                    (lambda ()
                      (let lp ((i 0))
                        (when (< i 40)
                          (let ((v (gm-getenv-bytes "GM_F06_INHERIT")))
                            (unless (equal? v (string->utf8 "f06-ok-value"))
                              (atomic-box-set! env-err-box (list 'getenv-mismatch i v))))
                          (when (= (modulo i 10) 0)
                            (make-bytevector 1024 0)
                            (gc))
                          (perform-operation (sleep-operation 0.001))
                          (lp (+ i 1))))
                      (put-message c2 'done)))
                   (get-message c1)
                   (get-message c2)
                   (test-equal "concurrent pty-spawn #:env #f + gm-getenv-bytes + GC zero errors (F-06)"
                               #f (atomic-box-ref env-err-box)))
                 (cleanup-f06!))
               #:unwind? #t))))

         ;;; --- Group 10: pool (all 6 core ops + io-sleep-us + lifecycle) ---
         (fibers-test-group "pool"
          (lambda ()
           (with-io-pool
            (lambda (pool)
              (let ((f-basic (string-append tmp-dir "/basic.txt"))
                    (f-slice (string-append tmp-dir "/slice.txt"))
                    (f-exec  (string-append tmp-dir "/exec.sh"))
                    (f-priv  (string-append tmp-dir "/secret.key"))
                    (f-empty (string-append tmp-dir "/empty.txt"))
                    (f-long  (string-append tmp-dir "/" (make-string 240 #\a)))
                    (f-link  (string-append tmp-dir "/link-to-basic"))
                    (raw-name (bytevector->os-path #vu8(114 97 119 45 255 128))))

                ;; 1. io-write-file + 2. io-read-file
                (test-assert "io-write-file basic" (ok? (io-write-file pool f-basic "hello-pool")))
                (test-equal "io-read-file full"
                            (string->utf8 "hello-pool")
                            (ok-value (io-read-file pool f-basic)))
                (test-equal "io-read-file exact max-bytes"
                            (string->utf8 "hello-pool")
                            (ok-value (io-read-file pool f-basic #:max-bytes 10)))
                (test-equal "io-read-file overflow -> GM_EFBIG"
                            GM_EFBIG (err-errno (io-read-file pool f-basic #:max-bytes 9)))
                (test-equal "io-read-file missing -> GM_ENOENT"
                            GM_ENOENT (err-errno (io-read-file pool (string-append tmp-dir "/nope"))))

                (io-write-file pool f-empty "")
                (test-equal "io-read-file max-bytes=0 on empty file -> #vu8()"
                            0 (bytevector-length (ok-value (io-read-file pool f-empty #:max-bytes 0))))
                (test-equal "io-read-file max-bytes=0 on non-empty file -> GM_EFBIG"
                            GM_EFBIG (err-errno (io-read-file pool f-basic #:max-bytes 0)))

                (test-assert "io-write-file slice #:start 2 #:count 4"
                  (ok? (io-write-file pool f-slice "0123456789" #:start 2 #:count 4)))
                (test-equal "io-read-file slice contents"
                            (string->utf8 "2345") (ok-value (io-read-file pool f-slice)))

                (let ((f-imm (string-append tmp-dir "/f02-imm-out.txt")))
                  (test-assert "io-write-file accepts .go immutable bytevector (F-02)"
                    (ok? (io-write-file pool f-imm f02-go-ascii)))
                  (test-equal "io-read-file matches .go immutable bytevector (F-02)"
                              f02-go-ascii (ok-value (io-read-file pool f-imm))))

                ;; Atomic write mode preservation (0755 and 0600) + 240-byte long basename
                (io-write-file pool f-exec "v1")
                (chmod f-exec #o755)
                (test-assert "io-write-file #:atomic? #t preserves 0755"
                  (and (ok? (io-write-file pool f-exec "v2" #:atomic? #t))
                       (= (logand (io-stat-mode (ok-value (io-stat pool f-exec))) #o777) #o755)))

                (io-write-file pool f-priv "secret1")
                (chmod f-priv #o600)
                (test-assert "io-write-file #:atomic? #t preserves 0600"
                  (and (ok? (io-write-file pool f-priv "secret2" #:atomic? #t))
                       (= (logand (io-stat-mode (ok-value (io-stat pool f-priv))) #o777) #o600)))

                (test-assert "io-write-file #:atomic? #t 240-byte basename"
                  (and (ok? (io-write-file pool f-long "long-ok" #:atomic? #t))
                       (equal? (ok-value (io-read-file pool f-long)) (string->utf8 "long-ok"))))

                ;; 3. io-stat (regular, directory, symlink follow/nofollow)
                (symlink f-basic f-link)
                (let ((st-reg (ok-value (io-stat pool f-basic)))
                      (st-dir (ok-value (io-stat pool tmp-dir)))
                      (st-lno (ok-value (io-stat pool f-link #:follow-links? #f)))
                      (st-lyes (ok-value (io-stat pool f-link #:follow-links? #t))))
                  (test-equal "io-stat regular size" 10 (io-stat-size st-reg))
                  (test-equal "io-stat regular type" 'regular (io-stat-type st-reg))
                  (test-equal "io-stat dir type" 'directory (io-stat-type st-dir))
                  (test-equal "io-stat symlink nofollow" 'symlink (io-stat-type st-lno))
                  (test-equal "io-stat symlink follow" 'regular (io-stat-type st-lyes)))

                ;; 4. io-readdir (including lossless non-UTF-8 raw-byte <os-path>)
                (let ((raw-full (os-path-join tmp-dir raw-name)))
                  (test-assert "io-write-file non-UTF-8 <os-path>"
                    (ok? (io-write-file pool raw-full "raw-ok")))
                  (let* ((entries (ok-value (io-readdir pool tmp-dir)))
                         (found (find (lambda (p) (os-path=? p raw-name)) entries)))
                    (test-assert "io-readdir returns <os-path> list with lossless raw entry"
                      (and (every os-path? entries)
                           found
                           (not (os-path-utf8? found))))))

                ;; F-04: io-readdir #:max-bytes bounds & append_nul_entry GM_EFBIG clamping
                (let ((rdir (string-append tmp-dir "/f04-rdir")))
                  (mkdir rdir)
                  (test-assert "io-readdir rejects negative #:max-bytes (F-04)"
                    (raises-assertion? (lambda () (io-readdir pool rdir #:max-bytes -1))))
                  (test-equal "io-readdir #:max-bytes 0 on empty dir -> () (F-04)"
                              '() (ok-value (io-readdir pool rdir #:max-bytes 0)))
                  (io-write-file pool (string-append rdir "/alpha") "1")
                  (io-write-file pool (string-append rdir "/beta") "2")
                  (test-equal "io-readdir #:max-bytes 0 on non-empty dir -> GM_EFBIG (F-04)"
                              GM_EFBIG (err-errno (io-readdir pool rdir #:max-bytes 0)))
                  (test-equal "io-readdir exact #:max-bytes 11 succeeds (F-04)"
                              2 (length (ok-value (io-readdir pool rdir #:max-bytes 11))))
                  (test-equal "io-readdir #:max-bytes 10 -> GM_EFBIG (F-04)"
                              GM_EFBIG (err-errno (io-readdir pool rdir #:max-bytes 10))))

                ;; 5. io-fsync (path, open integer FD, bad FD -> GM_EBADF)
                (test-assert "io-fsync path target" (ok? (io-fsync pool f-basic)))
                (let ((fd (open-fdes f-basic O_RDONLY)))
                  (with-exception-handler
                    (lambda (ex)
                      (false-if-exception (close-fdes fd))
                      (raise-exception ex))
                    (lambda ()
                      (let ((r (io-fsync pool fd)))
                        (close-fdes fd)
                        (test-assert "io-fsync open integer fd" (ok? r))))
                    #:unwind? #t))
                (test-equal "io-fsync bad fd -> GM_EBADF"
                            GM_EBADF (err-errno (io-fsync pool 999999)))

                ;; 6. io-getaddrinfo (offline numeric + invalid service error)
                (let ((gai-ok (io-getaddrinfo pool "127.0.0.1" #:service "80"))
                      (gai-err (io-getaddrinfo pool "127.0.0.1"
                                               #:service "guixmacs-nonexistent-svc-99999")))
                  (test-assert "io-getaddrinfo 127.0.0.1:80 resolves offline"
                    (and (ok? gai-ok) (member "127.0.0.1" (ok-value gai-ok)) #t))
                  (test-assert "io-getaddrinfo invalid service returns kernel-error with message"
                    (and (err? gai-err)
                         (kernel-error? (err-error gai-err))
                         (> (string-length (kernel-error-message (err-error gai-err))) 0))))

                ;; 7. io-sleep-us
                (test-assert "io-sleep-us 1000us" (ok? (io-sleep-us pool 1000)))

                ;; 8. F-10: Non-blocking FIFO refusal & fast pool teardown
                (let ((fifo-path (string-append tmp-dir "/f10.fifo")))
                  (mknod fifo-path 'fifo #o600 0)
                  (test-equal "io-read-file on FIFO returns GM_EINVAL without blocking (F-10)"
                              GM_EINVAL (err-errno (io-read-file pool fifo-path)))
                  (test-equal "io-write-file on unread FIFO returns GM_EINVAL without blocking (F-10)"
                              GM_EINVAL (err-errno (io-write-file pool fifo-path "x")))
                  (let ((rfd (open-fdes fifo-path (logior O_RDONLY O_NONBLOCK))))
                    (with-exception-handler
                      (lambda (ex)
                        (false-if-exception (close-fdes rfd))
                        (raise-exception ex))
                      (lambda ()
                        (let ((r (io-write-file pool fifo-path "x")))
                          (close-fdes rfd)
                          (test-equal "io-write-file on reader-attached FIFO returns GM_EINVAL (F-10)"
                                      GM_EINVAL (err-errno r))))
                      #:unwind? #t))
                  (test-equal "io-fsync on FIFO returns GM_EINVAL without blocking (F-10)"
                              GM_EINVAL (err-errno (io-fsync pool fifo-path)))
                  (test-equal "io-read-file on directory returns EISDIR (F-10)"
                              EISDIR (err-errno (io-read-file pool tmp-dir)))
                  (test-equal "io-read-file on /dev/null returns #vu8() (F-10)"
                              #vu8() (ok-value (io-read-file pool "/dev/null"))))))
            #:threads 4)

           ;; F-10: Dedicated FIFO pool stops promptly without pthread_join hang
           (let* ((fifo-path2 (string-append tmp-dir "/f10-stop.fifo"))
                  (fpool (ok-value (start-io-pool #:threads 2))))
             (mknod fifo-path2 'fifo #o600 0)
             (test-equal "dedicated pool io-read-file FIFO -> GM_EINVAL (F-10)"
                         GM_EINVAL (err-errno (io-read-file fpool fifo-path2)))
             (let* ((t0 (monotonic-ns))
                    (sr (stop-io-pool! fpool #:drain? #t))
                    (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
               (test-assert "stop-io-pool! after FIFO op succeeds promptly (F-10)"
                 (and (ok? sr) (< dt-ms 250.0)))))

           ;; F-11 / F-12 / F-13: Empty bv write, portable strerror_r, randomized atomic tempfiles, & closed stdio
           (test-assert "gm-errno->string positive EINVAL non-empty (F-12)"
             (> (string-length (gm-errno->string GM_EINVAL)) 0))
           (test-assert "gm-errno->string negative -EINVAL non-empty (F-12)"
             (> (string-length (gm-errno->string (- GM_EINVAL))) 0))
           (test-assert "gm-errno->string 0 non-empty (F-12)"
             (> (string-length (gm-errno->string 0)) 0))
           (test-assert "gm-errno->string INT_MIN non-empty without UB (F-12)"
             (> (string-length (gm-errno->string (- (expt 2 31)))) 0))
           (with-io-pool
            (lambda (apool)
              (let ((adir (string-append tmp-dir "/f12-atomic"))
                    (af (string-append tmp-dir "/f12-atomic/target.txt"))
                    (empty-f (string-append tmp-dir "/f12-atomic/empty.txt")))
                (mkdir adir)
                ;; Plant legacy predictable tempfiles to verify randomized naming avoids collision
                (call-with-output-file
                    (format #f "~a/.gm.tmp.~a.1" adir (getpid))
                  (lambda (p) (display "stale" p)))
                (call-with-output-file
                    (format #f "~a/.gm.tmp.~a.2" adir (getpid))
                  (lambda (p) (display "stale" p)))
                (test-assert "io-write-file empty bv slice succeeds under UBSan (F-11)"
                  (ok? (io-write-file apool empty-f (make-bytevector 0) #:start 0 #:count 0)))
                (test-assert "io-write-file #:atomic? #t succeeds alongside stale predictable tempfiles (F-12)"
                  (ok? (io-write-file apool af "atomic-f12-ok" #:atomic? #t)))
                (test-equal "io-read-file matches atomic write payload (F-12)"
                            (string->utf8 "atomic-f12-ok")
                            (ok-value (io-read-file apool af)))))
            #:threads 2)

           (let ((stdio-expr
                  "(begin
                     (use-modules (guixmacs kernel raw))
                     (let ((f0 (false-if-exception (fcntl 0 F_GETFD)))
                           (f1 (false-if-exception (fcntl 1 F_GETFD)))
                           (f2 (false-if-exception (fcntl 2 F_GETFD)))
                           (ev (gm-eventfd-create 0))
                           (tm (gm-timerfd-create)))
                       (let ((ok? (and f0 f1 f2 (>= ev 3) (>= tm 3))))
                         (when (>= ev 0) (gm-fd-close! ev))
                         (when (>= tm 0) (gm-fd-close! tm))
                         (exit (if ok? 0 42)))))"))
             (call-with-pty
              (list "sh" "-c"
                    "exec \"$1\" --eval \"$2\" 0<&- 1>&- 2>&-"
                    "sh" (readlink "/proc/self/exe") stdio-expr)
              (lambda (p)
                (let ((st (pty-wait p #:timeout-ms 5000)))
                  (test-assert "closed FDs 0..2 sanitized to /dev/null and kernel FDs >= 3 (F-13)"
                    (and (ok? st)
                         (eq? (pty-status-state (ok-value st)) 'exited)
                         (= (pty-status-code (ok-value st)) 0)))))))

           ;; Pool lifecycle: drain in-flight job, idempotent double-stop, post-stop GM_ECANCELED
           (let ((pool2 (ok-value (start-io-pool #:threads 2))))
             (io-sleep-us pool2 500) ; ensure actor is active
             (let ((res-ch (make-channel)))
               (spawn-fiber
                (lambda ()
                  (put-message res-ch (io-sleep-us pool2 20000))))
               (perform-operation (sleep-operation 0.005))
               (test-assert "stop-io-pool! #:drain? #t ok" (ok? (stop-io-pool! pool2 #:drain? #t)))
               (test-assert "in-flight job completed under #:drain? #t"
                 (ok? (get-message res-ch))))
             (test-assert "second stop-io-pool! idempotent ok" (ok? (stop-io-pool! pool2)))
             (test-equal "post-stop request returns GM_ECANCELED"
                         GM_ECANCELED (err-errno (io-stat pool2 tmp-dir))))

           ;; F-01: Guardian resurrection vs concurrent async pool_finalizer race
           (let ((g (make-guardian))
                 (seen-pools-box (make-atomic-box 0))
                 (pool-race-err-box (make-atomic-box #f)))
             (define (atomic-inc! box)
               (let lp ()
                 (let ((old (atomic-box-ref box)))
                   (unless (eqv? (atomic-box-compare-and-swap! box old (+ old 1)) old)
                     (lp)))))
             (define (alloc-guarded-pools! count)
               (let lp ((i 0))
                 (when (< i count)
                   (let ((raw (gm-pool-create 1)))
                     (when (gm-pool? raw)
                       (gm-pool-submit-sleep-us! raw 100)
                       (g (cons 'pool raw))))
                   (lp (+ i 1))))
               #f)
             (define (drain-pool-guardian!)
               (let lp ()
                 (let ((item (g)))
                   (when item
                     (with-exception-handler
                       (lambda (ex) (atomic-box-set! pool-race-err-box ex))
                       (lambda ()
                         (let ((raw (cdr item)))
                           (false-if-exception (gm-pool-poll! raw))
                           (gm-pool-begin-shutdown! raw #t)
                           (false-if-exception (gm-pool-submit-stat! raw tmp-dir #t))
                           (false-if-exception (gm-pool-submit-sleep-us! raw 10))
                           (gm-pool-destroy! raw)
                           (atomic-inc! seen-pools-box)))
                       #:unwind? #t)
                     (lp)))))
             (alloc-guarded-pools! 6)
             (scrub-vm-stack 256)
             (let ((w1 (make-channel))
                   (w2 (make-channel)))
               (spawn-fiber
                (lambda ()
                  (let lp ((k 0))
                    (when (and (< k 50) (< (atomic-box-ref seen-pools-box) 6))
                      (make-bytevector 1024 0)
                      (gc)
                      (drain-pool-guardian!)
                      (perform-operation (sleep-operation 0.005))
                      (lp (+ k 1))))
                  (put-message w1 'done)))
               (spawn-fiber
                (lambda ()
                  (let lp ((k 0))
                    (when (and (< k 50) (< (atomic-box-ref seen-pools-box) 6))
                      (drain-pool-guardian!)
                      (perform-operation (sleep-operation 0.003))
                      (lp (+ k 1))))
                  (put-message w2 'done)))
               (get-message w1)
               (get-message w2))
             (scrub-vm-stack 256)
             (gc)
             (perform-operation (sleep-operation 0.010))
             (test-equal "guardian vs pool_finalizer concurrency zero errors (F-01)"
                         #f (atomic-box-ref pool-race-err-box))
             (test-equal "guardian resurrected all raw <gm-pool> instances (F-01)"
                         6 (atomic-box-ref seen-pools-box)))

           ;; F-03: <gm-pool> opaque handle forgery, in-place tampering, & job-alloc unwind
           (let* ((raw (gm-pool-create 1))
                  (vt (struct-vtable raw))
                  (real-tok (struct-ref/unboxed raw 0))
                  (forged-dead (make-struct/no-tail vt #xdeadbeef))
                  (forged-zero (make-struct/no-tail vt 0)))
             (test-assert "gm-pool-notify-fd rejects forged #xdeadbeef handle (F-03)"
               (raises-wrong-type-arg? (lambda () (gm-pool-notify-fd forged-dead))))
             (test-assert "gm-pool-submit-stat! rejects forged #xdeadbeef handle (F-03)"
               (raises-wrong-type-arg?
                (lambda () (gm-pool-submit-stat! forged-dead tmp-dir #t))))
             (test-assert "gm-pool-poll! rejects forged #xdeadbeef handle (F-03)"
               (raises-wrong-type-arg? (lambda () (gm-pool-poll! forged-dead))))
             (test-assert "gm-pool-destroy! rejects forged #xdeadbeef handle (F-03)"
               (raises-wrong-type-arg? (lambda () (gm-pool-destroy! forged-dead))))
             (test-equal "gm-pool-begin-shutdown! treats zeroed handle as finalized #f (F-03)"
                         #f (gm-pool-begin-shutdown! forged-zero #t))
             (struct-set!/unboxed raw 0 #x87654321)
             (test-assert "gm-pool-submit-sleep-us! rejects in-place tampered slot 0 (F-03)"
               (raises-wrong-type-arg? (lambda () (gm-pool-submit-sleep-us! raw 10))))
             (struct-set!/unboxed raw 0 real-tok)
             (test-equal "restored <gm-pool> destroys cleanly (F-03)"
                         0 (gm-pool-destroy! raw))
             (scrub-vm-stack 256)
             (gc)
             (perform-operation (sleep-operation 0.010))
             (test-assert "forged <gm-pool> handles finalized without crash (F-03)"
               #t))

           ;; F-01-R4: gm-pool-dup-notify-fd validation, flags, and lifecycle isolation
           (let* ((raw (gm-pool-create 1))
                  (nfd (gm-pool-notify-fd raw))
                  (dfd (gm-pool-dup-notify-fd raw))
                  (vt (struct-vtable raw))
                  (forged (make-struct/no-tail vt #xdeadbeef)))
             (test-assert "gm-pool-dup-notify-fd returns valid distinct fd (F-01-R4)"
               (and (>= dfd 0) (not (= dfd nfd))))
             (test-assert "gm-pool-dup-notify-fd preserves O_NONBLOCK (F-01-R4)"
               (not (zero? (logand (fcntl dfd F_GETFL) O_NONBLOCK))))
             (test-assert "gm-pool-dup-notify-fd sets FD_CLOEXEC (F-01-R4)"
               (not (zero? (logand (fcntl dfd F_GETFD) FD_CLOEXEC))))
             (test-assert "gm-pool-dup-notify-fd rejects forged handle (F-01-R4)"
               (raises-wrong-type-arg? (lambda () (gm-pool-dup-notify-fd forged))))
             (test-assert "close-fd! on duplicated notify_fd succeeds while pool live (F-01-R4)"
               (ok? (close-fd! dfd)))
             (test-equal "gm-pool-destroy! after closing dup_fd succeeds (F-01-R4)"
                         0 (gm-pool-destroy! raw))
             (test-assert "gm-pool-dup-notify-fd throws after gm-pool-destroy! (F-01-R4)"
               (raises-any? (lambda () (gm-pool-dup-notify-fd raw))))
             (scrub-vm-stack 256)
             (gc)
             (perform-operation (sleep-operation 0.010))
             (test-assert "forged <gm-pool> handle in F-01-R4 finalized without crash"
               #t))

           ;; F-01-R4: Unstopped <io-pool> dropped inside an active run-fibers session
           ;; breaks Fibers fdes-finalizers root cycle, runs close-fdes (INV-F2), and closes both eventfds
           (let ((live-fin-box (make-atomic-box #f))
                 (live-c-nfd-box (make-atomic-box -1))
                 (live-s-nfd-box (make-atomic-box -1))
                 (pool-raw (@@ (guixmacs kernel pool) io-pool-raw))
                 (pool-notify-mfd (@@ (guixmacs kernel pool) io-pool-notify-mfd)))
             (define (alloc-unstopped-live-pool!)
               (let* ((p (ok-value (start-io-pool #:threads 1)))
                      (c-nfd (gm-pool-notify-fd (pool-raw p)))
                      (s-nfd (managed-fd-fd (pool-notify-mfd p))))
                 (atomic-box-set! live-c-nfd-box c-nfd)
                 (atomic-box-set! live-s-nfd-box s-nfd)
                 (add-fdes-finalizer!
                  s-nfd
                  (lambda (_fd) (atomic-box-set! live-fin-box #t)))
                 (io-sleep-us p 500)
                 #f))
             (alloc-unstopped-live-pool!)
             (scrub-vm-stack 256)
             (let ((c-nfd (atomic-box-ref live-c-nfd-box))
                   (s-nfd (atomic-box-ref live-s-nfd-box)))
               (let wait-live-gc ((k 0))
                 (let ((cur-evfds (open-eventfds)))
                   (when (and (< k 60)
                              (or (not (atomic-box-ref live-fin-box))
                                  (memv c-nfd cur-evfds)
                                  (memv s-nfd cur-evfds)))
                     (make-bytevector 1024 0)
                     (gc)
                     (perform-operation (sleep-operation 0.010))
                     (wait-live-gc (+ k 1)))))
               (test-assert "in-session unstopped <io-pool> GC runs fdes-finalizer (F-01-R4 / INV-F2)"
                 (eq? (atomic-box-ref live-fin-box) #t))
               (test-assert "in-session unstopped <io-pool> GC closes both C and Scheme eventfds (F-01-R4)"
                 (let ((cur-evfds (open-eventfds)))
                   (and (not (memv c-nfd cur-evfds))
                        (not (memv s-nfd cur-evfds)))))))))))
     #:hz 100 #:parallelism 2 #:drain? #t))
    (setenv "GMF06" #f)
    (setenv "GM_F06_INHERIT" #f)
    (system* "rm" "-rf" tmp-dir))
  #:unwind? #t)

;;; --- Group 11: unstopped <io-pool> GC INV-F2 parity & pthread reclamation (F-01-R4 / F-10) ---
(test-begin "pool-gc-inv-f2")
(let ((notify-fin-box (make-atomic-box #f))
      (c-nfd-box (make-atomic-box -1))
      (s-nfd-box (make-atomic-box -1))
      (peak-threads-box (make-atomic-box 0))
      (pool-raw (@@ (guixmacs kernel pool) io-pool-raw))
      (pool-notify-mfd (@@ (guixmacs kernel pool) io-pool-notify-mfd)))
  (define (count-process-threads)
    (let ((d (opendir "/proc/self/task"))
          (cnt 0))
      (let lp ()
        (let ((ent (readdir d)))
          (unless (eof-object? ent)
            (unless (or (string=? ent ".") (string=? ent ".."))
              (set! cnt (+ cnt 1)))
            (lp))))
      (closedir d)
      cnt))
  (let ((baseline-threads (count-process-threads)))
    (define (run-abandoned-io-pool!)
      (run-fibers
       (lambda ()
         (let* ((p (ok-value (start-io-pool #:threads 4)))
                (c-nfd (gm-pool-notify-fd (pool-raw p)))
                (s-nfd (managed-fd-fd (pool-notify-mfd p))))
           (atomic-box-set! c-nfd-box c-nfd)
           (atomic-box-set! s-nfd-box s-nfd)
           (add-fdes-finalizer!
            s-nfd
            (lambda (_fd) (atomic-box-set! notify-fin-box #t)))
           ;; Run one pool request so Fibers registers s-nfd in scheduler-fd-waiters,
           ;; then return from run-fibers (#:drain? #f) WITHOUT stop-io-pool!.
           (io-sleep-us p 1000)
           (atomic-box-set! peak-threads-box (count-process-threads))
           #f))
       #:hz 100 #:parallelism 1 #:drain? #f)
      #f)
    (run-abandoned-io-pool!)
    (scrub-vm-stack 256)
    (let ((c-nfd (atomic-box-ref c-nfd-box))
          (s-nfd (atomic-box-ref s-nfd-box)))
      (test-assert "abandoned <io-pool> allocated distinct C and Scheme eventfds (F-01-R4)"
        (and (>= c-nfd 0) (>= s-nfd 0) (not (= c-nfd s-nfd))))
      (test-assert "abandoned <io-pool> spawned 4 worker pthreads (F-10)"
        (>= (atomic-box-ref peak-threads-box) (+ baseline-threads 4)))
      (let wait-pool-gc ((k 0))
        (let ((cur-evfds (open-eventfds))
              (cur-threads (count-process-threads)))
          (when (and (< k 60)
                     (or (not (atomic-box-ref notify-fin-box))
                         (memv c-nfd cur-evfds)
                         (memv s-nfd cur-evfds)
                         (> cur-threads baseline-threads)))
            (make-bytevector 1024 0)
            (gc)
            (usleep 10000)
            (wait-pool-gc (+ k 1)))))
      (test-assert "GC of unstopped <io-pool> runs fdes-finalizer on notify-mfd (F-01-R4 / INV-F2)"
        (eq? (atomic-box-ref notify-fin-box) #t))
      (test-assert "GC of unstopped <io-pool> closed both Scheme and C eventfds (F-01-R4)"
        (let ((cur-evfds (open-eventfds)))
          (and (not (memv c-nfd cur-evfds))
               (not (memv s-nfd cur-evfds)))))
      (test-assert "GC of unstopped <io-pool> joined all 4 C worker pthreads (F-10)"
        (<= (count-process-threads) baseline-threads)))))
(test-end "pool-gc-inv-f2")

;;; ============================================================================
;;; Group: (guixmacs util) shared foundation helpers
;;; ============================================================================
(test-begin "util")

;; 1. Predicates, assertions & slice validation
(test-assert "exact-nonneg-int?"
  (and (exact-nonneg-int? 0) (exact-nonneg-int? 42)
       (not (exact-nonneg-int? -1)) (not (exact-nonneg-int? 1.0))
       (not (exact-nonneg-int? "0"))))
(test-assert "exact-pos-int?"
  (and (exact-pos-int? 1) (not (exact-pos-int? 0)) (not (exact-pos-int? -2))))
(test-assert "exact-int-in-range?"
  (and (exact-int-in-range? 5 1 10) (exact-int-in-range? 1 1 10)
       (exact-int-in-range? 10 1 10) (not (exact-int-in-range? 0 1 10))
       (not (exact-int-in-range? 11 1 10))))
(test-assert "assert-exact-int-range rejects out of range"
  (raises-assertion? (lambda () (assert-exact-int-range 't "n" 11 1 10))))
(test-assert "nul-free-string? rejects NUL and non-string"
  (and (nul-free-string? "ok")
       (not (nul-free-string? (string #\a #\nul #\b)))
       (not (nul-free-string? 'sym))))
(test-assert "assert-nul-free-string rejects NUL"
  (raises-assertion? (lambda () (assert-nul-free-string 't "s" (string #\a #\nul)))))
(test-assert "symbol-alist?"
  (and (symbol-alist? '()) (symbol-alist? '((a . 1) (b . 2)))
       (not (symbol-alist? '(("a" . 1))))
       (not (symbol-alist? '((a . 1) . tail)))))
(test-equal "validate-bv-slice re-exported from util"
  3 (validate-bv-slice 't #vu8(1 2 3 4 5) 2 #f))
(test-assert "validate-bv-slice rejects overflow"
  (raises-assertion? (lambda () (validate-bv-slice 't #vu8(1 2 3) 2 5))))

;; 2. Pure ASCII case-insensitive string ops & truncation
(test-equal "ascii-downcase" #\a (ascii-downcase #\A))
(test-equal "ascii-downcase leaves non-uppercase" #\z (ascii-downcase #\z))
(test-assert "ascii-contains-ci?"
  (and (ascii-contains-ci? "HelloWorld" "world")
       (ascii-contains-ci? "abc" "")
       (not (ascii-contains-ci? "ab" "abc"))))
(test-assert "ascii-prefix-ci?"
  (and (ascii-prefix-ci? "GUIX" "guixmacs")
       (not (ascii-prefix-ci? "guixmacs" "guix"))))
(test-assert "ascii-ci=?"
  (and (ascii-ci=? "FooBar" "foobar")
       (not (ascii-ci=? "foo" "foobar"))))
(test-equal "truncate-string short" "abc" (truncate-string "abc" 5))
(test-equal "truncate-string long" "abc..." (truncate-string "abcdef" 3))
(test-equal "truncate-string custom suffix" "ab!" (truncate-string "abcd" 2 "!"))

;; 3. Module-name validation, path mapping & locked user-module resolution
(test-assert "symbol-list-nonempty? allows traversal symbol for inspect error contract"
  (symbol-list-nonempty? '(.. escape)))
(test-assert "valid-module-name? rejects traversal, slash, empty, NUL"
  (and (valid-module-name? '(guixmacs util))
       (not (valid-module-name? '(.. escape)))
       (not (valid-module-name? (list (string->symbol ".") 'foo)))
       (not (valid-module-name? (list (string->symbol "a/b") 'c)))
       (not (valid-module-name? (list (string->symbol (string #\a #\nul)))))
       (not (valid-module-name? '()))))
(test-equal "module-name->rel-path valid"
  "guixmacs/util.scm" (module-name->rel-path '(guixmacs util)))
(test-equal "module-name->rel-path rejects traversal"
  #f (module-name->rel-path '(.. escape)))
(let ((m1 (resolve-user-module! '(gmtest-util-mod alpha)))
      (m2 (resolve-user-module! '(gmtest-util-mod alpha))))
  (test-assert "resolve-user-module! returns identical initialized module"
    (and (eq? m1 m2)
         (pair? (module-uses m1)))))

;; 4. Wire-escaped string byte bounding
(test-equal "char-wire-bytes control vs ascii vs utf8"
  '(2 2 6 1 2 3 4)
  (map char-wire-bytes
       (list #\" #\newline #\x01 #\a (integer->char #x00e9)
             (integer->char #x2603) (integer->char #x1f600))))
(call-with-values (lambda () (bound-wire-string/used "abcdef" 4))
  (lambda (s used)
    (test-equal "bound-wire-string/used default reserve-suffix?=#f" "abcd..." s)
    (test-equal "bound-wire-string/used counts quotes + suffix" 9 used)))
(call-with-values
  (lambda () (bound-wire-string/used "abcdef" 5 #:reserve-suffix? #t))
  (lambda (s used)
    (test-equal "bound-wire-string/used reserve-suffix?=#t" "ab..." s)
    (test-equal "bound-wire-string/used reserve-suffix?=#t used" 7 used)))
(test-equal "bound-wire-string non-string fallback #f"
  #f (bound-wire-string #f 10 #:non-string-fallback #f))
(test-equal "bound-wire-string non-string fallback default"
  "" (bound-wire-string #f 10))

;; 5. Bignum- & cycle-safe value representation
(test-assert "huge-number-repr detects >1024-bit integer"
  (string-prefix? "#<bignum " (huge-number-repr (ash 1 2000))))
(test-equal "huge-number-repr detects big rational"
  "#<big-rational>" (huge-number-repr (/ (ash 1 2000) 3)))
(test-equal "huge-number-repr returns #f for normal numbers"
  '(#f #f) (list (huge-number-repr 42) (huge-number-repr (make-rectangular 1 2))))
(test-assert "safe-value-repr default preserves bytevector syntax"
  (string-prefix? "#vu8(" (safe-value-repr (make-bytevector 40 7))))
(test-assert "safe-value-repr summarize-bytevectors? summarizes large bytevector"
  (string-contains (safe-value-repr (make-bytevector 40 7)
                                    #:summarize-bytevectors? #t)
                   "#vu8(40 bytes)"))
(test-assert "safe-value-repr truncates long strings when max-string-chars set"
  (string-contains (safe-value-repr (make-string 500 #\x)
                                    #:max-width 40
                                    #:max-string-chars 20
                                    #:truncate-output? #t)
                   "..."))

;; 6. Bounded bytevector concatenation & TOCTOU-hardened regular-file reader
(test-equal "concat-bytevectors joins forward list"
  #vu8(1 2 3 4 5) (concat-bytevectors (list #vu8(1 2) #vu8() #vu8(3 4 5))))
(test-equal "concat-bytevectors-rev joins reversed chunks"
  #vu8(1 2 3 4) (concat-bytevectors-rev (list #vu8(3 4) #vu8(1 2)) 4))
(let* ((tmp (format #f "/tmp/gm-util-test-~a-~a" (getpid) (monotonic-ns)))
       (f-ok (string-append tmp "/ok.txt"))
       (f-big (string-append tmp "/big.txt")))
  (mkdir tmp #o700)
  (call-with-output-file f-ok (lambda (p) (display "hello\n" p)))
  (call-with-output-file f-big (lambda (p) (display (make-string 100 #\a) p)))
  (let ((r-ok (read-regular-file-utf8 'util-test f-ok 64))
        (r-big (read-regular-file-utf8 'util-test f-big 16))
        (r-dir (read-regular-file-utf8 'util-test tmp 64)))
    (test-equal "read-regular-file-utf8 reads valid UTF-8" "hello\n" (ok-value r-ok))
    (test-assert "read-regular-file-utf8 rejects oversize with GM_EFBIG"
      (and (err? r-big) (= (kernel-error-errno (err-error r-big)) GM_EFBIG)))
    (test-assert "read-regular-file-utf8 rejects directory with GM_EINVAL"
      (and (err? r-dir) (= (kernel-error-errno (err-error r-dir)) GM_EINVAL))))
  (false-if-exception (delete-file f-ok))
  (false-if-exception (delete-file f-big))
  (false-if-exception (rmdir tmp)))

;; 7. Concurrency, scoped cleanup, guardian pump & source locs
(test-assert "require-fibers-scheduler rejects outside Fibers"
  (raises-assertion? (lambda () (require-fibers-scheduler 'util-test))))
(let ((b (make-atomic-box 0)))
  (test-equal "atomic-next-id! increments monotonically"
    '(1 2 3) (list (atomic-next-id! b) (atomic-next-id! b) (atomic-next-id! b))))
(let ((closed 0))
  (test-equal "call-with-managed-resource closes once on normal return"
    99 (call-with-managed-resource (lambda () (ok 99))
                                   (lambda (_x) (set! closed (+ closed 1)))
                                   (lambda (x) x)))
  (test-equal "call-with-managed-resource closed count normal" 1 closed)
  (test-assert "call-with-managed-resource closes once on exception"
    (raises-any?
     (lambda ()
       (call-with-managed-resource (lambda () (ok 1))
                                   (lambda (_x) (set! closed (+ closed 1)))
                                   (lambda (_x) (error "boom"))))))
  (test-equal "call-with-managed-resource closed count after unwind" 2 closed))
(let* ((queue (list 'a 'b))
       (seen '())
       (state-box (make-atomic-box 'idle))
       (pump! #f))
  (set! pump!
        (make-guardian-pump
         (lambda ()
           (if (null? queue)
               #f
               (let ((x (car queue)))
                 (set! queue (cdr queue))
                 x)))
         (lambda (item)
           (set! seen (cons item seen))
           ;; Trigger re-entrant pump while 'pumping -> transitions to 'again.
           (when (eq? item 'a)
             (set! queue (append queue (list 'c)))
             (pump!)))
         state-box))
  (pump!)
  (test-equal "make-guardian-pump drains re-entrant items and returns to idle"
    '(a b c) (reverse seen))
  (test-equal "make-guardian-pump state returns to idle"
    'idle (atomic-box-ref state-box)))
(call-with-values (lambda () (extract-guile-source-loc '(0 "foo.scm" 9 . 4)))
  (lambda (f l c)
    (test-equal "extract-guile-source-loc pair tuple" '("foo.scm" 10 4) (list f l c))))
(call-with-values (lambda () (extract-guile-source-loc #("bar.scm" 0 2)))
  (lambda (f l c)
    (test-equal "extract-guile-source-loc vector tuple" '("bar.scm" 1 2) (list f l c))))

;; 8. H1: with-nonblocking-lock (Fibers 100 Hz preemption + multi-pthread + multi-val + unwind)
(let ((lk (make-nonblocking-lock)))
  (call-with-values
    (lambda ()
      (with-nonblocking-lock lk (lambda () (values 'a 'b 'c))))
    (lambda xs
      (test-equal "with-nonblocking-lock preserves multiple values" '(a b c) xs)))
  (test-assert "with-nonblocking-lock unlocks on exception unwind"
    (raises-any? (lambda () (with-nonblocking-lock lk (lambda () (error "boom"))))))
  (test-equal "with-nonblocking-lock usable after unwind"
    42 (with-nonblocking-lock lk (lambda () 42)))
  ;; Concurrent Fibers preemption stress (8 fibers x 500 increments)
  (let ((counter 0)
        (errs 0))
    (run-fibers
     (lambda ()
       (let ((done (make-channel)))
         (do ((f 0 (+ f 1))) ((>= f 8))
           (spawn-fiber
            (lambda ()
              (with-exception-handler
                (lambda (_ex) (set! errs (+ errs 1)))
                (lambda ()
                  (do ((i 0 (+ i 1))) ((>= i 500))
                    (with-nonblocking-lock lk
                      (lambda ()
                        (let ((v counter))
                          (set! counter (+ v 1)))))))
                #:unwind? #t)
              (put-message done #t))))
         (do ((f 0 (+ f 1))) ((>= f 8))
           (get-message done))))
     #:parallelism 2
     #:hz 100
     #:drain? #f)
    (test-equal "with-nonblocking-lock Fibers 100 Hz contention exact count" 4000 counter)
    (test-equal "with-nonblocking-lock Fibers 100 Hz contention zero errors" 0 errs))
  ;; Multi-pthread contention outside Fibers (4 threads x 250 increments)
  (let* ((pcounter 0)
         (threads
          (map (lambda (_i)
                 (call-with-new-thread
                  (lambda ()
                    (do ((k 0 (+ k 1))) ((>= k 250))
                      (with-nonblocking-lock lk
                        (lambda ()
                          (let ((v pcounter))
                            (set! pcounter (+ v 1)))))))))
               '(1 2 3 4))))
    (for-each join-thread threads)
    (test-equal "with-nonblocking-lock multi-pthread exact count" 1000 pcounter)))

;; 9. H1: call-with-eval-cleanup once-only + simulated prompt-abort drain
(let ((n 0)
      (cbox (make-atomic-box '())))
  (parameterize ((%eval-cleanup-box cbox))
    (test-equal "call-with-eval-cleanup normal return"
      'ok
      (call-with-eval-cleanup (lambda () (set! n (+ n 1))) (lambda () 'ok)))
    (test-equal "call-with-eval-cleanup ran once" 1 n)
    (test-equal "call-with-eval-cleanup removed from box" '() (atomic-box-ref cbox))
    ;; Simulated prompt-abort skipping normal exit
    (let ((tag (make-prompt-tag 'h1-abort)))
      (call-with-prompt tag
        (lambda ()
          (call-with-eval-cleanup
            (lambda () (set! n (+ n 1)))
            (lambda () (abort-to-prompt tag 'cancelled))))
        (lambda (_k _v)
          (for-each (lambda (fn) (fn)) (atomic-box-swap! cbox '())))))
    (test-equal "call-with-eval-cleanup ran on prompt-abort drain" 2 n)))

;; 10. H1: Guardian cohort GC reclamation of unreachable <event-signal> FDs (INV-F3)
(let ((fds-before (length (open-eventfds))))
  (let ((make-garbage!
         (lambda ()
           (do ((i 0 (+ i 1))) ((>= i 16))
             (let ((es (result-unwrap! (make-event-signal))))
               (event-signal! es 1))))))
    (make-garbage!)
    (scrub-vm-stack 64)
    (do ((g 0 (+ g 1))) ((>= g 4))
      (gc)
      (usleep 20000)))
  (let ((fds-after (length (open-eventfds))))
    (test-assert "H1 guardian cohort reclaims unreachable <event-signal> FDs"
      (<= (- fds-after fds-before) 2))))

(test-end "util")

(finish-test-suite! "guixmacs-kernel")
