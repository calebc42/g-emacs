;;; guixmacs --- SRFI-64 unit test suite for Milestone 0 kernel spine
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-64)
             (srfi srfi-1)
             (rnrs bytevectors)
             (ice-9 exceptions)
             (system vm program)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs env)
             (guixmacs contracts)
             (guixmacs kernel reactor)
             (guixmacs kernel pty)
             (guixmacs kernel pool)
             (fibers)
             (fibers channels)
             (fibers operations)
             (fibers timers))

;;; --- Clean SRFI-64 runner (no *.log files in CWD, explicit exit status) ---

(define (make-clean-runner)
  (let ((r (test-runner-null)))
    (test-runner-on-group-begin!
     r
     (lambda (_runner suite-name _count)
       (format #t "[GROUP] ~a~%" suite-name)))
    (test-runner-on-test-end!
     r
     (lambda (runner)
       (let ((kind (test-result-kind runner)))
         (when (memq kind '(fail xpass))
           (format (current-error-port)
                   "[~a] ~a: ~s~%"
                   (string-upcase (symbol->string kind))
                   (test-runner-test-name runner)
                   (test-result-alist runner))))))
    (test-runner-on-final!
     r
     (lambda (runner)
       (format #t "SRFI-64 summary: ~a passed, ~a failed, ~a xpass, ~a skipped~%"
               (test-runner-pass-count runner)
               (test-runner-fail-count runner)
               (test-runner-xpass-count runner)
               (test-runner-skip-count runner))))
    r))

(test-runner-factory make-clean-runner)

;;; --- Test helpers ---

(define (raises-assertion? thunk)
  (with-exception-handler
    (lambda (ex)
      (and (error? ex)
           (assertion-failure? ex)
           (exception-with-message? ex)))
    (lambda ()
      (thunk)
      #f)
    #:unwind? #t))

(define (raises-any? thunk)
  (with-exception-handler
    (lambda (_ex) #t)
    (lambda ()
      (thunk)
      #f)
    #:unwind? #t))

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

(define (fibers-test-group name thunk)
  (test-begin name)
  (with-exception-handler
    (lambda (ex)
      (test-end name)
      (raise-exception ex))
    (lambda ()
      (let ((res (thunk)))
        (test-end name)
        res))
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
  (test-equal "GM_EMFILE" 24 GM_EMFILE)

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
           (not (getenv-os-path "GUIXMACS_DEFINITELY_UNSET_ENV_9999"))))))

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
;;; Phase B: Fibers Scheduler Tests (Groups 5-10)
;;; ============================================================================

(define tmp-dir
  (string-append (or (getenv "TMPDIR") "/tmp")
                 "/guixmacs-unit-"
                 (number->string (getpid))))

(system* "rm" "-rf" tmp-dir)
(mkdir tmp-dir)

(with-exception-handler
  (lambda (ex)
    (system* "rm" "-rf" tmp-dir)
    (raise-exception ex))
  (lambda ()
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
                         GM_EBADF (err-errno (timer-arm-ms! tm 5))))))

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
                         GM_EBADF (err-errno (mux-poll-ready! mux))))))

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
                 (sigxcpu (guile-signal 'SIGXCPU 24)))
             (test-equal "reject SIGKILL" GM_EINVAL (err-errno (make-signal-watcher (list SIGKILL))))
             (test-equal "reject SIGSTOP" GM_EINVAL (err-errno (make-signal-watcher (list SIGSTOP))))
             (test-equal "reject SIGSEGV" GM_EINVAL (err-errno (make-signal-watcher (list SIGSEGV))))
             (test-equal "reject SIGPWR" GM_EINVAL (err-errno (make-signal-watcher (list sigpwr))))
             (test-equal "reject SIGXCPU" GM_EINVAL (err-errno (make-signal-watcher (list sigxcpu)))))))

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
               (raises-any? (lambda () (gm-pty-resize! (pty-raw p) 24 80 -1 0))))
             (test-assert "gm-pty-resize! C rejects ypix=65536"
               (raises-any? (lambda () (gm-pty-resize! (pty-raw p) 24 80 0 65536))))
             (pty-kill! p SIGKILL)
             (pty-wait p)
             (pty-close! p)
             (test-equal "closed pty-resize! returns GM_EBADF"
                         GM_EBADF (err-errno (pty-resize! p 24 80))))))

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
                (test-assert "io-sleep-us 1000us" (ok? (io-sleep-us pool 1000)))))
            #:threads 4)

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
                         GM_ECANCELED (err-errno (io-stat pool2 tmp-dir))))))))
     #:hz 100 #:parallelism 2 #:drain? #t)
    (system* "rm" "-rf" tmp-dir))
  #:unwind? #t)

(define fail-count (test-runner-fail-count main-runner))
(define xpass-count (test-runner-xpass-count main-runner))
(test-end "guixmacs-kernel")
(exit (if (and (= fail-count 0) (= xpass-count 0)) 0 1))
