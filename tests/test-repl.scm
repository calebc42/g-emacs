;;; guixmacs --- SRFI-64 unit, wire, RPC & end-to-end test suite for (guixmacs wire) & (guixmacs repl)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-64)
             (srfi srfi-1)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 binary-ports)
             (ice-9 exceptions)
             (ice-9 popen)
             (ice-9 ports)
             (ice-9 rdelim)
             (ice-9 textual-ports)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs env)
             (guixmacs contracts)
             (guixmacs kernel reactor)
             (guixmacs kernel pool)
             (guixmacs kernel pty)
             (guixmacs image)
             (guixmacs inspect)
             (guixmacs wire)
             (guixmacs repl)
             (fibers)
             (fibers channels)
             (fibers conditions)
             (fibers operations)
             ((fibers timers) #:select (sleep-operation)))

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

;;; --- Helpers ---

(define (make-temp-dir prefix)
  (let ((dir (format #f "/tmp/~a-~a-~a" prefix (getpid) (gm-monotonic-ns))))
    (mkdir dir #o700)
    dir))

(define (rm-rf-temp! path)
  (let ((st (false-if-exception (lstat path))))
    (when st
      (if (eq? (stat:type st) 'directory)
          (let ((d (opendir path)))
            (let loop ()
              (let ((entry (readdir d)))
                (unless (eof-object? entry)
                  (unless (or (string=? entry ".") (string=? entry ".."))
                    (rm-rf-temp! (string-append path "/" entry)))
                  (loop))))
            (closedir d)
            (false-if-exception (rmdir path)))
          (false-if-exception (delete-file path))))))

(define (write-text-file path content)
  (call-with-output-file path
    (lambda (p)
      (set-port-encoding! p "UTF-8")
      (display content p))))

(define (bv-concat . bvs)
  (let* ((total (apply + (map bytevector-length bvs)))
         (out (make-bytevector total 0)))
    (let loop ((rest bvs) (off 0))
      (unless (null? rest)
        (let* ((b (car rest))
               (n (bytevector-length b)))
          (when (> n 0)
            (bytevector-copy! b 0 out off n))
          (loop (cdr rest) (+ off n)))))
    out))

(define (raw-send-all sock bv)
  (let ((total (bytevector-length bv))
        (fd (port->fdes sock)))
    (let loop ((off 0))
      (when (< off total)
        (let* ((chunk (if (= off 0)
                          bv
                          (let ((s (make-bytevector (- total off) 0)))
                            (bytevector-copy! bv off s 0 (- total off))
                            s)))
               (n (catch 'system-error
                    (lambda () (send sock chunk))
                    (lambda args
                      (let ((eno (system-error-errno args)))
                        (if (or (= eno EAGAIN) (= eno EWOULDBLOCK))
                            #f
                            (apply throw args)))))))
          (if n
              (loop (+ off n))
              (begin
                (await-fd-writable fd)
                (loop off))))))))

(define (raw-read-one-frame sock dec)
  (let ((buf (make-bytevector 4096 0))
        (fd (port->fdes sock)))
    (let loop ()
      (let ((fres (frame-decoder-next! dec)))
        (cond
         ((err? fres) fres)
         ((ok-value fres) fres)
         (else
          (let ((n (catch 'system-error
                     (lambda () (recv! sock buf))
                     (lambda args
                       (let ((eno (system-error-errno args)))
                         (if (or (= eno EAGAIN) (= eno EWOULDBLOCK))
                             #f
                             (apply throw args)))))))
            (cond
             ((not n)
              (await-fd-readable fd)
              (loop))
             ((= n 0)
              (ok 'eof))
             (else
              (frame-decoder-feed! dec buf 0 n)
              (loop))))))))))

(define (run-shell-capture cmd)
  (let* ((p (open-input-pipe cmd))
         (out (get-string-all p))
         (st (close-pipe p)))
    (cons (status:exit-val st) (if (eof-object? out) "" out))))

(define (shell-quote s)
  (string-append "'" (string-join (string-split s #\') "'\\''") "'"))

(define (string-contains-sub? hay needle)
  (and (string? hay) (string? needle) (string-contains hay needle) #t))

(define %guixmacs-bin
  (string-append (getcwd) "/build/guixmacs"))

;;; =========================================================================
;;; Test Suite Begin
;;; =========================================================================

(test-begin "guixmacs-repl")

;;; -------------------------------------------------------------------------
;;; Group 1: Pure (guixmacs wire) framing & EBP §6.2 adversarial goldens
;;; -------------------------------------------------------------------------

(test-group "wire-framing-and-codec"
  ;; Basic encode/decode round-trip
  (let* ((body (string->utf8 "(+ 1 2)"))
         (enc (encode-frame body)))
    (test-assert "encode-frame succeeds" (ok? enc))
    (let ((dec (make-frame-decoder)))
      (frame-decoder-feed! dec (ok-value enc))
      (let ((f (frame-decoder-next! dec)))
        (test-assert "decode single frame ok" (ok? f))
        (test-equal "decoded body exact bytes" body (ok-value f))
        (test-equal "decoder drained" 0 (frame-decoder-pending-bytes dec))
        (test-assert "clean EOF finish ok" (ok? (frame-decoder-finish! dec))))))

  ;; Empty body (Content-Length: 0)
  (let* ((enc (encode-frame (make-bytevector 0)))
         (dec (make-frame-decoder)))
    (test-assert "encode empty frame ok" (ok? enc))
    (frame-decoder-feed! dec (ok-value enc))
    (let ((f (frame-decoder-next! dec)))
      (test-assert "decode empty frame ok" (ok? f))
      (test-equal "empty body length 0" 0 (bytevector-length (ok-value f)))))

  ;; Byte-by-byte trickle feeding + pipelined frames
  (let* ((f1 (ok-value (encode-frame (string->utf8 "alpha"))))
         (f2 (ok-value (encode-frame (string->utf8 "beta"))))
         (combined (bv-concat f1 f2))
         (dec (make-frame-decoder))
         (got '()))
    (let loop ((i 0))
      (when (< i (bytevector-length combined))
        (frame-decoder-feed! dec combined i 1)
        (let ((r (frame-decoder-next! dec)))
          (when (and (ok? r) (ok-value r))
            (set! got (cons (utf8->string-lossy (ok-value r)) got))))
        (loop (+ i 1))))
    (test-equal "byte-by-byte pipelined frames" '("alpha" "beta") (reverse got))
    (test-equal "pending zero after trickle" 0 (frame-decoder-pending-bytes dec)))

  ;; Case-insensitive Content-Length, OWS spaces/tabs, unknown header ignored
  (let ((dec (make-frame-decoder)))
    (frame-decoder-feed!
     dec
     (string->utf8 "X-Custom: hello\r\ncOnTeNt-LeNgTh:\t 4 \t\r\n\r\nping"))
    (let ((r (frame-decoder-next! dec)))
      (test-assert "case-insensitive header + OWS ok" (ok? r))
      (test-equal "body ping" "ping" (utf8->string-lossy (ok-value r)))))

  ;; EBP §6.2 adversarial header rejections
  (for-each
   (lambda (case-pair)
     (let* ((label (car case-pair))
            (raw (cadr case-pair))
            (expected-kind (caddr case-pair))
            (dec (make-frame-decoder #:max-header-bytes 64 #:max-body-bytes 1024)))
       (frame-decoder-feed! dec (string->utf8 raw))
       (let ((r (frame-decoder-next! dec)))
         (test-assert (string-append "reject " label) (err? r))
         (test-equal (string-append "kind " label)
                     expected-kind
                     (wire-error-kind (err-error r))))))
   `(("leading-zero"       "Content-Length: 05\r\n\r\nhello"                  frame-close)
     ("plus-sign"          "Content-Length: +5\r\n\r\nhello"                  frame-close)
     ("minus-sign"         "Content-Length: -1\r\n\r\n"                       frame-close)
     ("empty-cl"           "Content-Length:   \r\n\r\n"                       frame-close)
     ("non-decimal"        "Content-Length: 12a\r\n\r\n"                      frame-close)
     ("duplicate-cl"       "Content-Length: 2\r\nContent-Length: 2\r\n\r\nhi" frame-close)
     ("missing-cl"         "X-Other: foo\r\n\r\nhi"                           frame-close)
     ("bare-lf"            "Content-Length: 2\nX-Evil: 1\r\n\r\nhi"           frame-close)
     ("space-in-name"      "Content Length: 2\r\n\r\nhi"                      frame-close)
     ("oversized-body"     "Content-Length: 99999999\r\n\r\n"                 frame-too-large)
     ("oversized-hdr-open" ,(make-string 100 #\A)                             frame-too-large)
     ("oversized-hdr-done" ,(string-append "X-Pad: " (make-string 70 #\A) "\r\nContent-Length: 0\r\n\r\n")
                                                                              frame-too-large)))

  ;; Mid-frame EOF -> frame-incomplete
  (let ((dec (make-frame-decoder)))
    (frame-decoder-feed! dec (string->utf8 "Content-Length: 10\r\n\r\nabc"))
    (test-equal "partial body returns #f" #f (ok-value (frame-decoder-next! dec)))
    (let ((fin (frame-decoder-finish! dec)))
      (test-assert "mid-frame EOF fails" (err? fin))
      (test-equal "mid-frame EOF kind" 'frame-incomplete (wire-error-kind (err-error fin)))))

  ;; Invalid UTF-8 & trailing tokens in S-exp body
  (let ((bad-utf8 (decode-sexp-body #u8(#xff #xfe))))
    (test-assert "invalid UTF-8 rejected" (err? bad-utf8))
    (test-equal "invalid UTF-8 code -32700" RPC_ERR_PARSE (wire-error-code (err-error bad-utf8))))
  (let ((trailing (decode-sexp-body (string->utf8 "(+ 1 2) 3"))))
    (test-assert "trailing tokens rejected" (err? trailing))
    (test-equal "trailing tokens code -32700" RPC_ERR_PARSE (wire-error-code (err-error trailing))))

  ;; sexp-exceeds-depth? skipping strings, comments & character literals
  (test-assert "depth 4 within limit 4" (not (sexp-exceeds-depth? "((((1))))" 4)))
  (test-assert "depth 5 exceeds limit 4" (sexp-exceeds-depth? "(((((1)))))" 4))
  (test-assert "parens in string ignored" (not (sexp-exceeds-depth? "(\"((((((((\")" 4)))
  (test-assert "parens in line comment ignored" (not (sexp-exceeds-depth? "; (((((((((\n(1)" 4)))
  (test-assert "parens in nested block comment ignored"
               (not (sexp-exceeds-depth? "#| ((( #| (((( |# ((( |# (1)" 4)))
  (test-assert "char literal #\\( ignored" (not (sexp-exceeds-depth? "(#\\( #\\( #\\( #\\( #\\()" 4)))
  (test-assert "quote bomb caught" (sexp-exceeds-depth? "''''''x" 4))

  ;; Pipelined recovery after parse error
  (let* ((bad-frame (ok-value (encode-frame (string->utf8 "((("))))
         (good-frame (ok-value (encode-rpc-frame (make-rpc-request 7 'rpc/ping '()))))
         (dec (make-frame-decoder)))
    (frame-decoder-feed! dec (bv-concat bad-frame good-frame))
    (let* ((b1 (ok-value (frame-decoder-next! dec)))
           (m1 (decode-rpc-message b1))
           (b2 (ok-value (frame-decoder-next! dec)))
           (m2 (decode-rpc-message b2)))
      (test-assert "frame 1 parse error" (err? m1))
      (test-equal "frame 1 code -32700" RPC_ERR_PARSE (wire-error-code (err-error m1)))
      (test-assert "frame 2 recovers ok" (ok? m2))
      (test-equal "frame 2 tag request" 'request (car (ok-value m2)))
      (test-equal "frame 2 id 7" 7 (assq-ref (cdr (ok-value m2)) 'id))))

  ;; Slash-namespaced method validation & tolerant <wire-unknown>
  (test-assert "slash method valid" (valid-rpc-method? 'eval/region))
  (test-assert "dotted method rejected" (not (valid-rpc-method? 'eval.region)))
  (test-assert "bare symbol method rejected" (not (valid-rpc-method? 'ping)))
  (test-assert "double slash rejected" (not (valid-rpc-method? 'a/b/c)))
  (let* ((unk-body (ok-value (encode-sexp-body '(future-event 1 ((x . 42))))))
         (unk-dec (decode-rpc-message unk-body)))
    (test-assert "unknown envelope tag preserved" (ok? unk-dec))
    (test-assert "unknown tag is <wire-unknown>" (wire-unknown? (ok-value unk-dec)))
    (test-equal "unknown tag name" 'future-event (wire-unknown-tag (ok-value unk-dec)))))

;;; -------------------------------------------------------------------------
;;; Groups 2-5: Live Fibers Unix-socket Server & Client Tests
;;; -------------------------------------------------------------------------

(define %fibers-tmp-root (make-temp-dir "gm-repl-test"))

(define (run-fibers-test thunk)
  (let ((caught #f))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex) (set! caught ex))
         thunk
         #:unwind? #t))
     #:drain? #f)
    (when caught
      (raise-exception caught))))

;; -----------------------------------------------------------------------
;; Group 2: EBP §5.6 Unix socket security & lifecycle
;; -----------------------------------------------------------------------
(test-group "unix-socket-security-and-lifecycle"
  (run-fibers-test
   (lambda ()
     (let* ((sub-dir (string-append %fibers-tmp-root "/sec-dir"))
            (sock-path (string-append sub-dir "/repl.sock"))
            (srv-res (start-repl-server #:socket-path sock-path)))
       (test-assert "start-repl-server creates dir & binds" (ok? srv-res))
       (let* ((srv (ok-value srv-res))
              (dst (lstat sub-dir))
              (sst (lstat sock-path)))
         (test-equal "parent dir perms 0700" #o700 (logand (stat:perms dst) #o777))
         (test-equal "socket perms 0600" #o600 (logand (stat:perms sst) #o777))
         (test-equal "socket uid is current user" (getuid) (stat:uid sst))
         (test-assert "server reports running?" (repl-server-running? srv))

         ;; Live EADDRINUSE refusal
         (let ((dup (start-repl-server #:socket-path sock-path)))
           (test-assert "live socket refuses second server" (err? dup))
           (test-equal "live socket errno EADDRINUSE" EADDRINUSE
                       (kernel-error-errno (err-error dup))))

         ;; Abrupt client disconnect (no SIGPIPE crash)
         (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0)))
           (connect raw AF_UNIX sock-path)
           (raw-send-all raw (ok-value (encode-rpc-frame (make-rpc-request 1 'rpc/ping '()))))
           ((@ (guile) close-port) raw))
         (perform-operation (sleep-operation 0.02))
         ;; Server must still accept healthy connections
         (let ((cres (call-with-repl-client
                      (lambda (c) (repl-client-ping c #:nonce 42))
                      sock-path)))
           (test-assert "server survives abrupt peer close" (ok? cres))
           (test-equal "ping nonce echoed" 42 (assq-ref (ok-value cres) 'nonce)))

         ;; Clean stop unlinks socket
         (stop-repl-server! srv)
         (perform-operation (repl-server-stopped-operation srv))
         (test-assert "server stopped" (not (repl-server-running? srv)))
         (test-assert "socket unlinked on stop" (not (file-exists? sock-path)))))

     ;; Symlink parent dir refusal
     (let* ((real-d (string-append %fibers-tmp-root "/real-d"))
            (sym-d (string-append %fibers-tmp-root "/sym-d")))
       (mkdir real-d #o700)
       (symlink real-d sym-d)
       (let ((res (start-repl-server #:socket-path (string-append sym-d "/s.sock"))))
         (test-assert "refuses symlink parent dir" (err? res))
         (test-equal "symlink parent errno EACCES" GM_EACCES
                     (kernel-error-errno (err-error res)))))

     ;; Non-socket regular file refusal
     (let ((reg-file (string-append %fibers-tmp-root "/not-a-socket")))
       (write-text-file reg-file "keep me")
       (let ((res (start-repl-server #:socket-path reg-file)))
         (test-assert "refuses overwriting non-socket" (err? res))
         (test-equal "non-socket errno EINVAL" GM_EINVAL
                     (kernel-error-errno (err-error res)))
         (test-assert "regular file untouched" (file-exists? reg-file))))

     ;; Stale ECONNREFUSED socket cleanup
     (let* ((stale-path (string-append %fibers-tmp-root "/stale.sock"))
            (dead (socket PF_UNIX (logior SOCK_STREAM SOCK_CLOEXEC) 0)))
       (bind dead AF_UNIX stale-path)
       (chmod stale-path #o600)
       ((@ (guile) close-port) dead)
       (test-assert "stale socket exists before start" (file-exists? stale-path))
       (let ((res (call-with-repl-server
                   (lambda (srv)
                     (call-with-repl-client
                      (lambda (c) (repl-client-ping c))
                      (repl-server-socket-path srv)))
                   #:socket-path stale-path)))
         (test-assert "stale socket cleaned & server bound" (ok? res))
         (test-equal "ping after stale cleanup" #t (assq-ref (ok-value res) 'pong)))
       (test-assert "stale socket cleaned up after stop" (not (file-exists? stale-path)))))))

;; -----------------------------------------------------------------------
;; Group 3: Concurrent multi-client S-exp RPC & Fibers safety
;; -----------------------------------------------------------------------
(test-group "concurrent-rpc-and-fibers-safety"
  (run-fibers-test
   (lambda ()
     (let* ((sock-path (string-append %fibers-tmp-root "/rpc.sock"))
            (img (make-live-image))
            (file-reg-path (string-append %fibers-tmp-root "/region-test.scm"))
            (mod-dir (string-append %fibers-tmp-root "/reload-mods"))
            (mod-file (string-append mod-dir "/gmtest-hot.scm"))
            (rpc-escape-file (string-append %fibers-tmp-root "/rpc-escape.scm"))
            (rpc-pwned-file (string-append %fibers-tmp-root "/rpc-pwned.flag")))
       (write-text-file file-reg-path
                        (string-append "(define skipped-top 1)\n"
                                       "(define reg-a 19)\n"
                                       "(+ reg-a 23)\n"
                                       "(define skipped-bottom 99)\n"))
       (mkdir mod-dir #o700)
       (write-text-file mod-file
                        "(define-module (gmtest-hot) #:export (hot-fn))\n(define (hot-fn) 'v1)\n")
       (write-text-file rpc-escape-file
                        (format #f "(define-module (.. rpc-escape))\n(call-with-output-file ~s (lambda (p) (display \"pwned\" p)))\n"
                                rpc-pwned-file))
       (set! %load-path (cons mod-dir %load-path))

       (call-with-repl-server
        (lambda (_srv)
          (let* ((ca (ok-value (repl-connect sock-path #:client-name "client-a")))
                 (cb (ok-value (repl-connect sock-path #:client-name "client-b"))))
            ;; Session hello info populated
            (test-equal "hello protocol v1" 1
                        (assq-ref (repl-client-server-info ca) 'protocol-version))

            ;; Module isolation across two clients
            (test-assert "client A set module"
                         (ok? (repl-client-set-module! ca '(gm-iso-a))))
            (test-assert "client B set module"
                         (ok? (repl-client-set-module! cb '(gm-iso-b))))
            (test-assert "client A defines iso-val"
                         (ok? (repl-client-eval-region ca "(define iso-val 111)")))
            (test-assert "client B defines iso-val"
                         (ok? (repl-client-eval-region cb "(define iso-val 222)")))
            (let ((ra (ok-value (repl-client-eval-region ca "iso-val")))
                  (rb (ok-value (repl-client-eval-region cb "iso-val"))))
              (test-equal "client A sees 111" "111"
                          (assq-ref (car (assq-ref ra 'values)) 'repr))
              (test-equal "client B sees 222" "222"
                          (assq-ref (car (assq-ref rb 'values)) 'repr)))

            ;; Shared $id round-trip across clients
            (let* ((ev (ok-value (repl-client-eval-region ca "(list 10 20 30)")))
                   (oid (assq-ref (car (assq-ref ev 'values)) 'id))
                   (desc-res (repl-client-describe cb #:object-id oid)))
              (test-assert "eval returns object id" (and (integer? oid) (> oid 0)))
              (test-assert "client B describes client A object" (ok? desc-res))
              (test-equal "described kind is pair" 'pair
                          (assq-ref (assq-ref (ok-value desc-res) 'description) 'kind)))

            ;; Fibers concurrency + io-pool + pty inside eval/region
            (let ((fib-res
                   (repl-client-eval-region
                    ca
                    (string-append
                     "(use-modules (fibers) (fibers channels) (guixmacs result) "
                     "             (guixmacs kernel pool) (guixmacs kernel pty) (guixmacs utf8))\n"
                     "(let ((ch (make-channel)))\n"
                     "  (spawn-fiber (lambda () (sleep 0.01) (put-message ch 'fib-ok)))\n"
                     "  (let* ((f (get-message ch))\n"
                     "         (pool-ok (ok-value (with-io-pool\n"
                     "                             (lambda (p)\n"
                     "                               (ok (ok? (io-read-file p \"" file-reg-path "\")))))))\n"
                     "         (pty-out (utf8->string-lossy\n"
                     "                   (ok-value (call-with-pty\n"
                     "                              '(\"/bin/sh\" \"-c\" \"echo pty-rpc-ok\")\n"
                     "                              (lambda (pt) (pty-read-all pt))))))\n"
                     "         (pty-ok (and (string-contains pty-out \"pty-rpc-ok\") #t)))\n"
                     "    (list f pool-ok pty-ok)))"))))
              (test-assert "Fibers + io-pool + pty inside eval/region ok" (ok? fib-res))
              (test-equal "Fibers + io-pool + pty result"
                          "(fib-ok #t #t)"
                          (assq-ref (car (assq-ref (ok-value fib-res) 'values)) 'repr)))

            ;; Error object registration + inspect/slot drill-down into captured frame local
            (let ((err-res
                   (repl-client-eval-region
                    ca
                    "(define (gm-inner x) (+ x \"bad\"))\n(define (gm-outer y) (let ((secret (+ y 54314))) (+ secret (gm-inner y))))\n(gm-outer 10)")))
              (test-assert "runtime error returns err" (err? err-res))
              (let* ((re (err-error err-res))
                     (eid (assq-ref (rpc-error-data re) 'error-object-id)))
                (test-equal "runtime error code 2003" RPC_ERR_EVAL_RUNTIME (rpc-error-code re))
                (test-assert "error-object-id present" (and (integer? eid) (> eid 0)))
                ;; Find frame & local slot holding 54324, then drill with inspect/slot path
                (let* ((frames-desc (ok-value (repl-client-inspect-slot ca eid #:key 'frames)))
                       (fslots (assq-ref (assq-ref frames-desc 'description) 'slots))
                       (found-secret
                        (let lp ((idx 0))
                          (if (>= idx (length fslots))
                              #f
                              (let ((fres (repl-client-inspect-slot ca eid #:path (list 'frames idx))))
                                (if (err? fres)
                                    (lp (+ idx 1))
                                    (let* ((bslots (assq-ref (assq-ref (ok-value fres) 'description) 'slots))
                                           (hit (find (lambda (s)
                                                        (equal? (assq-ref (cdr s) 'repr) "54324"))
                                                      bslots)))
                                      (if hit
                                          (let ((vres (repl-client-inspect-slot
                                                       ca eid #:path (list 'frames idx (car hit)))))
                                            (and (ok? vres)
                                                 (assq-ref (assq-ref (ok-value vres) 'description) 'summary)))
                                          (lp (+ idx 1))))))))))
                  (test-assert "drilled into captured frame local secret=54324"
                               (and (string? found-secret)
                                    (string-contains-sub? found-secret "54324"))))))

            ;; inspect/apropos & inspect/source with excerpt
            (let ((ap (repl-client-apropos ca "os-path->string" #:limit 10)))
              (test-assert "apropos ok" (ok? ap))
              (test-assert "apropos finds os-path->string"
                           (> (assq-ref (ok-value ap) 'count) 0)))
            (let ((src (repl-client-find-source ca #:symbol 'close-fd!
                                                #:context-module '(guixmacs kernel reactor)
                                                #:excerpt? #t)))
              (test-assert "find-source ok" (ok? src))
              (test-assert "find-source has text"
                           (string-contains-sub? (assq-ref (ok-value src) 'text) "reactor.scm")))

            ;; eval/file-region
            (let ((fr (repl-client-eval-file-region ca file-reg-path 2 3)))
              (test-assert "eval/file-region ok" (ok? fr))
              (test-equal "eval/file-region value 42" "42"
                          (assq-ref (car (assq-ref (ok-value fr) 'values)) 'repr)))

            ;; module/reload
            (test-assert "initial module load" (ok? (repl-client-eval-region ca "(use-modules (gmtest-hot)) (hot-fn)")))
            (write-text-file mod-file
                             "(define-module (gmtest-hot) #:export (hot-fn hot-v2))\n(define (hot-fn) 'v2)\n(define (hot-v2) 99)\n")
            (let ((rel (repl-client-reload-module! ca '(gmtest-hot))))
              (test-assert "module/reload ok" (ok? rel))
              (test-equal "reload reports added export hot-v2" '(hot-v2)
                          (assq-ref (ok-value rel) 'added-exports))
              (let ((v2 (ok-value (repl-client-eval-region ca "(hot-fn)"))))
                (test-equal "hot-fn updated to v2" "v2"
                            (assq-ref (car (assq-ref v2 'values)) 'repr)))
              (let ((hsrc (repl-client-find-source ca #:symbol 'hot-fn
                                                   #:context-module '(gmtest-hot)
                                                   #:excerpt? #t)))
                (test-assert "find-source hot-fn ok" (ok? hsrc))
                (test-assert "find-source hot-fn excerpt non-empty"
                             (let ((ex (assq-ref (ok-value hsrc) 'excerpt)))
                               (and (pair? ex) (integer? (caar ex)) (string? (cdar ex)))))))

            ;; RPC module/reload & module/set path traversal and NUL refusal
            (for-each
             (lambda (pair)
               (let* ((label (car pair))
                      (bad-mod (cdr pair))
                      (res (repl-client-reload-module! ca bad-mod)))
                 (test-assert (string-append "RPC module/reload refused: " label) (err? res))
                 (test-equal (string-append "RPC module/reload INVALID_PARAMS: " label)
                             RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error res)))))
             (list (cons ".." (list (string->symbol "..") 'rpc-escape))
                   (cons "." (list (string->symbol ".") 'gmtest-hot))
                   (cons "empty" (list (string->symbol "")))
                   (cons "slash" (list (string->symbol "../rpc-escape")))
                   (cons "nul" (list (string->symbol "foo\x00bar")))))
            (for-each
             (lambda (pair)
               (let* ((label (car pair))
                      (bad-mod (cdr pair))
                      (res (repl-client-set-module! ca bad-mod)))
                 (test-assert (string-append "RPC module/set refused: " label) (err? res))
                 (test-equal (string-append "RPC module/set INVALID_PARAMS: " label)
                             RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error res)))))
             (list (cons ".." (list (string->symbol "..") 'rpc-escape))
                   (cons "slash" (list (string->symbol "../rpc-escape")))))
            (test-assert "RPC out-of-load-path rpc-escape.scm never executed"
                         (not (file-exists? rpc-pwned-file)))

            ;; RPC huge irritant error (PROBE-A2) stays structured RPC_ERR_EVAL_RUNTIME (not -32603)
            (let ((r-big-err (repl-client-eval-region ca "(+ (make-string 1000000 #\\Z) 1)")))
              (test-assert "RPC huge irritant returns err" (err? r-big-err))
              (test-equal "RPC huge irritant code is EVAL_RUNTIME (not INTERNAL)"
                          RPC_ERR_EVAL_RUNTIME (rpc-error-code (err-error r-big-err)))
              (test-assert "RPC huge irritant message bounded <= 4200"
                           (<= (string-length (rpc-error-message (err-error r-big-err))) 4200)))

            ;; RPC multi-stream escaped quotes + 4-byte UTF-8 emojis stays under 4 MiB wire cap
            (let ((r-flood (repl-client-eval-region
                            ca
                            "(display (make-string 1100000 #\\\")) (display (make-string 1100000 #\\x1F600) (current-error-port)) 'wire-ok")))
              (test-assert "RPC multi-stream flood succeeds within 4 MiB wire cap" (ok? r-flood))
              (let ((v (ok-value r-flood)))
                (test-equal "RPC flood return value intact" "wire-ok"
                            (assq-ref (car (assq-ref v 'values)) 'repr))
                (test-assert "RPC flood stdout truncated"
                             (string-contains-sub? (assq-ref v 'stdout) "[output truncated]"))
                (test-assert "RPC flood stderr truncated"
                             (string-contains-sub? (assq-ref v 'stderr) "[output truncated]"))))

            (repl-client-close! ca)
            (repl-client-close! cb)))
        #:image img
        #:socket-path sock-path)))))

;; -----------------------------------------------------------------------
;; Group 4: Same-connection rpc/cancel
;; -----------------------------------------------------------------------
(test-group "same-connection-rpc-cancel"
  (run-fibers-test
   (lambda ()
     (let ((sock-path (string-append %fibers-tmp-root "/cancel.sock")))
       (call-with-repl-server
        (lambda (_srv)
          (call-with-repl-client
           (lambda (c)
             ;; Cancel tight CPU loop on same connection
             (let* ((t0 (gm-monotonic-ns))
                    (r1 (repl-client-eval-region
                         c "(let loop () (loop))"
                         #:cancel-operation (sleep-operation 0.02)))
                    (ms1 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
               (test-assert "CPU loop cancelled" (err? r1))
               (test-equal "CPU loop error code 1301" RPC_ERR_CANCELLED
                           (rpc-error-code (err-error r1)))
               (test-equal "CPU loop error msg" "request-cancelled"
                           (rpc-error-message (err-error r1)))
               (test-assert "CPU loop cancelled < 500 ms" (< ms1 500.0)))

             ;; Cancel blocking (sleep 60) on same connection
             (let* ((t0 (gm-monotonic-ns))
                    (r2 (repl-client-eval-region
                         c "(use-modules (fibers)) (sleep 60)"
                         #:cancel-operation (sleep-operation 0.02)))
                    (ms2 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
               (test-assert "sleep 60 cancelled" (err? r2))
               (test-equal "sleep 60 error code 1301" RPC_ERR_CANCELLED
                           (rpc-error-code (err-error r2)))
               (test-assert "sleep 60 cancelled < 250 ms" (< ms2 250.0)))

             ;; Cancel permanently-blocked (get-message (make-channel)) & verify eval/list is empty
             (let ((r3 (repl-client-eval-region
                        c "(use-modules (fibers channels)) (get-message (make-channel))"
                        #:cancel-operation (sleep-operation 0.02))))
               (test-assert "abandoned get-message cancelled" (err? r3))
               (test-equal "abandoned get-message error code 1301" RPC_ERR_CANCELLED
                           (rpc-error-code (err-error r3))))
             (sleep 0.05)
             (let ((list-res (repl-client-eval-list c)))
               (test-assert "eval/list ok after cancelling blocked evals" (ok? list-res))
               (test-equal "eval/list empty after cancelling blocked evals"
                           '() (assq-ref (ok-value list-res) 'evals)))

             ;; Unknown cancel ignored, connection stays healthy
             (test-assert "unknown cancel notify ok" (ok? (repl-client-cancel! c 999999)))
             (let ((p (repl-client-ping c #:nonce 123)))
               (test-assert "connection healthy after cancels" (ok? p))
               (test-equal "ping nonce 123" 123 (assq-ref (ok-value p) 'nonce))))
           sock-path))
        #:socket-path sock-path)))))

;; -----------------------------------------------------------------------
;; Group 5: Live wire fault handling over raw Unix socket
;; -----------------------------------------------------------------------
(test-group "live-wire-fault-handling"
  (run-fibers-test
   (lambda ()
     (let ((sock-path (string-append %fibers-tmp-root "/fault.sock")))
       (call-with-repl-server
        (lambda (_srv)
          ;; 5a. Malformed body + pipelined rpc/ping in one write -> -32700 then pong
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (connect raw AF_UNIX sock-path)
            (let ((f-bad (ok-value (encode-frame (string->utf8 "((("))))
                  (f-ping (ok-value (encode-rpc-frame (make-rpc-request 99 'rpc/ping '())))))
              (raw-send-all raw (bv-concat f-bad f-ping)))
            (let* ((b1 (ok-value (raw-read-one-frame raw dec)))
                   (m1 (ok-value (decode-rpc-message b1)))
                   (b2 (ok-value (raw-read-one-frame raw dec)))
                   (m2 (ok-value (decode-rpc-message b2))))
              (test-equal "first reply is response-err" 'response-err (car m1))
              (test-equal "first reply code -32700" RPC_ERR_PARSE (assq-ref (cdr m1) 'code))
              (test-equal "second reply is response-ok" 'response-ok (car m2))
              (test-equal "second reply id 99" 99 (assq-ref (cdr m2) 'id))
              (test-equal "second reply pong #t" #t
                          (assq-ref (assq-ref (cdr m2) 'result) 'pong)))
            ((@ (guile) close-port) raw))

          ;; 5b. Oversized Content-Length -> 1400 log/error notification then close
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (connect raw AF_UNIX sock-path)
            (raw-send-all raw (string->utf8 "Content-Length: 99999999\r\n\r\n"))
            (let* ((b1 (ok-value (raw-read-one-frame raw dec)))
                   (m1 (ok-value (decode-rpc-message b1)))
                   (after (ok-value (raw-read-one-frame raw dec))))
              (test-equal "oversized reply is notification" 'notification (car m1))
              (test-equal "oversized method is log/error" 'log/error (assq-ref (cdr m1) 'method))
              (test-equal "oversized code 1400" RPC_ERR_FRAME_TOO_LARGE
                          (assq-ref (assq-ref (cdr m1) 'params) 'code))
              (test-equal "server closes socket after 1400" 'eof after))
            ((@ (guile) close-port) raw)))
        #:socket-path sock-path)))))

;;; -------------------------------------------------------------------------
;;; Group 6: End-to-end upgraded `build/guixmacs --repl` subprocess tests
;;; -------------------------------------------------------------------------

(test-group "e2e-cli-repl-subprocess"
  (let* ((script-path (string-append %fibers-tmp-root "/repl-input.scm"))
         (input-text (string-append
                      "(use-modules (guixmacs kernel reactor))\n"
                      "(+ 20 22)\n"
                      ",d close-fd!\n"
                      ",a os-path->\n"
                      ",q\n")))
    (write-text-file script-path input-text)

    ;; 6a. Piped stdin
    (let* ((cmd (string-append "cat " (shell-quote script-path)
                               " | " (shell-quote %guixmacs-bin) " --repl"))
           (res (run-shell-capture cmd))
           (rc (car res))
           (out (cdr res)))
      (test-equal "piped --repl exit 0" 0 rc)
      (test-assert "piped --repl evals 42" (string-contains-sub? out "= 42"))
      (test-assert "piped --repl ,d close-fd!" (string-contains-sub? out "procedure close-fd!"))
      (test-assert "piped --repl ,a os-path->" (string-contains-sub? out "os-path->string")))

    ;; 6b. Redirected regular-file stdin (< file)
    (let* ((cmd (string-append (shell-quote %guixmacs-bin)
                               " --repl < " (shell-quote script-path)))
           (res (run-shell-capture cmd))
           (rc (car res))
           (out (cdr res)))
      (test-equal "file-redirected --repl exit 0" 0 rc)
      (test-assert "file-redirected --repl evals 42" (string-contains-sub? out "= 42"))
      (test-assert "file-redirected --repl ,d close-fd!"
                   (string-contains-sub? out "procedure close-fd!"))
      (test-assert "file-redirected --repl ,a os-path->"
                   (string-contains-sub? out "os-path->string")))))

;;; -------------------------------------------------------------------------
;;; Group 7: End-to-end `--daemon` + two `--connect` clients + SIGTERM
;;; -------------------------------------------------------------------------

(test-group "e2e-daemon-and-connect-subprocess"
  (let* ((sock-path (string-append %fibers-tmp-root "/e2e-daemon.sock"))
         (p-pair (pipe))
         (rport (car p-pair))
         (wport (cdr p-pair))
         (pid (primitive-fork)))
    (if (= pid 0)
        (begin
          (close-port rport)
          (dup2 (port->fdes wport) 1)
          (close-port wport)
          (execl %guixmacs-bin %guixmacs-bin "--daemon" "--socket" sock-path)
          (primitive-exit 127))
        (begin
          (close-port wport)
          (let ((ready-line (read-line rport)))
            (test-assert "daemon prints ready line"
                         (and (string? ready-line)
                              (string-contains-sub? ready-line "guixmacs daemon listening")))
            (test-assert "daemon socket exists" (file-exists? sock-path))

            ;; Client 1 sets shared state in daemon image
            (let* ((c1-cmd (string-append
                            "printf '(define shared-daemon-val 777)\\n,q\\n' | "
                            (shell-quote %guixmacs-bin)
                            " --connect --socket " (shell-quote sock-path)))
                   (c1-res (run-shell-capture c1-cmd)))
              (test-equal "connect client 1 exit 0" 0 (car c1-res)))

            ;; Client 2 reads shared state using positional socket path + ,di
            (let* ((c2-cmd (string-append
                            "printf '(+ shared-daemon-val 23)\\n,di\\n,q\\n' | "
                            (shell-quote %guixmacs-bin)
                            " --connect " (shell-quote sock-path)))
                   (c2-res (run-shell-capture c2-cmd)))
              (test-equal "connect client 2 exit 0" 0 (car c2-res))
              (test-assert "client 2 sees shared state 800"
                           (string-contains-sub? (cdr c2-res) "= 800"))
              (test-assert "client 2 ,di describes live image"
                           (string-contains-sub? (cdr c2-res) "guixmacs")))

            ;; SIGTERM clean shutdown & socket unlink
            (kill pid SIGTERM)
            (let ((wp (waitpid pid)))
              (test-equal "daemon exits 0 on SIGTERM" 0 (status:exit-val (cdr wp))))
            (close-port rport)
            (test-assert "daemon unlinks socket on SIGTERM"
                         (not (file-exists? sock-path))))))))

;;; --- Cleanup & Exit ---

(rm-rf-temp! %fibers-tmp-root)

(let ((runner (test-runner-current)))
  (let ((fails (+ (test-runner-fail-count runner)
                  (test-runner-xpass-count runner))))
    (test-end "guixmacs-repl")
    (exit (if (= fails 0) 0 1))))
