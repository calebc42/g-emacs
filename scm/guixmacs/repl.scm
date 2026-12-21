;;; guixmacs --- Fibers-safe Unix-socket S-exp RPC server, client & concurrent REPL
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs repl)
  #:use-module ((srfi srfi-1) #:select (every filter))
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 binary-ports)
  #:use-module (ice-9 control)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module (ice-9 threads)
  #:use-module ((guixmacs kernel raw) #:select (GM_SIGINT
                                                GM_SIGTERM
                                                GM_SIGHUP
                                                GM_EINVAL
                                                GM_ENOENT
                                                GM_EACCES
                                                GM_EBADF
                                                gm-kernel-version
                                                gm-kernel-abi-version))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs env)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs kernel reactor)
  #:use-module (guixmacs image)
  #:use-module (guixmacs inspect)
  #:use-module (guixmacs wire)
  ;; INV-B5: strictly lazy Fibers & suspendable-ports autoloads
  #:autoload (fibers) (run-fibers spawn-fiber)
  #:autoload (fibers scheduler) (current-scheduler yield-current-task)
  #:autoload (fibers channels) (make-channel
                                put-operation
                                get-operation)
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:autoload (fibers operations) (choice-operation
                                  wrap-operation
                                  perform-operation)
  #:autoload (ice-9 suspendable-ports) (install-suspendable-ports!
                                        current-read-waiter
                                        current-write-waiter)
  #:export (;; Default socket path resolution
            default-repl-socket-path
            ;; Client-side structured RPC error
            <rpc-error>
            make-rpc-error
            rpc-error?
            rpc-error-code
            rpc-error-message
            rpc-error-data
            format-rpc-error
            ;; Server lifecycle
            <repl-server>
            repl-server?
            repl-server-image
            repl-server-socket-path
            repl-server-running?
            repl-server-stopped-operation
            start-repl-server
            stop-repl-server!
            call-with-repl-server
            ;; Client lifecycle & RPC
            <repl-client>
            repl-client?
            repl-client-socket-path
            repl-client-open?
            repl-client-server-info
            repl-client-closed-operation
            repl-connect
            repl-client-close!
            call-with-repl-client
            repl-client-request
            repl-client-notify!
            repl-client-cancel!
            repl-client-ping
            repl-client-eval-region
            repl-client-eval-file-region
            repl-client-eval-list
            repl-client-set-module!
            repl-client-reload-module!
            repl-client-load-file!
            repl-client-describe
            repl-client-inspect-slot
            repl-client-apropos
            repl-client-find-source
            repl-client-shutdown!
            ;; Interactive CLI entry points
            run-interactive-repl
            run-repl-daemon
            run-repl-client))

;;; --- Constants & process-wide atomic flags ---

(define %repl-unix-path-max 107)
(define %repl-recv-chunk-size 16384)
(define %repl-sigpipe-ignored-box (make-atomic-box #f))
(define %repl-stdin-wb-tag (make-prompt-tag 'gm-repl-stdin-would-block))
(define %repl-io-wb-tag (make-prompt-tag 'gm-repl-io-would-block))

(define (repl-call-nonblocking-read thunk)
  (call-with-prompt %repl-io-wb-tag
    (lambda ()
      (parameterize ((current-read-waiter
                      (lambda (_p) (abort-to-prompt %repl-io-wb-tag 'would-block))))
        (thunk)))
    (lambda (_k _reason) 'would-block)))

(define (repl-call-nonblocking-write thunk)
  (call-with-prompt %repl-io-wb-tag
    (lambda ()
      (parameterize ((current-write-waiter
                      (lambda (_p) (abort-to-prompt %repl-io-wb-tag 'would-block))))
        (thunk)))
    (lambda (_k _reason) 'would-block)))

(define (repl-ignore-sigpipe!)
  (when (not (atomic-box-compare-and-swap! %repl-sigpipe-ignored-box #f #t))
    (false-if-exception (sigaction SIGPIPE SIG_IGN)))
  #t)

(define (repl-require-scheduler who)
  (let ((sched (current-scheduler)))
    (unless sched
      (raise-assertion-error who "must be called inside a Fibers scheduler"))
    sched))

(define (repl-exact-nonneg? x)
  (and (integer? x) (exact? x) (>= x 0)))

(define (repl-exact-pos? x)
  (and (integer? x) (exact? x) (> x 0)))

(define (repl-valid-module-segment? sym)
  (and (symbol? sym)
       (let ((s (symbol->string sym)))
         (and (> (string-length s) 0)
              (not (string=? s "."))
              (not (string=? s ".."))
              (not (string-index s #\/))
              (not (string-index s #\nul))))))

(define (repl-mod-name-list? x)
  (and (pair? x) (list? x) (every repl-valid-module-segment? x)))

(define (repl-resolve-session-module mod-name)
  (let ((m (resolve-module mod-name)))
    (when (and (null? (module-uses m))
               (not (equal? (module-name m) '(guile))))
      (module-use! m (resolve-interface '(guile))))
    m))

;;; --- Structured <rpc-error> ---

(define-record-type <rpc-error>
  (%make-rpc-error code message data)
  rpc-error?
  (code rpc-error-code)
  (message rpc-error-message)
  (data rpc-error-data))

(define* (make-rpc-error code message #:key (data #f))
  (unless (and (integer? code) (exact? code))
    (raise-assertion-error 'make-rpc-error
                           (format #f "code must be exact integer, got ~s" code)))
  (unless (string? message)
    (raise-assertion-error 'make-rpc-error
                           (format #f "message must be string, got ~s" message)))
  (%make-rpc-error code message data))

(define (format-rpc-error e)
  (unless (rpc-error? e)
    (raise-assertion-error 'format-rpc-error
                           (format #f "expected rpc-error, got ~s" e)))
  (format #f "RPC error ~a: ~a" (rpc-error-code e) (rpc-error-message e)))

(define (repl-format-any-error e)
  (cond
   ((rpc-error? e) (format-rpc-error e))
   ((wire-error? e) (format-wire-error e))
   ((kernel-error? e) (format-kernel-error e))
   ((utf8-error? e) (format-utf8-error e))
   ((eval-error? e) (format-eval-error e))
   (else (format #f "~a" e))))

;;; --- Default socket path resolution ---

(define (default-repl-socket-path)
  (let ((env-sock (getenv "GUIXMACS_SOCKET"))
        (xdg-dir (getenv "XDG_RUNTIME_DIR")))
    (cond
     ((and (string? env-sock) (> (string-length env-sock) 0))
      env-sock)
     ((and (string? xdg-dir)
           (> (string-length xdg-dir) 0)
           (char=? (string-ref xdg-dir 0) #\/))
      (string-append xdg-dir "/guixmacs/default.sock"))
     (else
      (format #f "/tmp/guixmacs-~a/default.sock" (getuid))))))

;;; --- EBP §5.6 hardened Unix socket filesystem hygiene ---

(define (repl-validate-socket-path who path)
  (cond
   ((not (string? path))
    (err (make-kernel-error who GM_EINVAL "socket path must be a string")))
   ((or (= (string-length path) 0) (string-index path #\nul))
    (err (make-kernel-error who GM_EINVAL "socket path is empty or contains NUL")))
   ((> (bytevector-length (string->utf8 path)) %repl-unix-path-max)
    (err (make-kernel-error who GM_EINVAL
                            (format #f "socket path exceeds ~a-byte AF_UNIX limit"
                                    %repl-unix-path-max))))
   (else (ok path))))

(define (repl-lstat-or-false path)
  (catch 'system-error
    (lambda () (lstat path))
    (lambda _args #f)))

(define (repl-dirname-string path)
  (let ((d (dirname path)))
    (if (string=? d "") "." d)))

(define (repl-ensure-safe-dir! who dir-path)
  (let ((st (repl-lstat-or-false dir-path)))
    (if (not st)
        (catch 'system-error
          (lambda ()
            (mkdir dir-path #o700)
            (chmod dir-path #o700)
            (repl-ensure-safe-dir! who dir-path))
          (lambda args
            (let ((eno (system-error-errno args)))
              (if (= eno EEXIST)
                  (repl-ensure-safe-dir! who dir-path)
                  (err (errno->kernel-error who eno))))))
        (cond
         ((not (eq? (stat:type st) 'directory))
          (err (make-kernel-error who GM_EACCES
                                  (format #f "socket parent ~s is not a real directory (type=~a)"
                                          dir-path (stat:type st)))))
         ((not (= (stat:uid st) (getuid)))
          (err (make-kernel-error who GM_EACCES
                                  (format #f "socket parent ~s is not owned by uid ~a"
                                          dir-path (getuid)))))
         ((not (= (logand (stat:perms st) #o077) 0))
          (catch 'system-error
            (lambda ()
              (chmod dir-path #o700)
              (let ((st2 (lstat dir-path)))
                (if (and (eq? (stat:type st2) 'directory)
                         (= (stat:uid st2) (getuid))
                         (= (logand (stat:perms st2) #o077) 0))
                    (ok dir-path)
                    (err (make-kernel-error who GM_EACCES
                                            (format #f "socket parent ~s permissions not 0700"
                                                    dir-path))))))
            (lambda args
              (err (errno->kernel-error who (system-error-errno args))))))
         (else (ok dir-path))))))

(define (repl-probe-live-socket who sock-path)
  ;; Returns (ok 'stale) if ECONNREFUSED, (err EADDRINUSE) if live, or (err ...).
  (let ((probe (catch 'system-error
                 (lambda ()
                   (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                 (lambda args
                   (cons 'err (errno->kernel-error who (system-error-errno args)))))))
    (if (and (pair? probe) (eq? (car probe) 'err))
        (err (cdr probe))
        (let ((res
               (catch 'system-error
                 (lambda ()
                   (connect probe AF_UNIX sock-path)
                   (err (make-kernel-error who EADDRINUSE
                                           (format #f "socket ~s already in use by live server"
                                                   sock-path))))
                 (lambda args
                   (let ((eno (system-error-errno args)))
                     (cond
                      ((= eno ECONNREFUSED) (ok 'stale))
                      ((or (= eno EINPROGRESS) (= eno EAGAIN) (= eno EWOULDBLOCK))
                       (err (make-kernel-error who EADDRINUSE
                                               (format #f "socket ~s already in use by live server"
                                                       sock-path))))
                      (else
                       (err (errno->kernel-error who eno)))))))))
          (false-if-exception ((@ (guile) close-port) probe))
          res))))

(define (repl-prepare-socket-path! who sock-path)
  (result-and-then
   (repl-validate-socket-path who sock-path)
   (lambda (_p)
     (result-and-then
      (repl-ensure-safe-dir! who (repl-dirname-string sock-path))
      (lambda (_d)
        (let ((st (repl-lstat-or-false sock-path)))
          (cond
           ((not st) (ok sock-path))
           ((not (eq? (stat:type st) 'socket))
            (err (make-kernel-error who GM_EINVAL
                                    (format #f "refusing to overwrite non-socket ~s (type=~a)"
                                            sock-path (stat:type st)))))
           ((not (= (stat:uid st) (getuid)))
            (err (make-kernel-error who GM_EACCES
                                    (format #f "refusing to touch socket ~s owned by uid ~a"
                                            sock-path (stat:uid st)))))
           (else
            (result-and-then
             (repl-probe-live-socket who sock-path)
             (lambda (_stale)
               (catch 'system-error
                 (lambda ()
                   (delete-file sock-path)
                   (ok sock-path))
                 (lambda args
                   (let ((eno (system-error-errno args)))
                     (if (= eno ENOENT)
                         (ok sock-path)
                         (err (errno->kernel-error who eno))))))))))))))))

(define (repl-verify-dial-socket who sock-path)
  (result-and-then
   (repl-validate-socket-path who sock-path)
   (lambda (_p)
     (let* ((dir-path (repl-dirname-string sock-path))
            (dst (repl-lstat-or-false dir-path)))
       (cond
        ((not dst)
         (err (make-kernel-error who GM_ENOENT
                                 (format #f "socket parent ~s does not exist" dir-path))))
        ((not (eq? (stat:type dst) 'directory))
         (err (make-kernel-error who GM_EACCES
                                 (format #f "socket parent ~s is not a real directory" dir-path))))
        ((not (= (stat:uid dst) (getuid)))
         (err (make-kernel-error who GM_EACCES
                                 (format #f "socket parent ~s is owned by another user" dir-path))))
        (else
         (let ((st (repl-lstat-or-false sock-path)))
           (cond
            ((not st)
             (err (make-kernel-error who GM_ENOENT
                                     (format #f "socket ~s does not exist" sock-path))))
            ((not (eq? (stat:type st) 'socket))
             (err (make-kernel-error who GM_EINVAL
                                     (format #f "path ~s is not a Unix domain socket" sock-path))))
            ((not (= (stat:uid st) (getuid)))
             (err (make-kernel-error who GM_EACCES
                                     (format #f "refusing to dial socket ~s owned by uid ~a"
                                             sock-path (stat:uid st)))))
            (else (ok sock-path))))))))))

(define (repl-safe-unlink-socket! sock-path bound-dev-ino)
  (let ((st (repl-lstat-or-false sock-path)))
    (when (and st
               (eq? (stat:type st) 'socket)
               (= (stat:uid st) (getuid))
               (equal? (cons (stat:dev st) (stat:ino st)) bound-dev-ino))
      (false-if-exception (delete-file sock-path))))
  #t)

;;; --- <repl-socket>: INV-F2 safe managed socket wrapper & CML ops ---

(define-record-type <repl-socket>
  (%make-repl-socket port mfd)
  repl-socket?
  (port repl-socket-port)
  (mfd repl-socket-mfd))

(define (repl-wrap-socket-port port)
  (let* ((fd (port->fdes port))
         (mfd (make-managed-fd
               fd
               #:before-close
               (lambda (_raw-fd)
                 (false-if-exception ((@ (guile) close-port) port))
                 -1))))
    (%make-repl-socket port mfd)))

(define (repl-socket-close! rsock)
  (managed-fd-close! (repl-socket-mfd rsock) 'repl-socket-close))

(define (repl-socket-accept-operation rsock)
  (let ((port (repl-socket-port rsock)))
    (make-managed-fd-operation
     (repl-socket-mfd rsock)
     'read
     'repl-accept
     (lambda (_fd)
       (repl-call-nonblocking-read
        (lambda ()
          (catch 'system-error
            (lambda ()
              (let ((res (accept port (logior SOCK_NONBLOCK SOCK_CLOEXEC))))
                (if res
                    (ok (car res))
                    'would-block)))
            (lambda args
              (let ((eno (system-error-errno args)))
                (if (or (= eno EAGAIN) (= eno EWOULDBLOCK) (= eno EINTR))
                    'would-block
                    (err (errno->kernel-error 'repl-accept eno))))))))))))

(define (repl-socket-recv-operation rsock bv)
  (let ((port (repl-socket-port rsock)))
    (make-managed-fd-operation
     (repl-socket-mfd rsock)
     'read
     'repl-recv
     (lambda (_fd)
       (repl-call-nonblocking-read
        (lambda ()
          (catch 'system-error
            (lambda ()
              (ok (recv! port bv)))
            (lambda args
              (let ((eno (system-error-errno args)))
                (if (or (= eno EAGAIN) (= eno EWOULDBLOCK) (= eno EINTR))
                    'would-block
                    (err (errno->kernel-error 'repl-recv eno))))))))))))

(define (repl-bv-slice bv start len)
  (let ((out (make-bytevector len 0)))
    (bytevector-copy! bv start out 0 len)
    out))

(define (repl-socket-send-chunk-operation rsock chunk)
  (let ((port (repl-socket-port rsock)))
    (make-managed-fd-operation
     (repl-socket-mfd rsock)
     'write
     'repl-send
     (lambda (_fd)
       (repl-call-nonblocking-write
        (lambda ()
          (catch 'system-error
            (lambda ()
              (let ((n (send port chunk)))
                (if (= n 0)
                    'would-block
                    (ok n))))
            (lambda args
              (let ((eno (system-error-errno args)))
                (if (or (= eno EAGAIN) (= eno EWOULDBLOCK) (= eno EINTR))
                    'would-block
                    (err (errno->kernel-error 'repl-send eno))))))))))))

(define (repl-socket-write-all! rsock bv stop-op)
  (let ((total (bytevector-length bv)))
    (let loop ((off 0))
      (if (>= off total)
          (ok #t)
          (let* ((chunk (if (= off 0)
                            bv
                            (repl-bv-slice bv off (- total off))))
                 (send-op (repl-socket-send-chunk-operation rsock chunk))
                 (res (if stop-op
                          (perform-operation (choice-operation send-op stop-op))
                          (perform-operation send-op))))
            (cond
             ((eq? res 'stopped)
              (err (make-kernel-error 'repl-send GM_EBADF "connection closed")))
             ((err? res) res)
             (else
              (loop (+ off (ok-value res))))))))))

;;; --- Wire serialization helpers for image/inspect records ---

(define (repl-object-ref->wire ref)
  `((id . ,(object-ref-id ref))
    (type . ,(object-ref-type ref))
    (repr . ,(object-ref-repr ref))))

(define (repl-stack-frame->wire frame)
  `((index . ,(stack-frame-index frame))
    (proc-name . ,(stack-frame-proc-name frame))
    (filename . ,(stack-frame-filename frame))
    (line . ,(stack-frame-line frame))
    (col . ,(stack-frame-col frame))
    (bindings . ,(map (lambda (pair)
                        (cons (car pair) (repl-object-ref->wire (cdr pair))))
                      (stack-frame-bindings frame)))))

(define %repl-max-wire-output-bytes 1048576)
(define %repl-wire-truncation-notice "\n...[output truncated]")

(define (repl-char-wire-bytes ch)
  ;; Conservative upper bound on UTF-8 bytes emitted by Guile `write` inside a string literal.
  (let ((cp (char->integer ch)))
    (cond
     ((or (= cp 34) (= cp 92)) 2)                    ; \" or \\
     ((and (>= cp 7) (<= cp 13)) 2)                  ; \a \b \t \n \v \f \r
     ((or (< cp 32) (= cp 127)) 6)                   ; \xNN;
     ((< cp #x80) 1)
     ((< cp #x800) 2)
     ((< cp #x10000) 3)
     (else 4))))

(define (repl-bound-wire-string s max-wire-bytes)
  (if (not (string? s))
      ""
      (let ((len (string-length s)))
        (let loop ((i 0) (used 0))
          (if (>= i len)
              s
              (let ((cb (repl-char-wire-bytes (string-ref s i))))
                (if (<= (+ used cb) max-wire-bytes)
                    (loop (+ i 1) (+ used cb))
                    (string-append (substring s 0 i) %repl-wire-truncation-notice))))))))

(define (repl-eval-outcome->wire outcome)
  `((values . ,(map repl-object-ref->wire (eval-outcome-value-refs outcome)))
    (forms-count . ,(eval-outcome-forms-count outcome))
    (stdout . ,(repl-bound-wire-string (eval-outcome-stdout outcome) %repl-max-wire-output-bytes))
    (stderr . ,(repl-bound-wire-string (eval-outcome-stderr outcome) %repl-max-wire-output-bytes))
    (warnings . ,(repl-bound-wire-string (eval-outcome-warnings outcome) %repl-max-wire-output-bytes))
    (module . ,(eval-outcome-module-name outcome))
    (elapsed-ns . ,(eval-outcome-elapsed-ns outcome))))

(define (repl-eval-error->response img id ev-err)
  (let ((kind (eval-error-kind ev-err)))
    (if (eq? kind 'interrupted)
        (make-rpc-response-err
         id
         RPC_ERR_CANCELLED
         "request-cancelled"
         #:data `((kind . interrupted)
                  (elapsed-ns . ,(eval-error-elapsed-ns ev-err))))
        (let* ((ref (image-register-object! img ev-err))
               (err-id (object-ref-id ref))
               (code (case kind
                       ((read-error) RPC_ERR_EVAL_READ)
                       ((compile-error) RPC_ERR_EVAL_COMPILE)
                       (else RPC_ERR_EVAL_RUNTIME))))
          (make-rpc-response-err
           id
           code
           (eval-error-message ev-err)
           #:data `((kind . ,kind)
                    (error-object-id . ,err-id)
                    (stdout . ,(repl-bound-wire-string (eval-error-stdout ev-err) %repl-max-wire-output-bytes))
                    (stderr . ,(repl-bound-wire-string (eval-error-stderr ev-err) %repl-max-wire-output-bytes))
                    (warnings . ,(repl-bound-wire-string (eval-error-warnings ev-err) %repl-max-wire-output-bytes))
                    (elapsed-ns . ,(eval-error-elapsed-ns ev-err))
                    (frames . ,(map repl-stack-frame->wire (eval-error-frames ev-err)))))))))

(define (repl-kernel-error->response id ke)
  (let* ((eno (kernel-error-errno ke))
         (code (cond
                ((= eno GM_ENOENT) RPC_ERR_NOT_FOUND)
                ((= eno GM_EINVAL) RPC_ERR_INVALID_PARAMS)
                (else RPC_ERR_INTERNAL))))
    (make-rpc-response-err id code (kernel-error-message ke)
                           #:data `((op . ,(kernel-error-op ke))
                                    (errno . ,eno)))))

(define (repl-safe-encode-response id envelope)
  (let ((encoded (encode-rpc-frame envelope)))
    (if (ok? encoded)
        (ok-value encoded)
        (let ((fallback (encode-rpc-frame
                         (make-rpc-response-err
                          id
                          RPC_ERR_INTERNAL
                          (format #f "failed to serialize response: ~a"
                                  (wire-error-message (err-error encoded)))))))
          (if (ok? fallback)
              (ok-value fallback)
              (ok-value
               (encode-rpc-frame
                (make-rpc-response-err id RPC_ERR_INTERNAL "internal serialization error"))))))))

;;; --- Server & per-connection session ---

(define-record-type <repl-server>
  (%make-repl-server image socket-path listen-sock bound-dev-ino
                     lock stop-cond stopped-cond running-box
                     sessions-box allow-shutdown?)
  repl-server?
  (image repl-server-image)
  (socket-path repl-server-socket-path)
  (listen-sock repl-server-listen-sock)
  (bound-dev-ino repl-server-bound-dev-ino)
  (lock repl-server-lock)
  (stop-cond repl-server-stop-cond)
  (stopped-cond repl-server-stopped-cond)
  (running-box repl-server-running-box)
  (sessions-box repl-server-sessions-box)
  (allow-shutdown? repl-server-allow-shutdown?))

(define-record-type <repl-session>
  (%make-repl-session server sock lock module-box active-evals
                      write-chan closed-box closed-cond)
  repl-session?
  (server repl-session-server)
  (sock repl-session-sock)
  (lock repl-session-lock)
  (module-box repl-session-module-box)
  (active-evals repl-session-active-evals)
  (write-chan repl-session-write-chan)
  (closed-box repl-session-closed-box)
  (closed-cond repl-session-closed-cond))

(define (repl-server-running? srv)
  (unless (repl-server? srv)
    (raise-assertion-error 'repl-server-running?
                           (format #f "expected repl-server, got ~s" srv)))
  (atomic-box-ref (repl-server-running-box srv)))

(define (repl-server-stopped-operation srv)
  (unless (repl-server? srv)
    (raise-assertion-error 'repl-server-stopped-operation
                           (format #f "expected repl-server, got ~s" srv)))
  (wait-operation (repl-server-stopped-cond srv)))

(define (repl-server-register-session! srv sess)
  (with-mutex (repl-server-lock srv)
    (atomic-box-set! (repl-server-sessions-box srv)
                     (cons sess (atomic-box-ref (repl-server-sessions-box srv))))))

(define (repl-server-unregister-session! srv sess)
  (with-mutex (repl-server-lock srv)
    (atomic-box-set! (repl-server-sessions-box srv)
                     (filter (lambda (s) (not (eq? s sess)))
                             (atomic-box-ref (repl-server-sessions-box srv))))))

(define (repl-session-close! sess)
  (when (not (atomic-box-compare-and-swap! (repl-session-closed-box sess) #f #t))
    (let ((handles
           (with-mutex (repl-session-lock sess)
             (let ((hs (hash-map->list (lambda (_k v) v)
                                       (repl-session-active-evals sess))))
               (hash-clear! (repl-session-active-evals sess))
               hs))))
      (for-each (lambda (h) (false-if-exception (eval-handle-interrupt! h)))
                handles))
    (repl-socket-close! (repl-session-sock sess))
    (signal-condition! (repl-session-closed-cond sess))
    (repl-server-unregister-session! (repl-session-server sess) sess))
  #t)

(define (repl-session-enqueue! sess item)
  (unless (atomic-box-ref (repl-session-closed-box sess))
    (perform-operation
     (choice-operation
      (put-operation (repl-session-write-chan sess) item)
      (wait-operation (repl-session-closed-cond sess)))))
  #t)

(define (repl-session-send-response! sess id envelope)
  (repl-session-enqueue! sess (cons 'frame (repl-safe-encode-response id envelope))))

(define (repl-session-run-writer! sess)
  (let ((sock (repl-session-sock sess))
        (ch (repl-session-write-chan sess))
        (stop-op (wrap-operation (wait-operation (repl-session-closed-cond sess))
                                 (lambda () 'stopped))))
    (let loop ()
      (let ((item (perform-operation (choice-operation (get-operation ch) stop-op))))
        (cond
         ((eq? item 'stopped) #t)
         ((eq? (car item) 'frame)
          (let ((wres (repl-socket-write-all! sock (cdr item) stop-op)))
            (if (err? wres)
                (repl-session-close! sess)
                (loop))))
         ((eq? (car item) 'flush-and-close)
          (repl-socket-write-all! sock (cdr item) stop-op)
          (repl-session-close! sess))
         ((eq? (car item) 'frame-then-thunk)
          (let ((bv (cadr item))
                (thunk (cddr item)))
            (let ((wres (repl-socket-write-all! sock bv stop-op)))
              (false-if-exception (thunk))
              (if (err? wres)
                  (repl-session-close! sess)
                  (loop)))))
         (else (loop)))))))

;;; --- Server RPC method handlers ---

(define (repl-handle-eval-region! sess id params)
  (let* ((srv (repl-session-server sess))
         (img (repl-server-image srv))
         (code (assq-ref params 'code))
         (mod-param (assq-ref params 'module))
         (mod (or mod-param (atomic-box-ref (repl-session-module-box sess))))
         (filename (or (assq-ref params 'filename) "repl"))
         (line (or (assq-ref params 'line) 0))
         (col (or (assq-ref params 'col) 0))
         (cap-pair (assq 'capture-output? params))
         (capture? (if cap-pair (cdr cap-pair) #t)))
    (cond
     ((not (string? code))
      (repl-session-send-response!
       sess id
       (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region requires string param 'code")))
     ((not (repl-mod-name-list? mod))
      (repl-session-send-response!
       sess id
       (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region 'module must be symbol list")))
     ((or (not (string? filename)) (string-index filename #\nul))
      (repl-session-send-response!
       sess id
       (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region 'filename must be NUL-free string")))
     ((not (and (repl-exact-nonneg? line) (repl-exact-nonneg? col)))
      (repl-session-send-response!
       sess id
       (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region 'line and 'col must be non-negative integers")))
     ((not (boolean? capture?))
      (repl-session-send-response!
       sess id
       (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region 'capture-output? must be boolean")))
     (else
      ;; Launch async eval & register handle inline in reader fiber to eliminate
      ;; any race with pipelined rpc/cancel for the same request ID.
      (let ((handle (image-eval-async img code
                                      #:module mod
                                      #:filename filename
                                      #:line line
                                      #:col col
                                      #:capture-output? capture?)))
        (with-mutex (repl-session-lock sess)
          (hash-set! (repl-session-active-evals sess) id handle))
        (spawn-fiber
         (lambda ()
           (let ((res (eval-handle-await handle)))
             (with-mutex (repl-session-lock sess)
               (hash-remove! (repl-session-active-evals sess) id))
             (repl-session-send-response!
              sess id
              (if (ok? res)
                  (make-rpc-response-ok id (repl-eval-outcome->wire (ok-value res)))
                  (repl-eval-error->response img id (err-error res))))))))))))

(define (repl-handle-eval-file-region! sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (path (assq-ref params 'path))
         (start-line (assq-ref params 'start-line))
         (end-line (assq-ref params 'end-line))
         (mod-param (assq-ref params 'module))
         (mod (or mod-param (atomic-box-ref (repl-session-module-box sess))))
         (cap-pair (assq 'capture-output? params))
         (capture? (if cap-pair (cdr cap-pair) #t)))
    (cond
     ((or (not (string? path)) (string-index path #\nul))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/file-region requires NUL-free string 'path"))
     ((not (and (repl-exact-pos? start-line) (repl-exact-pos? end-line) (>= end-line start-line)))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/file-region requires 1-based start-line <= end-line"))
     ((not (repl-mod-name-list? mod))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/file-region 'module must be symbol list"))
     ((not (boolean? capture?))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/file-region 'capture-output? must be boolean"))
     (else
      (let ((res (image-eval-file-region img path start-line end-line
                                         #:module mod
                                         #:capture-output? capture?)))
        (cond
         ((ok? res)
          (make-rpc-response-ok id (repl-eval-outcome->wire (ok-value res))))
         ((eval-error? (err-error res))
          (repl-eval-error->response img id (err-error res)))
         ((kernel-error? (err-error res))
          (repl-kernel-error->response id (err-error res)))
         (else
          (make-rpc-response-err id RPC_ERR_EVAL_READ
                                 (repl-format-any-error (err-error res))))))))))

(define (repl-handle-file-load! sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (path (assq-ref params 'path))
         (mod (assq-ref params 'module))
         (cap-pair (assq 'capture-output? params))
         (capture? (if cap-pair (cdr cap-pair) #t)))
    (cond
     ((or (not (string? path)) (string-index path #\nul))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "file/load requires NUL-free string 'path"))
     ((and mod (not (repl-mod-name-list? mod)))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "file/load 'module must be #f or symbol list"))
     ((not (boolean? capture?))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "file/load 'capture-output? must be boolean"))
     (else
      (let ((res (image-load-file img path #:module mod #:capture-output? capture?)))
        (cond
         ((ok? res)
          (make-rpc-response-ok id (repl-eval-outcome->wire (ok-value res))))
         ((eval-error? (err-error res))
          (repl-eval-error->response img id (err-error res)))
         ((kernel-error? (err-error res))
          (repl-kernel-error->response id (err-error res)))
         (else
          (make-rpc-response-err id RPC_ERR_EVAL_READ
                                 (repl-format-any-error (err-error res))))))))))

(define (repl-handle-module-reload! sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (mod (assq-ref params 'module))
         (cap-pair (assq 'capture-output? params))
         (capture? (if cap-pair (cdr cap-pair) #t)))
    (cond
     ((not (repl-mod-name-list? mod))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "module/reload requires symbol list 'module"))
     ((not (boolean? capture?))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "module/reload 'capture-output? must be boolean"))
     (else
      (let ((res (image-reload-module! img mod #:capture-output? capture?)))
        (cond
         ((ok? res)
          (let ((rep (ok-value res)))
            (make-rpc-response-ok
             id
             `((module . ,(reload-report-module-name rep))
               (path . ,(os-path->display-string (reload-report-path rep)))
               (forms-count . ,(reload-report-forms-count rep))
               (previous-exports . ,(reload-report-previous-exports rep))
               (current-exports . ,(reload-report-current-exports rep))
               (added-exports . ,(reload-report-added-exports rep))
               (removed-exports . ,(reload-report-removed-exports rep))
               (warnings . ,(repl-bound-wire-string (reload-report-warnings rep) %repl-max-wire-output-bytes))
               (elapsed-ns . ,(reload-report-elapsed-ns rep))))))
         ((eval-error? (err-error res))
          (let* ((ev-err (err-error res))
                 (ref (image-register-object! img ev-err)))
            (make-rpc-response-err
             id
             RPC_ERR_RELOAD_FAILED
             (eval-error-message ev-err)
             #:data `((kind . ,(eval-error-kind ev-err))
                      (error-object-id . ,(object-ref-id ref))
                      (frames . ,(map repl-stack-frame->wire (eval-error-frames ev-err)))))))
         ((kernel-error? (err-error res))
          (let ((ke (err-error res)))
            (if (= (kernel-error-errno ke) GM_ENOENT)
                (make-rpc-response-err id RPC_ERR_NOT_FOUND (kernel-error-message ke))
                (make-rpc-response-err id RPC_ERR_RELOAD_FAILED (kernel-error-message ke)))))
         (else
          (make-rpc-response-err id RPC_ERR_RELOAD_FAILED
                                 (repl-format-any-error (err-error res))))))))))

(define (repl-handle-inspect-describe sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (target (assq-ref params 'target))
         (obj-id (assq-ref params 'object-id))
         (sym (assq-ref params 'symbol))
         (mod (assq-ref params 'module))
         (sess-mod (atomic-box-ref (repl-session-module-box sess))))
    (cond
     ((eq? target 'image)
      (let ((desc (describe-image img)))
        (make-rpc-response-ok id `((description . ,(description->wire desc))
                                   (text . ,(format-description desc))))))
     (obj-id
      (if (not (repl-exact-pos? obj-id))
          (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "object-id must be positive integer")
          (let ((res (describe-object img obj-id)))
            (if (ok? res)
                (let ((desc (ok-value res)))
                  (make-rpc-response-ok id `((description . ,(description->wire desc))
                                             (text . ,(format-description desc)))))
                (repl-kernel-error->response id (err-error res))))))
     (sym
      (let ((ctx-mod (or mod sess-mod)))
        (cond
         ((not (symbol? sym))
          (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "'symbol must be a symbol"))
         ((not (repl-mod-name-list? ctx-mod))
          (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "'module must be a symbol list"))
         (else
          (let ((res (describe-symbol img sym #:module ctx-mod)))
            (if (ok? res)
                (let ((desc (ok-value res)))
                  (make-rpc-response-ok id `((description . ,(description->wire desc))
                                             (text . ,(format-description desc)))))
                (repl-kernel-error->response id (err-error res))))))))
     (mod
      (if (not (repl-mod-name-list? mod))
          (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "'module must be a symbol list")
          (let ((res (describe-module img mod)))
            (if (ok? res)
                (let ((desc (ok-value res)))
                  (make-rpc-response-ok id `((description . ,(description->wire desc))
                                             (text . ,(format-description desc)))))
                (repl-kernel-error->response id (err-error res))))))
     (else
      (make-rpc-response-err
       id RPC_ERR_INVALID_PARAMS
       "inspect/describe requires one of 'target=image, 'object-id, 'symbol, or 'module")))))

(define (repl-valid-slot-key? k)
  (or (symbol? k) (string? k) (repl-exact-nonneg? k)))

(define (repl-handle-inspect-slot sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (obj-id (assq-ref params 'object-id))
         (path-pair (assq 'path params))
         (key-pair (assq 'key params)))
    (cond
     ((not (repl-exact-pos? obj-id))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/slot requires positive integer 'object-id"))
     (path-pair
      (let ((path (cdr path-pair)))
        (if (not (and (list? path) (every repl-valid-slot-key? path)))
            (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/slot 'path must be list of slot keys")
            (let ((res (inspect-path img obj-id path)))
              (if (ok? res)
                  (let ((desc (ok-value res)))
                    (make-rpc-response-ok id `((description . ,(description->wire desc))
                                               (text . ,(format-description desc)))))
                  (repl-kernel-error->response id (err-error res)))))))
     (key-pair
      (let ((key (cdr key-pair)))
        (if (not (repl-valid-slot-key? key))
            (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/slot 'key must be symbol, string, or non-negative integer")
            (let ((res (inspect-slot img obj-id key)))
              (if (ok? res)
                  (let ((desc (ok-value res)))
                    (make-rpc-response-ok id `((description . ,(description->wire desc))
                                               (text . ,(format-description desc)))))
                  (repl-kernel-error->response id (err-error res)))))))
     (else
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/slot requires 'key or 'path")))))

(define (repl-handle-inspect-apropos sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (pattern (assq-ref params 'pattern))
         (mod (assq-ref params 'module))
         (exp-pair (assq 'exported-only? params))
         (exported-only? (if exp-pair (cdr exp-pair) #f))
         (doc-pair (assq 'include-docs? params))
         (include-docs? (if doc-pair (cdr doc-pair) #t))
         (lim-pair (assq 'limit params))
         (limit (if lim-pair (cdr lim-pair) 50)))
    (cond
     ((not (string? pattern))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/apropos requires string 'pattern"))
     ((and mod (not (repl-mod-name-list? mod)))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/apropos 'module must be #f or symbol list"))
     ((not (and (boolean? exported-only?) (boolean? include-docs?)))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/apropos boolean flags invalid"))
     ((not (repl-exact-nonneg? limit))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/apropos 'limit must be non-negative integer"))
     (else
      (let ((hits (apropos img pattern
                           #:module mod
                           #:exported-only? exported-only?
                           #:include-docs? include-docs?
                           #:limit limit)))
        (make-rpc-response-ok
         id
         `((hits . ,(map apropos-hit->wire hits))
           (text . ,(format-apropos-hits hits))
           (count . ,(length hits)))))))))

(define (repl-handle-inspect-source sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (obj-id (assq-ref params 'object-id))
         (sym (assq-ref params 'symbol))
         (mod (assq-ref params 'module))
         (ctx-mod (or (assq-ref params 'context-module)
                      (and sym mod)
                      (atomic-box-ref (repl-session-module-box sess))))
         (excerpt? (and (assq-ref params 'excerpt?) #t))
         (before (or (assq-ref params 'before) 2))
         (after (or (assq-ref params 'after) 8)))
    (cond
     ((not (and (repl-exact-nonneg? before) (repl-exact-nonneg? after)))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/source 'before and 'after must be non-negative integers"))
     ((not (repl-mod-name-list? ctx-mod))
      (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "inspect/source context module must be symbol list"))
     (else
      (let ((target-res
             (cond
              (obj-id
               (if (repl-exact-pos? obj-id)
                   (find-source img obj-id #:module ctx-mod)
                   (err (make-kernel-error 'inspect/source GM_EINVAL "object-id must be positive integer"))))
              (sym
               (if (symbol? sym)
                   (find-source img sym #:module ctx-mod)
                   (err (make-kernel-error 'inspect/source GM_EINVAL "symbol must be a symbol"))))
              (mod
               (if (repl-mod-name-list? mod)
                   (find-source img mod #:module ctx-mod)
                   (err (make-kernel-error 'inspect/source GM_EINVAL "module must be a symbol list"))))
              (else
               (err (make-kernel-error 'inspect/source GM_EINVAL
                                       "inspect/source requires 'symbol, 'object-id, or 'module"))))))
        (if (err? target-res)
            (repl-kernel-error->response id (err-error target-res))
            (let* ((loc (ok-value target-res))
                   (ex-lines (and excerpt?
                                  (let ((ex-res (source-loc-excerpt loc #:before before #:after after)))
                                    (and (ok? ex-res) (ok-value ex-res))))))
              (make-rpc-response-ok
               id
               `((source . ,(source-loc->wire loc))
                 (text . ,(format-source-loc loc))
                 (excerpt . ,ex-lines))))))))))

(define (repl-dispatch-request! sess id method params)
  (let* ((srv (repl-session-server sess))
         (img (repl-server-image srv)))
    (case method
      ((session/hello)
       (repl-session-send-response!
        sess id
        (make-rpc-response-ok
         id
         `((protocol-version . ,%wire-protocol-version)
           (guixmacs-version . ,(gm-kernel-version))
           (guile-version . ,(effective-version))
           (gc-backend . ,(gc-backend))
           (kernel-abi . ,(gm-kernel-abi-version))
           (module . ,(atomic-box-ref (repl-session-module-box sess)))
           (capabilities . (session/hello eval/region eval/file-region eval/list
                            module/set module/reload file/load
                            inspect/describe inspect/slot inspect/apropos inspect/source
                            rpc/ping rpc/cancel rpc/shutdown))))))
      ((rpc/ping)
       (repl-session-send-response!
        sess id
        (make-rpc-response-ok
         id
         `((pong . #t)
           (uptime-ns . ,(live-image-uptime-ns img))
           (nonce . ,(assq-ref params 'nonce))))))
      ((rpc/shutdown)
       (if (not (repl-server-allow-shutdown? srv))
           (repl-session-send-response!
            sess id
            (make-rpc-response-err id RPC_ERR_METHOD_NOT_FOUND "rpc/shutdown disabled"))
           (let ((bv (repl-safe-encode-response
                      id (make-rpc-response-ok id '((shutting-down . #t))))))
             (repl-session-enqueue!
              sess
              (cons 'frame-then-thunk
                    (cons bv (lambda () (stop-repl-server! srv))))))))
      ((module/set)
       (let ((mod-name (assq-ref params 'module)))
         (if (not (repl-mod-name-list? mod-name))
             (repl-session-send-response!
              sess id
              (make-rpc-response-err id RPC_ERR_INVALID_PARAMS
                                     "module/set requires non-empty symbol list 'module"))
             (let ((res
                    (with-exception-handler
                      (lambda (ex)
                        (err (if (exception-with-message? ex)
                                 (exception-message ex)
                                 (format #f "~s" ex))))
                      (lambda ()
                        (let ((m (repl-resolve-session-module mod-name)))
                          (atomic-box-set! (repl-session-module-box sess) (module-name m))
                          (ok (module-name m))))
                      #:unwind? #t)))
               (repl-session-send-response!
                sess id
                (if (ok? res)
                    (make-rpc-response-ok id `((module . ,(ok-value res))))
                    (make-rpc-response-err id RPC_ERR_NOT_FOUND (err-error res))))))))
      ((eval/region)
       (repl-handle-eval-region! sess id params))
      ((eval/list)
       (repl-session-send-response!
        sess id
        (make-rpc-response-ok
         id
         `((evals . ,(map (lambda (h)
                            `((id . ,(eval-handle-id h))
                              (module . ,(eval-handle-module-name h))
                              (filename . ,(eval-handle-filename h))
                              (line . ,(eval-handle-line h))
                              (started-ns . ,(eval-handle-started-ns h))
                              (done? . ,(eval-handle-done? h))
                              (interrupted? . ,(eval-handle-interrupted? h))))
                          (image-active-evals img)))))))
      ((eval/file-region file/load module/reload
        inspect/describe inspect/slot inspect/apropos inspect/source)
       (spawn-fiber
        (lambda ()
          (let ((reply
                 (with-exception-handler
                   (lambda (ex)
                     (make-rpc-response-err
                      id RPC_ERR_INTERNAL
                      (if (exception-with-message? ex)
                          (exception-message ex)
                          (format #f "internal error: ~s" ex))))
                   (lambda ()
                     (case method
                       ((eval/file-region) (repl-handle-eval-file-region! sess id params))
                       ((file/load) (repl-handle-file-load! sess id params))
                       ((module/reload) (repl-handle-module-reload! sess id params))
                       ((inspect/describe) (repl-handle-inspect-describe sess id params))
                       ((inspect/slot) (repl-handle-inspect-slot sess id params))
                       ((inspect/apropos) (repl-handle-inspect-apropos sess id params))
                       ((inspect/source) (repl-handle-inspect-source sess id params))))
                   #:unwind? #t)))
            (repl-session-send-response! sess id reply)))))
      (else
       (repl-session-send-response!
        sess id
        (make-rpc-response-err id RPC_ERR_METHOD_NOT_FOUND
                               (format #f "unknown RPC method: ~a" method)))))))

(define (repl-dispatch-notification! sess method params)
  (case method
    ((rpc/cancel)
     (let* ((req-id (assq-ref params 'id))
            (eval-id (assq-ref params 'eval-id))
            (img (repl-server-image (repl-session-server sess))))
       (cond
        ((and req-id (valid-rpc-id? req-id))
         (let ((h (with-mutex (repl-session-lock sess)
                    (hash-ref (repl-session-active-evals sess) req-id #f))))
           (when h
             (eval-handle-interrupt! h))))
        ((and eval-id (repl-exact-pos? eval-id))
         (let ((h (image-lookup-eval img eval-id)))
           (when h
             (eval-handle-interrupt! h)))))))
    (else #f)))

(define (repl-session-run-reader! sess)
  (let ((sock (repl-session-sock sess))
        (dec (make-frame-decoder))
        (buf (make-bytevector %repl-recv-chunk-size 0))
        (stop-op (wrap-operation (wait-operation (repl-session-closed-cond sess))
                                 (lambda () 'stopped))))
    (let recv-loop ()
      (let ((r (perform-operation
                (choice-operation (repl-socket-recv-operation sock buf) stop-op))))
        (cond
         ((eq? r 'stopped) #t)
         ((err? r) (repl-session-close! sess))
         ((= (ok-value r) 0)
          (frame-decoder-finish! dec)
          (repl-session-close! sess))
         (else
          (frame-decoder-feed! dec buf 0 (ok-value r))
          (let drain ()
            (let ((fres (frame-decoder-next! dec)))
              (cond
               ((err? fres)
                (let ((we (err-error fres)))
                  (if (eq? (wire-error-kind we) 'frame-too-large)
                      (let ((notice (encode-rpc-frame
                                     (make-rpc-log-error RPC_ERR_FRAME_TOO_LARGE
                                                         (wire-error-message we)))))
                        (if (ok? notice)
                            (repl-session-enqueue! sess (cons 'flush-and-close (ok-value notice)))
                            (repl-session-close! sess)))
                      (repl-session-close! sess))))
               ((not (ok-value fres))
                (recv-loop))
               (else
                (let ((mres (decode-rpc-message (ok-value fres))))
                  (cond
                   ((err? mres)
                    (let ((we (err-error mres)))
                      (repl-session-send-response!
                       sess #f
                       (make-rpc-response-err #f (wire-error-code we) (wire-error-message we)))))
                   ((wire-unknown? (ok-value mres))
                    #f)
                   (else
                    (let* ((msg (ok-value mres))
                           (tag (car msg))
                           (fields (cdr msg)))
                      (case tag
                        ((request)
                         (repl-dispatch-request!
                          sess
                          (assq-ref fields 'id)
                          (assq-ref fields 'method)
                          (assq-ref fields 'params)))
                        ((notification)
                         (repl-dispatch-notification!
                          sess
                          (assq-ref fields 'method)
                          (assq-ref fields 'params)))
                        (else #f))))))
                (drain)))))))))))

(define (repl-server-accept-client! srv client-port)
  (let* ((rsock (repl-wrap-socket-port client-port))
         (sess (%make-repl-session srv
                                   rsock
                                   (make-mutex)
                                   (make-atomic-box '(guile-user))
                                   (make-hash-table 16)
                                   (make-channel)
                                   (make-atomic-box #f)
                                   (make-condition))))
    (repl-server-register-session! srv sess)
    (spawn-fiber (lambda () (repl-session-run-writer! sess)))
    (spawn-fiber (lambda () (repl-session-run-reader! sess)))
    sess))

(define (repl-server-run-accept-loop! srv)
  (let ((listen-sock (repl-server-listen-sock srv))
        (stop-op (wrap-operation (wait-operation (repl-server-stop-cond srv))
                                 (lambda () 'stopped))))
    (let loop ()
      (let ((res (perform-operation
                  (choice-operation (repl-socket-accept-operation listen-sock) stop-op))))
        (cond
         ((eq? res 'stopped) #t)
         ((ok? res)
          (repl-server-accept-client! srv (ok-value res))
          (loop))
         (else #t))))
    ;; Teardown: close all active client sessions, close listener, unlink socket.
    (let ((sessions (with-mutex (repl-server-lock srv)
                      (let ((cur (atomic-box-ref (repl-server-sessions-box srv))))
                        (atomic-box-set! (repl-server-sessions-box srv) '())
                        cur))))
      (for-each repl-session-close! sessions))
    (repl-socket-close! listen-sock)
    (repl-safe-unlink-socket! (repl-server-socket-path srv)
                              (repl-server-bound-dev-ino srv))
    (atomic-box-set! (repl-server-running-box srv) #f)
    (signal-condition! (repl-server-stopped-cond srv))))

(define* (start-repl-server #:key
                            (image #f)
                            (socket-path #f)
                            (allow-shutdown? #t))
  (repl-require-scheduler 'start-repl-server)
  (repl-ignore-sigpipe!)
  (when (and image (not (live-image? image)))
    (raise-assertion-error 'start-repl-server
                           (format #f "expected live-image or #f, got ~s" image)))
  (unless (boolean? allow-shutdown?)
    (raise-assertion-error 'start-repl-server
                           (format #f "allow-shutdown? must be boolean, got ~s" allow-shutdown?)))
  (let ((img (or image (make-live-image)))
        (path (or socket-path (default-repl-socket-path))))
    (result-and-then
     (repl-prepare-socket-path! 'start-repl-server path)
     (lambda (_ready)
       (let ((bound-res
              (catch 'system-error
                (lambda ()
                  (let ((sock (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0)))
                    (with-exception-handler
                      (lambda (ex)
                        (false-if-exception ((@ (guile) close-port) sock))
                        (raise-exception ex))
                      (lambda ()
                        (bind sock AF_UNIX path)
                        (chmod path #o600)
                        (listen sock 64)
                        (let ((st (lstat path)))
                          (ok (cons sock (cons (stat:dev st) (stat:ino st))))))
                      #:unwind? #t)))
                (lambda args
                  (err (errno->kernel-error 'start-repl-server (system-error-errno args)))))))
         (result-map
          (lambda (pair)
            (let* ((sock (car pair))
                   (dev-ino (cdr pair))
                   (rsock (repl-wrap-socket-port sock))
                   (srv (%make-repl-server img
                                           path
                                           rsock
                                           dev-ino
                                           (make-mutex)
                                           (make-condition)
                                           (make-condition)
                                           (make-atomic-box #t)
                                           (make-atomic-box '())
                                           allow-shutdown?)))
              (spawn-fiber (lambda () (repl-server-run-accept-loop! srv)))
              srv))
          bound-res))))))

(define (stop-repl-server! srv)
  (unless (repl-server? srv)
    (raise-assertion-error 'stop-repl-server!
                           (format #f "expected repl-server, got ~s" srv)))
  (signal-condition! (repl-server-stop-cond srv))
  (ok #t))

(define* (call-with-repl-server proc #:key (image #f) (socket-path #f) (allow-shutdown? #t))
  (unless (procedure? proc)
    (raise-assertion-error 'call-with-repl-server
                           (format #f "expected procedure, got ~s" proc)))
  (let ((start-res (start-repl-server #:image image
                                      #:socket-path socket-path
                                      #:allow-shutdown? allow-shutdown?)))
    (if (err? start-res)
        start-res
        (let ((srv (ok-value start-res))
              (stopped? #f))
          (define (cleanup!)
            (unless stopped?
              (set! stopped? #t)
              (stop-repl-server! srv)
              (perform-operation (repl-server-stopped-operation srv))))
          (let ((res (with-exception-handler
                       (lambda (ex)
                         (cleanup!)
                         (raise-exception ex))
                       (lambda () (proc srv))
                       #:unwind? #t)))
            (cleanup!)
            res)))))

;;; --- <repl-client>: Fibers-safe S-exp RPC client with single-conclusion teardown ---

(define-record-type <repl-client>
  (%make-repl-client socket-path sock lock pending next-id-box write-chan
                     closed-box closed-cond server-info-box)
  repl-client?
  (socket-path repl-client-socket-path)
  (sock repl-client-sock)
  (lock repl-client-lock)
  (pending repl-client-pending)
  (next-id-box repl-client-next-id-box)
  (write-chan repl-client-write-chan)
  (closed-box repl-client-closed-box)
  (closed-cond repl-client-closed-cond)
  (server-info-box repl-client-server-info-box))

(define (repl-assert-client who c)
  (unless (repl-client? c)
    (raise-assertion-error who (format #f "expected repl-client, got ~s" c))))

(define (repl-client-open? c)
  (repl-assert-client 'repl-client-open? c)
  (not (atomic-box-ref (repl-client-closed-box c))))

(define (repl-client-server-info c)
  (repl-assert-client 'repl-client-server-info c)
  (atomic-box-ref (repl-client-server-info-box c)))

(define (repl-client-closed-operation c)
  (repl-assert-client 'repl-client-closed-operation c)
  (wait-operation (repl-client-closed-cond c)))

(define (repl-client-conclude! c reason)
  (when (not (atomic-box-compare-and-swap! (repl-client-closed-box c) #f reason))
    (let ((waiters
           (with-mutex (repl-client-lock c)
             (let ((ws (hash-map->list (lambda (_k v) v) (repl-client-pending c))))
               (hash-clear! (repl-client-pending c))
               ws))))
      (for-each
       (lambda (cell)
         (atomic-box-compare-and-swap! (car cell) #f (err reason))
         (signal-condition! (cdr cell)))
       waiters))
    (repl-socket-close! (repl-client-sock c))
    (signal-condition! (repl-client-closed-cond c)))
  #t)

(define (repl-client-close! c)
  (repl-assert-client 'repl-client-close! c)
  (repl-client-conclude! c (make-kernel-error 'repl-client-close GM_EBADF "client closed"))
  (ok #t))

(define (repl-client-run-writer! c)
  (let ((sock (repl-client-sock c))
        (ch (repl-client-write-chan c))
        (stop-op (wrap-operation (wait-operation (repl-client-closed-cond c))
                                 (lambda () 'stopped))))
    (let loop ()
      (let ((bv (perform-operation (choice-operation (get-operation ch) stop-op))))
        (unless (eq? bv 'stopped)
          (let ((wres (repl-socket-write-all! sock bv stop-op)))
            (if (err? wres)
                (repl-client-conclude! c (err-error wres))
                (loop))))))))

(define (repl-client-deliver-reply! c id result)
  (let ((cell (with-mutex (repl-client-lock c)
                (let ((found (hash-ref (repl-client-pending c) id #f)))
                  (when found
                    (hash-remove! (repl-client-pending c) id))
                  found))))
    (when cell
      (atomic-box-compare-and-swap! (car cell) #f result)
      (signal-condition! (cdr cell)))))

(define (repl-client-run-reader! c)
  (let ((sock (repl-client-sock c))
        (dec (make-frame-decoder))
        (buf (make-bytevector %repl-recv-chunk-size 0))
        (stop-op (wrap-operation (wait-operation (repl-client-closed-cond c))
                                 (lambda () 'stopped))))
    (let recv-loop ()
      (let ((r (perform-operation
                (choice-operation (repl-socket-recv-operation sock buf) stop-op))))
        (cond
         ((eq? r 'stopped) #t)
         ((err? r) (repl-client-conclude! c (err-error r)))
         ((= (ok-value r) 0)
          (let ((fin (frame-decoder-finish! dec)))
            (repl-client-conclude!
             c (if (err? fin)
                   (err-error fin)
                   (make-kernel-error 'repl-recv ECONNRESET "server closed connection")))))
         (else
          (frame-decoder-feed! dec buf 0 (ok-value r))
          (let drain ()
            (let ((fres (frame-decoder-next! dec)))
              (cond
               ((err? fres)
                (repl-client-conclude! c (err-error fres)))
               ((not (ok-value fres))
                (recv-loop))
               (else
                (let ((mres (decode-rpc-message (ok-value fres))))
                  (when (and (ok? mres) (not (wire-unknown? (ok-value mres))))
                    (let* ((msg (ok-value mres))
                           (tag (car msg))
                           (fields (cdr msg)))
                      (case tag
                        ((response-ok)
                         (repl-client-deliver-reply!
                          c (assq-ref fields 'id)
                          (ok (assq-ref fields 'result))))
                        ((response-err)
                         (let ((rid (assq-ref fields 'id))
                               (rpc-err (make-rpc-error (assq-ref fields 'code)
                                                        (assq-ref fields 'message)
                                                        #:data (assq-ref fields 'data))))
                           (when rid
                             (repl-client-deliver-reply! c rid (err rpc-err)))))
                        (else #f)))))
                (drain)))))))))))

(define (repl-client-next-id! c)
  (let ((box (repl-client-next-id-box c)))
    (let loop ()
      (let* ((cur (atomic-box-ref box))
             (nxt (+ cur 1)))
        (if (= (atomic-box-compare-and-swap! box cur nxt) cur)
            nxt
            (loop))))))

(define (repl-client-enqueue-frame! c frame-bv)
  (let ((closed (atomic-box-ref (repl-client-closed-box c))))
    (if closed
        (err closed)
        (let ((r (perform-operation
                  (choice-operation
                   (wrap-operation (put-operation (repl-client-write-chan c) frame-bv)
                                   (lambda () 'sent))
                   (wrap-operation (wait-operation (repl-client-closed-cond c))
                                   (lambda () 'closed))))))
          (if (eq? r 'sent)
              (ok #t)
              (err (or (atomic-box-ref (repl-client-closed-box c))
                       (make-kernel-error 'repl-send GM_EBADF "client closed"))))))))

(define* (repl-client-notify! c method #:optional (params '()))
  (repl-assert-client 'repl-client-notify! c)
  (repl-require-scheduler 'repl-client-notify!)
  (result-and-then
   (encode-rpc-frame (make-rpc-notification method params))
   (lambda (bv) (repl-client-enqueue-frame! c bv))))

(define (repl-client-cancel! c id)
  (repl-assert-client 'repl-client-cancel! c)
  (repl-client-notify! c 'rpc/cancel `((id . ,id))))

(define* (repl-client-request c method #:optional (params '())
                              #:key (cancel-operation #f) (on-id #f))
  (repl-assert-client 'repl-client-request c)
  (repl-require-scheduler 'repl-client-request)
  (let ((closed (atomic-box-ref (repl-client-closed-box c))))
    (if closed
        (err closed)
        (let* ((id (repl-client-next-id! c))
               (reply-box (make-atomic-box #f))
               (reply-cond (make-condition))
               (cell (cons reply-box reply-cond)))
          (when on-id (on-id id))
          (let ((enc (encode-rpc-frame (make-rpc-request id method params))))
            (if (err? enc)
                enc
                (begin
                  (let ((already-closed
                         (with-mutex (repl-client-lock c)
                           (let ((cl (atomic-box-ref (repl-client-closed-box c))))
                             (if cl
                                 cl
                                 (begin
                                   (hash-set! (repl-client-pending c) id cell)
                                   #f))))))
                    (if already-closed
                        (err already-closed)
                        (let ((qres (repl-client-enqueue-frame! c (ok-value enc))))
                          (if (err? qres)
                              (begin
                                (with-mutex (repl-client-lock c)
                                  (hash-remove! (repl-client-pending c) id))
                                qres)
                              (let ((wait-reply
                                     (wrap-operation (wait-operation reply-cond)
                                                     (lambda () (atomic-box-ref reply-box)))))
                                (if (not cancel-operation)
                                    (perform-operation wait-reply)
                                    (let ((first
                                           (perform-operation
                                            (choice-operation
                                             wait-reply
                                             (wrap-operation cancel-operation
                                                             (lambda () 'cancel))))))
                                      (if (eq? first 'cancel)
                                          (begin
                                            (repl-client-cancel! c id)
                                            (perform-operation wait-reply))
                                          first)))))))))))))))

(define* (repl-connect #:optional (socket-path #f)
                       #:key (client-name "guixmacs-client") (hello? #t))
  (repl-require-scheduler 'repl-connect)
  (repl-ignore-sigpipe!)
  (let ((path (or socket-path (default-repl-socket-path))))
    (result-and-then
     (repl-verify-dial-socket 'repl-connect path)
     (lambda (_ok)
       (let ((conn-res
              (catch 'system-error
                (lambda ()
                  (let ((sock (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0)))
                    (catch 'system-error
                      (lambda ()
                        (connect sock AF_UNIX path)
                        (ok (repl-wrap-socket-port sock)))
                      (lambda args
                        (let ((eno (system-error-errno args)))
                          (if (or (= eno EINPROGRESS) (= eno EAGAIN) (= eno EWOULDBLOCK))
                              (let ((rsock (repl-wrap-socket-port sock)))
                                (managed-fd-await-writable (repl-socket-mfd rsock))
                                (let ((so-err (getsockopt sock SOL_SOCKET SO_ERROR)))
                                  (if (= so-err 0)
                                      (ok rsock)
                                      (begin
                                        (repl-socket-close! rsock)
                                        (err (errno->kernel-error 'repl-connect so-err))))))
                              (begin
                                (false-if-exception ((@ (guile) close-port) sock))
                                (err (errno->kernel-error 'repl-connect eno)))))))))
                (lambda args
                  (err (errno->kernel-error 'repl-connect (system-error-errno args)))))))
         (result-and-then
          conn-res
          (lambda (rsock)
            (let ((c (%make-repl-client path
                                        rsock
                                        (make-mutex)
                                        (make-hash-table 16)
                                        (make-atomic-box 0)
                                        (make-channel)
                                        (make-atomic-box #f)
                                        (make-condition)
                                        (make-atomic-box #f))))
              (spawn-fiber (lambda () (repl-client-run-writer! c)))
              (spawn-fiber (lambda () (repl-client-run-reader! c)))
              (if (not hello?)
                  (ok c)
                  (let ((hres (repl-client-request
                               c 'session/hello
                               `((client-name . ,client-name)
                                 (protocol-version . ,%wire-protocol-version)))))
                    (if (ok? hres)
                        (begin
                          (atomic-box-set! (repl-client-server-info-box c) (ok-value hres))
                          (ok c))
                        (begin
                          (repl-client-close! c)
                          hres))))))))))))

(define* (call-with-repl-client proc #:optional (socket-path #f)
                                #:key (client-name "guixmacs-client") (hello? #t))
  (unless (procedure? proc)
    (raise-assertion-error 'call-with-repl-client
                           (format #f "expected procedure, got ~s" proc)))
  (let ((conn-res (repl-connect socket-path #:client-name client-name #:hello? hello?)))
    (if (err? conn-res)
        conn-res
        (let ((c (ok-value conn-res))
              (closed? #f))
          (define (cleanup!)
            (unless closed?
              (set! closed? #t)
              (repl-client-close! c)))
          (let ((res (with-exception-handler
                       (lambda (ex)
                         (cleanup!)
                         (raise-exception ex))
                       (lambda () (proc c))
                       #:unwind? #t)))
            (cleanup!)
            res)))))

;;; --- Typed RPC client convenience wrappers ---

(define* (repl-client-ping c #:key (nonce #f))
  (repl-client-request c 'rpc/ping (if nonce `((nonce . ,nonce)) '())))

(define* (repl-client-eval-region c code
                                  #:key (module #f) (filename "repl")
                                  (line 0) (col 0) (capture-output? #t)
                                  (cancel-operation #f) (on-id #f))
  (repl-client-request
   c 'eval/region
   (append `((code . ,code)
             (filename . ,filename)
             (line . ,line)
             (col . ,col)
             (capture-output? . ,capture-output?))
           (if module `((module . ,module)) '()))
   #:cancel-operation cancel-operation
   #:on-id on-id))

(define* (repl-client-eval-file-region c path start-line end-line
                                       #:key (module #f) (capture-output? #t))
  (repl-client-request
   c 'eval/file-region
   (append `((path . ,path)
             (start-line . ,start-line)
             (end-line . ,end-line)
             (capture-output? . ,capture-output?))
           (if module `((module . ,module)) '()))))

(define (repl-client-eval-list c)
  (repl-client-request c 'eval/list '()))

(define (repl-client-set-module! c mod-name)
  (repl-client-request c 'module/set `((module . ,mod-name))))

(define* (repl-client-reload-module! c mod-name #:key (capture-output? #t))
  (repl-client-request c 'module/reload `((module . ,mod-name)
                                          (capture-output? . ,capture-output?))))

(define* (repl-client-load-file! c path #:key (module #f) (capture-output? #t))
  (repl-client-request
   c 'file/load
   (append `((path . ,path)
             (capture-output? . ,capture-output?))
           (if module `((module . ,module)) '()))))

(define* (repl-client-describe c #:key (target #f) (object-id #f) (symbol #f) (module #f))
  (let ((params (append (if target `((target . ,target)) '())
                        (if object-id `((object-id . ,object-id)) '())
                        (if symbol `((symbol . ,symbol)) '())
                        (if module `((module . ,module)) '()))))
    (repl-client-request c 'inspect/describe params)))

(define* (repl-client-inspect-slot c object-id #:key (key #f) (path #f))
  (let ((params (append `((object-id . ,object-id))
                        (if path `((path . ,path)) `((key . ,key))))))
    (repl-client-request c 'inspect/slot params)))

(define* (repl-client-apropos c pattern
                              #:key (module #f) (exported-only? #f)
                              (include-docs? #t) (limit 50))
  (repl-client-request
   c 'inspect/apropos
   (append `((pattern . ,pattern)
             (exported-only? . ,exported-only?)
             (include-docs? . ,include-docs?)
             (limit . ,limit))
           (if module `((module . ,module)) '()))))

(define* (repl-client-find-source c #:key (symbol #f) (object-id #f) (module #f)
                                  (context-module #f) (excerpt? #f) (before 2) (after 8))
  (repl-client-request
   c 'inspect/source
   (append (if symbol `((symbol . ,symbol)) '())
           (if object-id `((object-id . ,object-id)) '())
           (if module `((module . ,module)) '())
           (if context-module `((context-module . ,context-module)) '())
           `((excerpt? . ,excerpt?)
             (before . ,before)
             (after . ,after)))))

(define (repl-client-shutdown! c)
  (repl-client-request c 'rpc/shutdown '()))

;;; --- Shared Interactive REPL (local --repl & remote --connect) ---

(define (repl-trim-string s)
  (string-trim-both s))

(define (repl-sexp-incomplete? str)
  ;; Linear scan to detect unclosed lists, strings, or nested block comments.
  (let ((len (string-length str)))
    (let loop ((i 0) (depth 0) (mode 'normal) (bdepth 0))
      (if (>= i len)
          (or (> depth 0) (eq? mode 'string) (eq? mode 'block-comment))
          (let ((ch (string-ref str i)))
            (cond
             ((eq? mode 'string)
              (cond
               ((char=? ch #\\) (loop (+ i 2) depth 'string 0))
               ((char=? ch #\") (loop (+ i 1) depth 'normal 0))
               (else (loop (+ i 1) depth 'string 0))))
             ((eq? mode 'line-comment)
              (if (char=? ch #\newline)
                  (loop (+ i 1) depth 'normal 0)
                  (loop (+ i 1) depth 'line-comment 0)))
             ((eq? mode 'block-comment)
              (let ((nxt (and (< (+ i 1) len) (string-ref str (+ i 1)))))
                (cond
                 ((and (char=? ch #\#) nxt (char=? nxt #\|))
                  (loop (+ i 2) depth 'block-comment (+ bdepth 1)))
                 ((and (char=? ch #\|) nxt (char=? nxt #\#))
                  (if (<= bdepth 1)
                      (loop (+ i 2) depth 'normal 0)
                      (loop (+ i 2) depth 'block-comment (- bdepth 1))))
                 (else (loop (+ i 1) depth 'block-comment bdepth)))))
             (else
              (cond
               ((char=? ch #\") (loop (+ i 1) depth 'string 0))
               ((char=? ch #\;) (loop (+ i 1) depth 'line-comment 0))
               ((and (char=? ch #\#) (< (+ i 1) len))
                (let ((nch (string-ref str (+ i 1))))
                  (cond
                   ((char=? nch #\|) (loop (+ i 2) depth 'block-comment 1))
                   ((char=? nch #\\)
                    (let ((after (+ i 2)))
                      (if (>= after len)
                          (loop len depth 'normal 0)
                          (let skip ((j (+ after 1)))
                            (if (and (< j len)
                                     (let ((c (string-ref str j)))
                                       (not (or (char-whitespace? c)
                                                (memv c '(#\( #\) #\[ #\] #\" #\;))))))
                                (skip (+ j 1))
                                (loop j depth 'normal 0))))))
                   (else (loop (+ i 1) depth 'normal 0)))))
               ((or (char=? ch #\() (char=? ch #\[))
                (loop (+ i 1) (+ depth 1) 'normal 0))
               ((or (char=? ch #\)) (char=? ch #\]))
                (loop (+ i 1) (max 0 (- depth 1)) 'normal 0))
               (else (loop (+ i 1) depth 'normal 0))))))))))

(define (repl-parse-dollar-id str)
  (and (> (string-length str) 1)
       (char=? (string-ref str 0) #\$)
       (let ((n (string->number (substring str 1))))
         (and (repl-exact-pos? n) n))))

(define (repl-parse-sexp-arg str)
  (with-exception-handler
    (lambda (_ex) (err "invalid Scheme datum"))
    (lambda ()
      (let* ((p (open-input-string str))
             (d (read p)))
        (close-port p)
        (if (eof-object? d) (err "empty argument") (ok d))))
    #:unwind? #t))

(define (repl-split-meta-command line)
  (let* ((trimmed (repl-trim-string line))
         (sp (string-index trimmed (lambda (c) (char-whitespace? c)))))
    (if sp
        (cons (substring trimmed 0 sp)
              (repl-trim-string (substring trimmed (+ sp 1))))
        (cons trimmed ""))))

(define (repl-split-ws-tokens str)
  (let ((len (string-length str)))
    (let loop ((i 0) (acc '()))
      (let skip ((j i))
        (cond
         ((>= j len) (reverse acc))
         ((char-whitespace? (string-ref str j)) (skip (+ j 1)))
         (else
          (let take ((k j))
            (if (or (>= k len) (char-whitespace? (string-ref str k)))
                (loop k (cons (substring str j k) acc))
                (take (+ k 1))))))))))

(define (repl-parse-slot-key tok)
  (let ((n (string->number tok)))
    (if (repl-exact-nonneg? n)
        n
        (string->symbol tok))))

(define (repl-print-eval-result res last-err-box)
  (cond
   ((ok? res)
    (let* ((data (ok-value res))
           (out (assq-ref data 'stdout))
           (err-out (assq-ref data 'stderr))
           (warns (assq-ref data 'warnings))
           (vals (assq-ref data 'values)))
      (when (and (string? out) (> (string-length out) 0))
        (display out)
        (unless (char=? (string-ref out (- (string-length out) 1)) #\newline)
          (newline)))
      (when (and (string? err-out) (> (string-length err-out) 0))
        (display err-out (current-error-port))
        (unless (char=? (string-ref err-out (- (string-length err-out) 1)) #\newline)
          (newline (current-error-port))))
      (when (and (string? warns) (> (string-length warns) 0))
        (display warns (current-error-port)))
      (for-each
       (lambda (vref)
         (let ((vid (assq-ref vref 'id))
               (repr (assq-ref vref 'repr)))
           (if vid
               (format #t "$~a = ~a~%" vid repr)
               (format #t "=> ~a~%" repr))))
       vals)
      (force-output)))
   (else
    (let ((e (err-error res)))
      (when (rpc-error? e)
        (let* ((d (rpc-error-data e))
               (eid (and (list? d) (assq-ref d 'error-object-id))))
          (when eid
            (atomic-box-set! last-err-box eid))
          (when (and (list? d) (string? (assq-ref d 'stdout))
                     (> (string-length (assq-ref d 'stdout)) 0))
            (display (assq-ref d 'stdout)))
          (format #t "ERROR (~a): ~a~a~%"
                  (rpc-error-code e)
                  (rpc-error-message e)
                  (if eid (format #f "  [error $~a; use ,bt or ,locals]" eid) ""))))
      (unless (rpc-error? e)
        (format #t "ERROR: ~a~%" (repl-format-any-error e)))
      (force-output)))))

(define (repl-print-meta-help)
  (display
   (string-append
    "guixmacs REPL meta-commands:\n"
    "  ,d TARGET             Describe symbol, $object-id, or (module ...)\n"
    "  ,dm (MOD ...)         Describe loaded module\n"
    "  ,di                   Describe live Lisp image\n"
    "  ,i $ID [KEY ...]      Inspect object or drill down through slot keys\n"
    "  ,a PATTERN            Apropos search across loaded modules\n"
    "  ,src TARGET           Show source location & excerpt for symbol/$id/(mod)\n"
    "  ,m (MOD ...)          Switch current REPL module\n"
    "  ,reload (MOD ...)     Hot-reload module from source\n"
    "  ,load PATH            Load & evaluate Scheme source file\n"
    "  ,region PATH S E      Evaluate 1-based lines S..E of PATH\n"
    "  ,bt                   Show backtrace of last eval error\n"
    "  ,locals [FRAME]       Inspect local bindings of last error frame (default 0)\n"
    "  ,evals                List active concurrent evaluations\n"
    "  ,cancel ID            Interrupt active evaluation ID\n"
    "  ,help                 Show this help\n"
    "  ,q                    Quit REPL\n"))
  (force-output))

;; Backend record shared between local (--repl) and remote (--connect).
(define-record-type <repl-backend>
  (%make-repl-backend get-module set-module! eval-region eval-file-region
                      eval-list cancel-eval! reload-module! load-file!
                      describe inspect-slot apropos find-source)
  repl-backend?
  (get-module repl-be-get-module)
  (set-module! repl-be-set-module!)
  (eval-region repl-be-eval-region)
  (eval-file-region repl-be-eval-file-region)
  (eval-list repl-be-eval-list)
  (cancel-eval! repl-be-cancel-eval!)
  (reload-module! repl-be-reload-module!)
  (load-file! repl-be-load-file!)
  (describe repl-be-describe)
  (inspect-slot repl-be-inspect-slot)
  (apropos repl-be-apropos)
  (find-source repl-be-find-source))

(define (repl-make-local-backend img initial-mod)
  (let ((mod-box (make-atomic-box initial-mod)))
    (define (wrap-eval-res res)
      (cond
       ((ok? res) (ok (repl-eval-outcome->wire (ok-value res))))
       ((eval-error? (err-error res))
        (let* ((ev-err (err-error res))
               (kind (eval-error-kind ev-err)))
          (if (eq? kind 'interrupted)
              (err (make-rpc-error RPC_ERR_CANCELLED "request-cancelled"))
              (let* ((ref (image-register-object! img ev-err))
                     (code (case kind
                             ((read-error) RPC_ERR_EVAL_READ)
                             ((compile-error) RPC_ERR_EVAL_COMPILE)
                             (else RPC_ERR_EVAL_RUNTIME))))
                (err (make-rpc-error
                      code
                      (eval-error-message ev-err)
                      #:data `((kind . ,kind)
                               (error-object-id . ,(object-ref-id ref))
                               (stdout . ,(eval-error-stdout ev-err))
                               (stderr . ,(eval-error-stderr ev-err))
                               (frames . ,(map repl-stack-frame->wire
                                               (eval-error-frames ev-err))))))))))
       ((kernel-error? (err-error res))
        (let ((ke (err-error res)))
          (err (make-rpc-error (if (= (kernel-error-errno ke) GM_ENOENT)
                                   RPC_ERR_NOT_FOUND
                                   RPC_ERR_INVALID_PARAMS)
                               (kernel-error-message ke)))))
       (else
        (err (make-rpc-error RPC_ERR_INTERNAL (repl-format-any-error (err-error res)))))))
    (%make-repl-backend
     ;; get-module
     (lambda () (atomic-box-ref mod-box))
     ;; set-module!
     (lambda (mname)
       (with-exception-handler
         (lambda (ex)
           (err (make-rpc-error RPC_ERR_NOT_FOUND
                                (if (exception-with-message? ex)
                                    (exception-message ex)
                                    (format #f "~s" ex)))))
         (lambda ()
           (let ((m (repl-resolve-session-module mname)))
             (atomic-box-set! mod-box (module-name m))
             (ok `((module . ,(module-name m))))))
         #:unwind? #t))
     ;; eval-region
     (lambda (code cancel-op)
       (let ((h (image-eval-async img code #:module (atomic-box-ref mod-box))))
         (let ((res
                (if (not cancel-op)
                    (eval-handle-await h)
                    (let ((first (perform-operation
                                  (choice-operation
                                   (eval-handle-operation h)
                                   (wrap-operation cancel-op (lambda () 'cancel))))))
                      (if (eq? first 'cancel)
                          (begin
                            (eval-handle-interrupt! h)
                            (eval-handle-await h))
                          first)))))
           (wrap-eval-res res))))
     ;; eval-file-region
     (lambda (path s e)
       (wrap-eval-res (image-eval-file-region img path s e
                                              #:module (atomic-box-ref mod-box))))
     ;; eval-list
     (lambda ()
       (ok `((evals . ,(map (lambda (h)
                              `((id . ,(eval-handle-id h))
                                (module . ,(eval-handle-module-name h))
                                (filename . ,(eval-handle-filename h))
                                (line . ,(eval-handle-line h))
                                (done? . ,(eval-handle-done? h))
                                (interrupted? . ,(eval-handle-interrupted? h))))
                            (image-active-evals img))))))
     ;; cancel-eval!
     (lambda (eid)
       (let ((h (image-lookup-eval img eid)))
         (when h (eval-handle-interrupt! h))
         (ok (and h #t))))
     ;; reload-module!
     (lambda (mname)
       (let ((res (image-reload-module! img mname)))
         (if (ok? res)
             (let ((rep (ok-value res)))
               (ok `((module . ,(reload-report-module-name rep))
                     (forms-count . ,(reload-report-forms-count rep))
                     (added-exports . ,(reload-report-added-exports rep))
                     (removed-exports . ,(reload-report-removed-exports rep)))))
             (wrap-eval-res res))))
     ;; load-file!
     (lambda (path)
       (wrap-eval-res (image-load-file img path #:module (atomic-box-ref mod-box))))
     ;; describe
     (lambda (kind arg)
       (let ((dres
              (case kind
                ((image) (ok (describe-image img)))
                ((object) (describe-object img arg))
                ((module) (describe-module img arg))
                ((symbol) (describe-symbol img arg #:module (atomic-box-ref mod-box))))))
         (if (ok? dres)
             (let ((d (ok-value dres)))
               (ok `((description . ,(description->wire d))
                     (text . ,(format-description d)))))
             (wrap-eval-res dres))))
     ;; inspect-slot
     (lambda (obj-id path)
       (let ((dres (inspect-path img obj-id path)))
         (if (ok? dres)
             (let ((d (ok-value dres)))
               (ok `((description . ,(description->wire d))
                     (text . ,(format-description d)))))
             (wrap-eval-res dres))))
     ;; apropos
     (lambda (pattern)
       (let ((hits (apropos img pattern #:limit 50)))
         (ok `((hits . ,(map apropos-hit->wire hits))
               (text . ,(format-apropos-hits hits))
               (count . ,(length hits))))))
     ;; find-source
     (lambda (_kind arg)
       (let* ((ctx (atomic-box-ref mod-box))
              (sres (find-source img arg #:module ctx)))
         (if (err? sres)
             (wrap-eval-res sres)
             (let* ((loc (ok-value sres))
                    (ex (source-loc-excerpt loc #:before 2 #:after 8)))
               (ok `((source . ,(source-loc->wire loc))
                     (text . ,(format-source-loc loc))
                     (excerpt . ,(and (ok? ex) (ok-value ex))))))))))))

(define (repl-make-remote-backend client)
  (let* ((info (repl-client-server-info client))
         (init-mod (or (and (list? info) (assq-ref info 'module)) '(guile-user)))
         (mod-box (make-atomic-box init-mod)))
    (%make-repl-backend
     ;; get-module
     (lambda () (atomic-box-ref mod-box))
     ;; set-module!
     (lambda (mname)
       (let ((res (repl-client-set-module! client mname)))
         (when (ok? res)
           (atomic-box-set! mod-box (assq-ref (ok-value res) 'module)))
         res))
     ;; eval-region
     (lambda (code cancel-op)
       (repl-client-eval-region client code
                                #:module (atomic-box-ref mod-box)
                                #:cancel-operation cancel-op))
     ;; eval-file-region
     (lambda (path s e)
       (repl-client-eval-file-region client path s e
                                     #:module (atomic-box-ref mod-box)))
     ;; eval-list
     (lambda () (repl-client-eval-list client))
     ;; cancel-eval!
     (lambda (eid)
       (repl-client-notify! client 'rpc/cancel `((eval-id . ,eid))))
     ;; reload-module!
     (lambda (mname) (repl-client-reload-module! client mname))
     ;; load-file!
     (lambda (path) (repl-client-load-file! client path #:module (atomic-box-ref mod-box)))
     ;; describe
     (lambda (kind arg)
       (case kind
         ((image) (repl-client-describe client #:target 'image))
         ((object) (repl-client-describe client #:object-id arg))
         ((module) (repl-client-describe client #:module arg))
         ((symbol) (repl-client-describe client #:symbol arg
                                         #:module (atomic-box-ref mod-box)))))
     ;; inspect-slot
     (lambda (obj-id path)
       (repl-client-inspect-slot client obj-id #:path path))
     ;; apropos
     (lambda (pattern)
       (repl-client-apropos client pattern #:limit 50))
     ;; find-source
     (lambda (kind arg)
       (case kind
         ((object) (repl-client-find-source client #:object-id arg #:excerpt? #t))
         ((module) (repl-client-find-source client #:module arg #:excerpt? #t))
         ((symbol) (repl-client-find-source client #:symbol arg
                                            #:context-module (atomic-box-ref mod-box)
                                            #:excerpt? #t)))))))

(define (repl-print-description-result res)
  (if (ok? res)
      (display (assq-ref (ok-value res) 'text))
      (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res))))
  (force-output))

(define (repl-dispatch-meta-command! be line last-err-box)
  ;; Returns 'quit to exit REPL, or 'continue.
  (let* ((pair (repl-split-meta-command line))
         (cmd (car pair))
         (arg (cdr pair)))
    (cond
     ((or (string=? cmd ",q") (string=? cmd ",quit"))
      'quit)
     ((or (string=? cmd ",help") (string=? cmd ",?"))
      (repl-print-meta-help)
      'continue)
     ((or (string=? cmd ",di") (string=? cmd ",describe-image"))
      (repl-print-description-result ((repl-be-describe be) 'image #f))
      'continue)
     ((or (string=? cmd ",dm") (string=? cmd ",describe-module"))
      (let ((d (if (string-null? arg)
                   (ok ((repl-be-get-module be)))
                   (repl-parse-sexp-arg arg))))
        (if (and (ok? d) (repl-mod-name-list? (ok-value d)))
            (repl-print-description-result ((repl-be-describe be) 'module (ok-value d)))
            (format #t "Usage: ,dm (module name ...)~%")))
      (force-output)
      'continue)
     ((or (string=? cmd ",d") (string=? cmd ",describe"))
      (cond
       ((string-null? arg)
        (format #t "Usage: ,d SYMBOL | $ID | (MODULE ...)~%"))
       ((repl-parse-dollar-id arg) =>
        (lambda (oid)
          (repl-print-description-result ((repl-be-describe be) 'object oid))))
       ((char=? (string-ref arg 0) #\()
        (let ((d (repl-parse-sexp-arg arg)))
          (if (and (ok? d) (repl-mod-name-list? (ok-value d)))
              (repl-print-description-result ((repl-be-describe be) 'module (ok-value d)))
              (format #t "Invalid module name: ~a~%" arg))))
       (else
        (let ((d (repl-parse-sexp-arg arg)))
          (if (and (ok? d) (symbol? (ok-value d)))
              (repl-print-description-result ((repl-be-describe be) 'symbol (ok-value d)))
              (format #t "Invalid symbol: ~a~%" arg)))))
      (force-output)
      'continue)
     ((or (string=? cmd ",i") (string=? cmd ",inspect"))
      (let ((toks (repl-split-ws-tokens arg)))
        (if (null? toks)
            (format #t "Usage: ,i $ID [SLOT-KEY ...]~%")
            (let ((oid (or (repl-parse-dollar-id (car toks))
                           (let ((n (string->number (car toks))))
                             (and (repl-exact-pos? n) n)))))
              (if (not oid)
                  (format #t "Expected object id like $1, got ~a~%" (car toks))
                  (if (null? (cdr toks))
                      (repl-print-description-result ((repl-be-describe be) 'object oid))
                      (repl-print-description-result
                       ((repl-be-inspect-slot be) oid
                        (map repl-parse-slot-key (cdr toks)))))))))
      (force-output)
      'continue)
     ((or (string=? cmd ",a") (string=? cmd ",apropos"))
      (if (string-null? arg)
          (format #t "Usage: ,a PATTERN~%")
          (let ((res ((repl-be-apropos be) arg)))
            (if (ok? res)
                (let ((txt (assq-ref (ok-value res) 'text)))
                  (if (string-null? txt)
                      (format #t "(no matches for ~s)~%" arg)
                      (display txt)))
                (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res))))))
      (force-output)
      'continue)
     ((or (string=? cmd ",src") (string=? cmd ",source"))
      (if (string-null? arg)
          (format #t "Usage: ,src SYMBOL | $ID | (MODULE ...)~%")
          (let ((sres
                 (cond
                  ((repl-parse-dollar-id arg) =>
                   (lambda (oid) ((repl-be-find-source be) 'object oid)))
                  ((char=? (string-ref arg 0) #\()
                   (let ((d (repl-parse-sexp-arg arg)))
                     (if (and (ok? d) (repl-mod-name-list? (ok-value d)))
                         ((repl-be-find-source be) 'module (ok-value d))
                         (err (make-rpc-error RPC_ERR_INVALID_PARAMS "invalid module name")))))
                  (else
                   (let ((d (repl-parse-sexp-arg arg)))
                     (if (and (ok? d) (symbol? (ok-value d)))
                         ((repl-be-find-source be) 'symbol (ok-value d))
                         (err (make-rpc-error RPC_ERR_INVALID_PARAMS "invalid symbol"))))))))
            (if (ok? sres)
                (let ((txt (assq-ref (ok-value sres) 'text))
                      (ex (assq-ref (ok-value sres) 'excerpt)))
                  (format #t "~a~%" txt)
                  (when (list? ex)
                    (for-each (lambda (p) (format #t "  ~a | ~a~%" (car p) (cdr p))) ex)))
                (format #t "ERROR: ~a~%" (repl-format-any-error (err-error sres))))))
      (force-output)
      'continue)
     ((or (string=? cmd ",m") (string=? cmd ",module"))
      (if (string-null? arg)
          (format #t "Current module: ~s~%" ((repl-be-get-module be)))
          (let ((d (repl-parse-sexp-arg arg)))
            (if (and (ok? d) (repl-mod-name-list? (ok-value d)))
                (let ((res ((repl-be-set-module! be) (ok-value d))))
                  (if (ok? res)
                      (format #t "Module set to ~s~%" (assq-ref (ok-value res) 'module))
                      (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res)))))
                (format #t "Usage: ,m (module name ...)~%"))))
      (force-output)
      'continue)
     ((string=? cmd ",reload")
      (let ((d (if (string-null? arg)
                   (ok ((repl-be-get-module be)))
                   (repl-parse-sexp-arg arg))))
        (if (and (ok? d) (repl-mod-name-list? (ok-value d)))
            (let ((res ((repl-be-reload-module! be) (ok-value d))))
              (if (ok? res)
                  (let ((v (ok-value res)))
                    (format #t "Reloaded ~s (~a forms, +~a/-~a exports)~%"
                            (assq-ref v 'module)
                            (assq-ref v 'forms-count)
                            (length (or (assq-ref v 'added-exports) '()))
                            (length (or (assq-ref v 'removed-exports) '()))))
                  (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res)))))
            (format #t "Usage: ,reload (module name ...)~%")))
      (force-output)
      'continue)
     ((string=? cmd ",load")
      (if (string-null? arg)
          (format #t "Usage: ,load PATH~%")
          (repl-print-eval-result ((repl-be-load-file! be) arg) last-err-box))
      'continue)
     ((string=? cmd ",region")
      (let ((toks (repl-split-ws-tokens arg)))
        (if (not (= (length toks) 3))
            (format #t "Usage: ,region PATH START-LINE END-LINE~%")
            (let ((path (car toks))
                  (s (string->number (cadr toks)))
                  (e (string->number (caddr toks))))
              (if (and (repl-exact-pos? s) (repl-exact-pos? e) (>= e s))
                  (repl-print-eval-result ((repl-be-eval-file-region be) path s e) last-err-box)
                  (format #t "Usage: ,region PATH START-LINE END-LINE~%")))))
      (force-output)
      'continue)
     ((string=? cmd ",bt")
      (let ((eid (atomic-box-ref last-err-box)))
        (if (not eid)
            (format #t "(no recent eval error)~%")
            (repl-print-description-result ((repl-be-describe be) 'object eid))))
      (force-output)
      'continue)
     ((string=? cmd ",locals")
      (let ((eid (atomic-box-ref last-err-box))
            (idx (if (string-null? arg)
                     0
                     (let ((n (string->number arg)))
                       (if (repl-exact-nonneg? n) n -1)))))
        (cond
         ((not eid) (format #t "(no recent eval error)~%"))
         ((< idx 0) (format #t "Usage: ,locals [FRAME-INDEX]~%"))
         (else
          (repl-print-description-result
           ((repl-be-inspect-slot be) eid (list 'frames idx))))))
      (force-output)
      'continue)
     ((string=? cmd ",evals")
      (let ((res ((repl-be-eval-list be))))
        (if (ok? res)
            (let ((evs (assq-ref (ok-value res) 'evals)))
              (if (null? evs)
                  (format #t "(no active evaluations)~%")
                  (for-each
                   (lambda (ev)
                     (format #t "  #~a in ~s (~a:~a)~%"
                             (assq-ref ev 'id)
                             (assq-ref ev 'module)
                             (assq-ref ev 'filename)
                             (assq-ref ev 'line)))
                   evs)))
            (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res)))))
      (force-output)
      'continue)
     ((string=? cmd ",cancel")
      (let ((n (string->number arg)))
        (if (repl-exact-pos? n)
            (begin
              ((repl-be-cancel-eval! be) n)
              (format #t "Cancel requested for eval #~a~%" n))
            (format #t "Usage: ,cancel EVAL-ID~%")))
      (force-output)
      'continue)
     (else
      (format #t "Unknown meta-command ~a (try ,help)~%" cmd)
      (force-output)
      'continue))))

;;; --- Non-blocking & regular-file stdin line reader ---

(define (repl-stdin-regular-file?)
  (let ((st (false-if-exception (stat 0))))
    (and st (eq? (stat:type st) 'regular))))

(define (repl-make-stdin-read-op stdin-mfd buf)
  (make-managed-fd-operation
   stdin-mfd
   'read
   'repl-stdin-read
   (lambda (_fd)
     (call-with-prompt %repl-stdin-wb-tag
       (lambda ()
         (parameterize ((current-read-waiter
                         (lambda (_p) (abort-to-prompt %repl-stdin-wb-tag 'would-block))))
           (catch 'system-error
             (lambda ()
               (let ((n (get-bytevector-some! (current-input-port)
                                              buf 0 (bytevector-length buf))))
                 (if (eof-object? n)
                     (ok 0)
                     (ok n))))
             (lambda args
               (let ((eno (system-error-errno args)))
                 (if (or (= eno EAGAIN) (= eno EWOULDBLOCK) (= eno EINTR))
                     'would-block
                     (err (errno->kernel-error 'repl-stdin-read eno))))))))
       (lambda (_k _reason) 'would-block)))))

(define (repl-start-stdin-reader! line-chan stop-cond)
  (let* ((regular? (repl-stdin-regular-file?))
         (orig-flags (and (not regular?)
                          (false-if-exception (fcntl 0 F_GETFL))))
         (stdin-mfd (and (not regular?)
                         (begin
                           (install-suspendable-ports!)
                           (when orig-flags
                             (false-if-exception
                              (fcntl 0 F_SETFL (logior orig-flags O_NONBLOCK))))
                           (make-managed-fd 0 #:guarded? #f)))))
    (define (restore-stdin!)
      (when (and orig-flags (not regular?))
        (false-if-exception (fcntl 0 F_SETFL orig-flags))))
    (spawn-fiber
     (lambda ()
       (let ((dec (make-utf8-decoder #:mode 'lossy))
             (buf (make-bytevector 4096 0))
             (stop-op (wrap-operation (wait-operation stop-cond) (lambda () 'stopped)))
             (carry ""))
         (define (emit-item! item)
           (perform-operation
            (choice-operation
             (put-operation line-chan item)
             stop-op)))
         (define (push-text! text)
           (let ((combined (if (string-null? carry) text (string-append carry text))))
             (let split ((pos 0))
               (let ((nl (string-index combined #\newline pos)))
                 (if nl
                     (begin
                       (emit-item! (cons 'line (substring combined pos nl)))
                       (split (+ nl 1)))
                     (set! carry (substring combined pos)))))))
         (with-exception-handler
           (lambda (_ex)
             (restore-stdin!)
             (emit-item! 'eof))
           (lambda ()
             (if regular?
                 (let loop ()
                   (let ((n (get-bytevector-some! (current-input-port)
                                                  buf 0 (bytevector-length buf))))
                     (cond
                      ((eof-object? n)
                       (let ((fin (utf8-decoder-finish! dec)))
                         (when (ok? fin) (push-text! (ok-value fin))))
                       (unless (string-null? carry)
                         (emit-item! (cons 'line carry))
                         (set! carry ""))
                       (emit-item! 'eof))
                      (else
                       (let ((s (utf8-decoder-feed! dec buf 0 n)))
                         (when (ok? s) (push-text! (ok-value s))))
                       (yield-current-task)
                       (loop)))))
                 (let loop ()
                   (let ((r (perform-operation
                             (choice-operation (repl-make-stdin-read-op stdin-mfd buf)
                                               stop-op))))
                     (cond
                      ((eq? r 'stopped) #t)
                      ((or (err? r) (= (ok-value r) 0))
                       (let ((fin (utf8-decoder-finish! dec)))
                         (when (ok? fin) (push-text! (ok-value fin))))
                       (unless (string-null? carry)
                         (emit-item! (cons 'line carry))
                         (set! carry ""))
                       (emit-item! 'eof))
                      (else
                       (let ((s (utf8-decoder-feed! dec buf 0 (ok-value r))))
                         (when (ok? s) (push-text! (ok-value s))))
                       (loop)))))))
           #:unwind? #t)
         (restore-stdin!))))
    restore-stdin!))

(define (repl-run-session-loop! be banner stop-cond extra-stop-op)
  (let* ((tty? (false-if-exception (isatty? (current-input-port))))
         (line-chan (make-channel))
         (sigint-chan (make-channel))
         (last-err-box (make-atomic-box #f))
         (active-cancel-box (make-atomic-box #f))
         (watcher-res (make-signal-watcher (list GM_SIGINT GM_SIGTERM GM_SIGHUP)))
         (watcher (and (ok? watcher-res) (ok-value watcher-res)))
         (restore-stdin! (repl-start-stdin-reader! line-chan stop-cond)))
    (when watcher
      (spawn-fiber
       (lambda ()
         (let ((stop-op (wrap-operation (wait-operation stop-cond) (lambda () 'stopped))))
           (let loop ()
             (let ((s (perform-operation
                       (choice-operation (signal-watcher-operation watcher) stop-op))))
               (cond
                ((or (eq? s 'stopped) (err? s)) #t)
                (else
                 (let ((sig (signal-info-signo (ok-value s))))
                   (cond
                    ((= sig GM_SIGINT)
                     (let ((ccond (atomic-box-ref active-cancel-box)))
                       (if ccond
                           (signal-condition! ccond)
                           (perform-operation
                            (choice-operation (put-operation sigint-chan 'sigint)
                                              stop-op))))
                     (loop))
                    (else
                     (signal-condition! stop-cond))))))))))))
    (when (and tty? banner)
      (display banner)
      (newline)
      (force-output))
    (define (print-prompt! continuation?)
      (when tty?
        (if continuation?
            (display "... ")
            (format #t "guixmacs@~s> " ((repl-be-get-module be))))
        (force-output)))
    (let ((stop-op (wrap-operation (wait-operation stop-cond) (lambda () 'stopped))))
      (define (next-event)
        (if extra-stop-op
            (perform-operation
             (choice-operation (get-operation line-chan)
                               (get-operation sigint-chan)
                               stop-op
                               extra-stop-op))
            (perform-operation
             (choice-operation (get-operation line-chan)
                               (get-operation sigint-chan)
                               stop-op))))
      (with-exception-handler
        (lambda (ex)
          (signal-condition! stop-cond)
          (restore-stdin!)
          (when watcher (close-signal-watcher! watcher))
          (raise-exception ex))
        (lambda ()
          (let loop ((accum ""))
            (print-prompt! (not (string-null? accum)))
            (let ((ev (next-event)))
              (cond
               ((or (eq? ev 'eof) (eq? ev 'stopped))
                (unless (string-null? (repl-trim-string accum))
                  (repl-print-eval-result ((repl-be-eval-region be) accum #f) last-err-box))
                (when tty? (newline) (force-output)))
               ((eq? ev 'sigint)
                (when tty? (display "\n(interrupted)\n") (force-output))
                (loop ""))
               ((and (pair? ev) (eq? (car ev) 'line))
                (let* ((line (cdr ev))
                       (trimmed (repl-trim-string line)))
                  (cond
                   ((and (string-null? accum) (string-null? trimmed))
                    (loop ""))
                   ((and (string-null? accum) (char=? (string-ref trimmed 0) #\,))
                    (if (eq? (repl-dispatch-meta-command! be trimmed last-err-box) 'quit)
                        #t
                        (loop "")))
                   (else
                    (let ((next-accum (if (string-null? accum)
                                          line
                                          (string-append accum "\n" line))))
                      (if (repl-sexp-incomplete? next-accum)
                          (loop next-accum)
                          (let ((ccond (make-condition)))
                            (atomic-box-set! active-cancel-box ccond)
                            (let ((res ((repl-be-eval-region be)
                                        next-accum (wait-operation ccond))))
                              (atomic-box-set! active-cancel-box #f)
                              (repl-print-eval-result res last-err-box))
                            (loop ""))))))))
               (else (loop accum))))))
        #:unwind? #t))
    (signal-condition! stop-cond)
    (restore-stdin!)
    (when watcher (close-signal-watcher! watcher))
    0))

;;; --- Top-level CLI runners ---

(define* (run-interactive-repl #:key (image #f) (socket-path #f) (module '(guile-user)))
  (let ((exit-code 0))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex)
           (format (current-error-port) "guixmacs: fatal error: ~s~%" ex)
           (set! exit-code 1))
         (lambda ()
           (let* ((img (or image (make-live-image)))
                  (stop-cond (make-condition))
                  (srv-res (and socket-path
                                (start-repl-server #:image img
                                                   #:socket-path socket-path))))
             (cond
              ((and srv-res (err? srv-res))
               (format (current-error-port)
                       "guixmacs: failed to start REPL socket server: ~a~%"
                       (repl-format-any-error (err-error srv-res)))
               (set! exit-code 1))
              (else
               (let* ((srv (and srv-res (ok-value srv-res)))
                      (be (repl-make-local-backend img module))
                      (banner (format #f "guixmacs ~a (Guile ~a, ~a)~a — type ,help for commands"
                                      (gm-kernel-version)
                                      (effective-version)
                                      (gc-backend)
                                      (if srv
                                          (format #f " [socket: ~a]" (repl-server-socket-path srv))
                                          ""))))
                 (set! exit-code (repl-run-session-loop! be banner stop-cond #f))
                 (when srv
                   (stop-repl-server! srv)
                   (perform-operation (repl-server-stopped-operation srv))))))))
         #:unwind? #t))
     #:drain? #f)
    exit-code))

(define* (run-repl-daemon #:key (image #f) (socket-path #f))
  (let ((exit-code 0))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex)
           (format (current-error-port) "guixmacs: fatal error: ~s~%" ex)
           (set! exit-code 1))
         (lambda ()
           (let* ((img (or image (make-live-image)))
                  (path (or socket-path (default-repl-socket-path)))
                  (srv-res (start-repl-server #:image img #:socket-path path)))
             (if (err? srv-res)
                 (begin
                   (format (current-error-port)
                           "guixmacs: daemon failed to listen on ~a: ~a~%"
                           path (repl-format-any-error (err-error srv-res)))
                   (set! exit-code 1))
                 (let* ((srv (ok-value srv-res))
                        (watcher-res (make-signal-watcher (list GM_SIGINT GM_SIGTERM GM_SIGHUP)))
                        (watcher (and (ok? watcher-res) (ok-value watcher-res))))
                   (format #t "guixmacs daemon listening on ~a (pid ~a)~%"
                           (repl-server-socket-path srv) (getpid))
                   (force-output)
                   (let ((ev (if watcher
                                 (perform-operation
                                  (choice-operation
                                   (wrap-operation (repl-server-stopped-operation srv)
                                                   (lambda () 'server-stopped))
                                   (wrap-operation (signal-watcher-operation watcher)
                                                   (lambda (_s) 'signal))))
                                 (begin
                                   (perform-operation (repl-server-stopped-operation srv))
                                   'server-stopped))))
                     (when (eq? ev 'signal)
                       (stop-repl-server! srv)
                       (perform-operation (repl-server-stopped-operation srv)))
                     (when watcher (close-signal-watcher! watcher))
                     (set! exit-code 0))))))
         #:unwind? #t))
     #:drain? #f)
    exit-code))

(define* (run-repl-client #:key (socket-path #f))
  (let ((exit-code 0))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex)
           (format (current-error-port) "guixmacs: fatal error: ~s~%" ex)
           (set! exit-code 1))
         (lambda ()
           (let* ((path (or socket-path (default-repl-socket-path)))
                  (cres (repl-connect path #:client-name "guixmacs-cli")))
             (if (err? cres)
                 (begin
                   (format (current-error-port)
                           "guixmacs: failed to connect to ~a: ~a~%"
                           path (repl-format-any-error (err-error cres)))
                   (set! exit-code 1))
                 (let* ((client (ok-value cres))
                        (info (repl-client-server-info client))
                        (be (repl-make-remote-backend client))
                        (stop-cond (make-condition))
                        (closed-op (wrap-operation (repl-client-closed-operation client)
                                                   (lambda () 'stopped)))
                        (banner (format #f "connected to guixmacs ~a (Guile ~a, ~a) at ~a — type ,help"
                                        (or (and (list? info) (assq-ref info 'guixmacs-version)) "?")
                                        (or (and (list? info) (assq-ref info 'guile-version)) "?")
                                        (or (and (list? info) (assq-ref info 'gc-backend)) "?")
                                        path)))
                   (set! exit-code (repl-run-session-loop! be banner stop-cond closed-op))
                   (repl-client-close! client)))))
         #:unwind? #t))
     #:drain? #f)
    exit-code))
