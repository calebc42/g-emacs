;;; guixmacs --- Hardened Unix-socket transport, INV-F2 <repl-socket> & bounded write queue
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs repl transport)
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 control)
  #:use-module ((guixmacs kernel raw) #:select (GM_EINVAL
                                                GM_ENOENT
                                                GM_EACCES
                                                GM_EBADF))
  #:use-module (guixmacs result)
  #:use-module (guixmacs env)
  #:use-module (guixmacs util)
  #:use-module (guixmacs kernel reactor)
  ;; INV-B5: strictly lazy Fibers & suspendable-ports autoloads
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:autoload (fibers operations) (choice-operation
                                  wrap-operation
                                  perform-operation)
  #:autoload (ice-9 suspendable-ports) (current-read-waiter
                                        current-write-waiter)
  #:export (;; Shared transport constants
            %repl-unix-path-max
            %repl-recv-chunk-size
            %repl-max-i32
            %repl-default-max-write-queue-frames
            %repl-default-max-write-queue-bytes
            %repl-flush-close-timeout-s
            ;; Process & non-blocking I/O helpers
            repl-call-nonblocking-read
            repl-call-nonblocking-write
            repl-ignore-sigpipe!
            repl-warn-zero-rttime-once!
            repl-i32-nonneg?
            repl-i32-pos?
            ;; Socket path & EBP §5.6 filesystem hygiene
            default-repl-socket-path
            repl-validate-socket-path
            repl-lstat-or-false
            repl-dirname-string
            repl-ensure-safe-dir!
            repl-probe-live-socket
            repl-prepare-socket-path!
            repl-verify-dial-socket
            repl-safe-unlink-socket!
            ;; <repl-socket> (INV-F2 safe managed socket & CML ops)
            <repl-socket>
            repl-socket?
            repl-socket-port
            repl-socket-mfd
            repl-wrap-socket-port
            repl-socket-close!
            repl-socket-accept-operation
            repl-socket-recv-operation
            repl-socket-send-chunk-operation
            repl-socket-write-all!
            ;; Bounded non-blocking outbound write queue
            <repl-write-queue>
            repl-write-queue?
            make-repl-write-queue
            repl-wq-push!
            repl-wq-pop!
            repl-wq-close!))

;;; --- Constants & process-wide atomic flags ---

(define %repl-unix-path-max 107)
(define %repl-recv-chunk-size 16384)
(define %repl-max-i32 2147483647)
(define %repl-default-max-write-queue-frames 1024)
(define %repl-default-max-write-queue-bytes 16777216) ; 16 MiB (4x %wire-max-body-bytes)
(define %repl-flush-close-timeout-s 1.0)

(define %repl-sigpipe-ignored-box (make-atomic-box #f))
(define %repl-rttime-warned-box (make-atomic-box #f))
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

(define (repl-warn-zero-rttime-once!)
  (when (rttime-limit-zero?)
    (when (not (atomic-box-compare-and-swap! %repl-rttime-warned-box #f #t))
      (warn-if-zero-rttime-limit! (current-error-port))
      (force-output (current-error-port))))
  #t)

(define (repl-i32-nonneg? x)
  (exact-int-in-range? x 0 %repl-max-i32))

(define (repl-i32-pos? x)
  (exact-int-in-range? x 1 %repl-max-i32))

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

;;; --- Bounded non-blocking per-session outbound write queue ---

(define-record-type <wq-state>
  (%make-wq-state front back count bytes notify-cond closing? closed?)
  wq-state?
  (front wq-st-front)
  (back wq-st-back)
  (count wq-st-count)
  (bytes wq-st-bytes)
  (notify-cond wq-st-notify-cond)
  (closing? wq-st-closing?)
  (closed? wq-st-closed?))

(define-record-type <repl-write-queue>
  (%make-repl-write-queue state-box max-frames max-bytes)
  repl-write-queue?
  (state-box repl-wq-state-box)
  (max-frames repl-wq-max-frames)
  (max-bytes repl-wq-max-bytes))

(define (make-repl-write-queue max-frames max-bytes)
  (%make-repl-write-queue
   (make-atomic-box (%make-wq-state '() '() 0 0 #f #f #f))
   max-frames
   max-bytes))

(define (repl-write-item-bytes item)
  (case (car item)
    ((frame flush-and-close) (bytevector-length (cdr item)))
    ((frame-then-thunk) (bytevector-length (cadr item)))
    (else 0)))

(define (repl-wq-push! wq item)
  (let ((box (repl-wq-state-box wq))
        (max-frames (repl-wq-max-frames wq))
        (max-bytes (repl-wq-max-bytes wq))
        (nbytes (repl-write-item-bytes item))
        (flush-close? (eq? (car item) 'flush-and-close)))
    (let loop ()
      (let ((st (atomic-box-ref box)))
        (cond
         ((or (wq-st-closed? st) (wq-st-closing? st))
          'closed)
         ((or (>= (wq-st-count st) max-frames)
              (> (+ (wq-st-bytes st) nbytes) max-bytes))
          'overflow)
         (else
          (let* ((to-signal (wq-st-notify-cond st))
                 (next (%make-wq-state (wq-st-front st)
                                       (cons item (wq-st-back st))
                                       (+ (wq-st-count st) 1)
                                       (+ (wq-st-bytes st) nbytes)
                                       #f
                                       (or (wq-st-closing? st) flush-close?)
                                       #f)))
            (if (eq? (atomic-box-compare-and-swap! box st next) st)
                (begin
                  (when to-signal
                    (signal-condition! to-signal))
                  'ok)
                (loop)))))))))

(define (repl-wq-pop! wq stop-op)
  (let ((box (repl-wq-state-box wq)))
    (let loop ()
      (let ((st (atomic-box-ref box)))
        (cond
         ((wq-st-closed? st) 'stopped)
         ((or (pair? (wq-st-front st)) (pair? (wq-st-back st)))
          (let* ((front (if (pair? (wq-st-front st))
                            (wq-st-front st)
                            (reverse (wq-st-back st))))
                 (back (if (pair? (wq-st-front st))
                           (wq-st-back st)
                           '()))
                 (item (car front))
                 (rest (cdr front))
                 (next (%make-wq-state rest
                                       back
                                       (- (wq-st-count st) 1)
                                       (- (wq-st-bytes st) (repl-write-item-bytes item))
                                       #f
                                       (wq-st-closing? st)
                                       #f)))
            (if (eq? (atomic-box-compare-and-swap! box st next) st)
                item
                (loop))))
         (else
          (let ((existing (wq-st-notify-cond st)))
            (if existing
                (let ((ev (perform-operation
                           (choice-operation
                            (wrap-operation (wait-operation existing)
                                            (lambda () 'wake))
                            stop-op))))
                  (if (eq? ev 'stopped) 'stopped (loop)))
                (let* ((cvar (make-condition))
                       (next (%make-wq-state '() '() 0 0 cvar
                                             (wq-st-closing? st) #f)))
                  (if (eq? (atomic-box-compare-and-swap! box st next) st)
                      (let ((ev (perform-operation
                                 (choice-operation
                                  (wrap-operation (wait-operation cvar)
                                                  (lambda () 'wake))
                                  stop-op))))
                        (if (eq? ev 'stopped) 'stopped (loop)))
                      (loop)))))))))))

(define (repl-wq-close! wq)
  (let ((box (repl-wq-state-box wq)))
    (let loop ()
      (let ((st (atomic-box-ref box)))
        (unless (wq-st-closed? st)
          (let ((to-signal (wq-st-notify-cond st))
                (next (%make-wq-state '() '() 0 0 #f #t #t)))
            (if (eq? (atomic-box-compare-and-swap! box st next) st)
                (when to-signal
                  (signal-condition! to-signal))
                (loop))))))))
