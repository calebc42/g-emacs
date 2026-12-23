;;; guixmacs --- Fibers-safe S-exp RPC client with single-conclusion teardown
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs repl client)
  #:use-module ((srfi srfi-1) #:select (filter))
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module ((guixmacs kernel raw) #:select (GM_EBADF))
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs kernel reactor)
  #:use-module (guixmacs wire)
  #:use-module (guixmacs rpc)
  #:use-module (guixmacs repl transport)
  ;; INV-B5: strictly lazy Fibers autoloads
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers scheduler) (current-scheduler)
  #:autoload (fibers channels) (make-channel
                                put-operation
                                get-operation)
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:autoload (fibers operations) (choice-operation
                                  wrap-operation
                                  perform-operation)
  #:autoload (fibers timers) (sleep-operation)
  #:export (<repl-client>
            repl-client?
            repl-client-socket-path
            repl-client-open?
            repl-client-server-info
            repl-client-last-error
            repl-client-closed-operation
            repl-connect
            repl-client-close!
            call-with-repl-client
            repl-client-request
            repl-client-notify!
            repl-client-cancel!
            repl-client-ping
            repl-client-rpc-describe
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
            repl-client-shutdown!))

;;; --- <repl-client> record & lifecycle ---

(define-record-type <repl-client>
  (%make-repl-client socket-path sock pending-box next-id-box write-chan
                     closed-box closed-cond server-info-box
                     last-error-box eof-error-box on-error on-notification)
  repl-client?
  (socket-path repl-client-socket-path)
  (sock repl-client-sock)
  (pending-box repl-client-pending-box)
  (next-id-box repl-client-next-id-box)
  (write-chan repl-client-write-chan)
  (closed-box repl-client-closed-box)
  (closed-cond repl-client-closed-cond)
  (server-info-box repl-client-server-info-box)
  (last-error-box repl-client-last-error-box)
  (eof-error-box repl-client-eof-error-box)
  (on-error repl-client-on-error)
  (on-notification repl-client-on-notification))

(define (repl-assert-client who c)
  (unless (repl-client? c)
    (raise-assertion-error who (format #f "expected repl-client, got ~s" c))))

(define (repl-client-open? c)
  (repl-assert-client 'repl-client-open? c)
  (not (atomic-box-ref (repl-client-closed-box c))))

(define (repl-client-server-info c)
  (repl-assert-client 'repl-client-server-info c)
  (atomic-box-ref (repl-client-server-info-box c)))

(define (repl-client-last-error c)
  (repl-assert-client 'repl-client-last-error c)
  (atomic-box-ref (repl-client-last-error-box c)))

(define (repl-client-closed-operation c)
  (repl-assert-client 'repl-client-closed-operation c)
  (wait-operation (repl-client-closed-cond c)))

(define (repl-client-try-register-pending! c id cell)
  (let ((box (repl-client-pending-box c)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (if (or (eq? cur 'closed)
                (atomic-box-ref (repl-client-closed-box c)))
            #f
            (let ((next (cons (cons id cell) cur)))
              (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                  #t
                  (loop))))))))

(define (repl-client-remove-pending! c id)
  (let ((box (repl-client-pending-box c)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (if (not (list? cur))
            #f
            (let ((found #f))
              (let ((next
                     (filter (lambda (p)
                               (if (equal? (car p) id)
                                   (begin
                                     (set! found (cdr p))
                                     #f)
                                   #t))
                             cur)))
                (if (not found)
                    #f
                    (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                        found
                        (loop))))))))))

(define (repl-client-drain-pending! c)
  (let ((prev (atomic-box-swap! (repl-client-pending-box c) 'closed)))
    (if (list? prev)
        (map cdr prev)
        '())))

(define (repl-client-fail-all-pending! c reason)
  (let ((box (repl-client-pending-box c)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (when (and (list? cur) (pair? cur))
          (if (eq? (atomic-box-compare-and-swap! box cur '()) cur)
              (for-each
               (lambda (pair)
                 (let ((cell (cdr pair)))
                   (atomic-box-compare-and-swap! (car cell) #f (err reason))
                   (signal-condition! (cdr cell))))
               cur)
              (loop)))))))

(define (repl-client-record-server-error! c err-obj)
  (atomic-box-set! (repl-client-last-error-box c) err-obj)
  (let ((cb (repl-client-on-error c)))
    (when cb
      (false-if-exception (cb err-obj)))))

(define (repl-client-conclude! c reason)
  (when (not (atomic-box-compare-and-swap! (repl-client-closed-box c) #f reason))
    (let ((waiters (repl-client-drain-pending! c)))
      (for-each
       (lambda (cell)
         (atomic-box-compare-and-swap! (car cell) #f (err reason))
         (signal-condition! (cdr cell)))
       waiters))
    (repl-socket-close! (repl-client-sock c))
    (signal-condition! (repl-client-closed-cond c)))
  #t)

(define %repl-client-flush-timeout-s 0.25)

(define (repl-client-flush-writer! c)
  (when (and (current-scheduler)
             (not (atomic-box-ref (repl-client-closed-box c))))
    (let* ((flushed (make-condition))
           (closed-op (wrap-operation (wait-operation (repl-client-closed-cond c))
                                      (lambda () 'closed)))
           (timeout-op (wrap-operation (sleep-operation %repl-client-flush-timeout-s)
                                       (lambda () 'timeout)))
           (queued (perform-operation
                    (choice-operation
                     (wrap-operation (put-operation (repl-client-write-chan c)
                                                    (cons 'flush flushed))
                                     (lambda () 'queued))
                     closed-op
                     timeout-op))))
      (when (eq? queued 'queued)
        (perform-operation
         (choice-operation (wait-operation flushed)
                           closed-op
                           timeout-op))))))

(define (repl-client-close! c)
  (repl-assert-client 'repl-client-close! c)
  (repl-client-flush-writer! c)
  (repl-client-conclude! c (make-kernel-error 'repl-client-close GM_EBADF "client closed"))
  (ok #t))

(define (repl-client-run-writer! c)
  (let ((sock (repl-client-sock c))
        (ch (repl-client-write-chan c))
        (stop-op (wrap-operation (wait-operation (repl-client-closed-cond c))
                                 (lambda () 'stopped))))
    (let loop ()
      (let ((item (perform-operation (choice-operation (get-operation ch) stop-op))))
        (cond
         ((eq? item 'stopped) #t)
         ((and (pair? item) (eq? (car item) 'flush))
          (signal-condition! (cdr item))
          (loop))
         (else
          (let ((wres (repl-socket-write-all! sock item stop-op)))
            (if (err? wres)
                (repl-client-conclude! c (err-error wres))
                (loop)))))))))

(define (repl-client-deliver-reply! c id result)
  (let ((cell (repl-client-remove-pending! c id)))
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
      (unless (atomic-box-ref (repl-client-closed-box c))
        (let ((r (perform-operation
                  (choice-operation (repl-socket-recv-operation sock buf) stop-op))))
          (cond
           ((eq? r 'stopped) #t)
           ((err? r) (repl-client-conclude! c (err-error r)))
           ((= (ok-value r) 0)
            (let* ((fin (frame-decoder-finish! dec))
                   (eof-err (atomic-box-swap! (repl-client-eof-error-box c) #f))
                   (reason
                    (cond
                     ((err? fin)
                      (let ((e (err-error fin)))
                        (repl-client-record-server-error! c e)
                        e))
                     (eof-err eof-err)
                     (else
                      (make-kernel-error 'repl-recv ECONNRESET "server closed connection")))))
              (repl-client-conclude! c reason)))
           (else
            (frame-decoder-feed! dec buf 0 (ok-value r))
            (let drain ()
              (unless (atomic-box-ref (repl-client-closed-box c))
                (let ((fres (frame-decoder-next! dec)))
                  (cond
                   ((err? fres)
                    (let ((e (err-error fres)))
                      (repl-client-record-server-error! c e)
                      (repl-client-conclude! c e)))
                   ((not (ok-value fres))
                    (recv-loop))
                   (else
                    (let ((mres (decode-rpc-message (ok-value fres))))
                      (cond
                       ((err? mres)
                        (let ((e (err-error mres)))
                          (repl-client-record-server-error! c e)
                          (repl-client-conclude! c e)))
                       ((wire-unknown? (ok-value mres))
                        (drain))
                       (else
                        (let* ((msg (ok-value mres))
                               (tag (car msg))
                               (fields (cdr msg)))
                          (case tag
                            ((response-ok)
                             (atomic-box-set! (repl-client-eof-error-box c) #f)
                             (repl-client-deliver-reply!
                              c (assq-ref fields 'id)
                              (ok (assq-ref fields 'result)))
                             (drain))
                            ((response-err)
                             (let ((rid (assq-ref fields 'id))
                                   (rpc-err (make-rpc-error (assq-ref fields 'code)
                                                            (assq-ref fields 'message)
                                                            #:data (assq-ref fields 'data))))
                               (if rid
                                   (begin
                                     (atomic-box-set! (repl-client-eof-error-box c) #f)
                                     (repl-client-deliver-reply! c rid (err rpc-err)))
                                   (begin
                                     (repl-client-record-server-error! c rpc-err)
                                     (repl-client-fail-all-pending! c rpc-err)))
                               (drain)))
                            ((notification)
                             (let ((nmethod (assq-ref fields 'method))
                                   (nparams (assq-ref fields 'params)))
                               (if (eq? nmethod 'log/error)
                                   (let ((code (assq-ref nparams 'code))
                                         (message (assq-ref nparams 'message))
                                         (data (assq-ref nparams 'data)))
                                     (if (and (integer? code) (exact? code) (string? message))
                                         (let ((rpc-err (make-rpc-error code message #:data data)))
                                           (repl-client-record-server-error! c rpc-err)
                                           (if (or (= code RPC_ERR_FRAME_TOO_LARGE)
                                                   (= code RPC_ERR_OVERLOADED))
                                               (repl-client-conclude! c rpc-err)
                                               (begin
                                                 (atomic-box-set! (repl-client-eof-error-box c)
                                                                  rpc-err)
                                                 (drain))))
                                         (let ((we (make-wire-error
                                                    'invalid-request
                                                    RPC_ERR_INVALID_REQUEST
                                                    "malformed log/error notification")))
                                           (repl-client-record-server-error! c we)
                                           (repl-client-conclude! c we))))
                                   (begin
                                     (let ((cb (repl-client-on-notification c)))
                                       (when cb
                                         (false-if-exception (cb nmethod nparams))))
                                     (drain)))))
                            (else (drain)))))))))))))))))))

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
  (require-fibers-scheduler 'repl-client-notify!)
  (result-and-then
   (encode-rpc-frame (make-rpc-notification method params))
   (lambda (bv) (repl-client-enqueue-frame! c bv))))

(define (repl-client-cancel! c id)
  (repl-assert-client 'repl-client-cancel! c)
  (repl-client-notify! c 'rpc/cancel `((id . ,id))))

(define* (repl-client-request c method #:optional (params '())
                              #:key (cancel-operation #f) (on-id #f))
  (repl-assert-client 'repl-client-request c)
  (require-fibers-scheduler 'repl-client-request)
  (let ((closed (atomic-box-ref (repl-client-closed-box c))))
    (if closed
        (err closed)
        (let* ((id (atomic-next-id! (repl-client-next-id-box c)))
               (reply-box (make-atomic-box #f))
               (reply-cond (make-condition))
               (cell (cons reply-box reply-cond)))
          (when on-id (on-id id))
          (let ((enc (encode-rpc-frame (make-rpc-request id method params))))
            (if (err? enc)
                enc
                (if (not (repl-client-try-register-pending! c id cell))
                    (err (or (atomic-box-ref (repl-client-closed-box c))
                             (make-kernel-error 'repl-send GM_EBADF "client closed")))
                    (let ((qres (repl-client-enqueue-frame! c (ok-value enc))))
                      (if (err? qres)
                          (begin
                            (repl-client-remove-pending! c id)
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
                                      first)))))))))))))

(define* (repl-connect #:optional (socket-path #f)
                       #:key (client-name "guixmacs-client") (hello? #t)
                       (on-error #f) (on-notification #f))
  (require-fibers-scheduler 'repl-connect)
  (when (and on-error (not (procedure? on-error)))
    (raise-assertion-error 'repl-connect
                           (format #f "expected procedure or #f for on-error, got ~s" on-error)))
  (when (and on-notification (not (procedure? on-notification)))
    (raise-assertion-error 'repl-connect
                           (format #f "expected procedure or #f for on-notification, got ~s"
                                   on-notification)))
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
                                        (make-atomic-box '())
                                        (make-atomic-box 0)
                                        (make-channel)
                                        (make-atomic-box #f)
                                        (make-condition)
                                        (make-atomic-box #f)
                                        (make-atomic-box #f)
                                        (make-atomic-box #f)
                                        on-error
                                        on-notification)))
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
                                #:key (client-name "guixmacs-client") (hello? #t)
                                (on-error #f) (on-notification #f))
  (unless (procedure? proc)
    (raise-assertion-error 'call-with-repl-client
                           (format #f "expected procedure, got ~s" proc)))
  (when (and on-error (not (procedure? on-error)))
    (raise-assertion-error 'call-with-repl-client
                           (format #f "expected procedure or #f for on-error, got ~s" on-error)))
  (when (and on-notification (not (procedure? on-notification)))
    (raise-assertion-error 'call-with-repl-client
                           (format #f "expected procedure or #f for on-notification, got ~s"
                                   on-notification)))
  (call-with-managed-resource
   (lambda ()
     (repl-connect socket-path
                   #:client-name client-name
                   #:hello? hello?
                   #:on-error on-error
                   #:on-notification on-notification))
   repl-client-close!
   proc))

;;; --- Typed RPC client convenience wrappers ---

(define (repl-filter-opt-pairs pairs)
  (filter cdr pairs))

(define* (repl-append-eval-opts base #:key
                                (module #f)
                                (optimization-level #f)
                                (whole-unit? 'default)
                                (concurrent? #f)
                                (lane #f))
  (append base
          (if module `((module . ,module)) '())
          (if optimization-level `((optimization-level . ,optimization-level)) '())
          (if (not (eq? whole-unit? 'default)) `((whole-unit? . ,whole-unit?)) '())
          (if concurrent? '((concurrent? . #t)) '())
          (if lane `((lane . ,lane)) '())))

(define* (repl-client-ping c #:key (nonce #f))
  (repl-client-request c 'rpc/ping (if nonce `((nonce . ,nonce)) '())))

(define (repl-client-rpc-describe c)
  (repl-client-request c 'rpc/describe '()))

(define* (repl-client-eval-region c code
                                  #:key (module #f) (filename "repl")
                                  (line 0) (col 0) (capture-output? #t)
                                  (optimization-level #f)
                                  (whole-unit? 'default)
                                  (concurrent? #f) (lane #f)
                                  (cancel-operation #f) (on-id #f))
  (repl-client-request
   c 'eval/region
   (repl-append-eval-opts `((code . ,code)
                            (filename . ,filename)
                            (line . ,line)
                            (col . ,col)
                            (capture-output? . ,capture-output?))
                          #:module module
                          #:optimization-level optimization-level
                          #:whole-unit? whole-unit?
                          #:concurrent? concurrent?
                          #:lane lane)
   #:cancel-operation cancel-operation
   #:on-id on-id))

(define* (repl-client-eval-file-region c path start-line end-line
                                       #:key (module #f) (capture-output? #t)
                                       (optimization-level #f)
                                       (whole-unit? 'default)
                                       (concurrent? #f) (lane #f)
                                       (cancel-operation #f) (on-id #f))
  (repl-client-request
   c 'eval/file-region
   (repl-append-eval-opts `((path . ,path)
                            (start-line . ,start-line)
                            (end-line . ,end-line)
                            (capture-output? . ,capture-output?))
                          #:module module
                          #:optimization-level optimization-level
                          #:whole-unit? whole-unit?
                          #:concurrent? concurrent?
                          #:lane lane)
   #:cancel-operation cancel-operation
   #:on-id on-id))

(define (repl-client-eval-list c)
  (repl-client-request c 'eval/list '()))

(define* (repl-client-set-module! c mod-name
                                  #:key (concurrent? #f) (lane #f)
                                  (cancel-operation #f) (on-id #f))
  (repl-client-request
   c 'module/set
   (repl-append-eval-opts `((module . ,mod-name))
                          #:concurrent? concurrent?
                          #:lane lane)
   #:cancel-operation cancel-operation
   #:on-id on-id))

(define* (repl-client-reload-module! c mod-name #:key (capture-output? #t)
                                     (optimization-level #f)
                                     (whole-unit? 'default)
                                     (concurrent? #f) (lane #f)
                                     (cancel-operation #f) (on-id #f))
  (repl-client-request
   c 'module/reload
   (repl-append-eval-opts `((module . ,mod-name)
                            (capture-output? . ,capture-output?))
                          #:optimization-level optimization-level
                          #:whole-unit? whole-unit?
                          #:concurrent? concurrent?
                          #:lane lane)
   #:cancel-operation cancel-operation
   #:on-id on-id))

(define* (repl-client-load-file! c path #:key (module #f) (capture-output? #t)
                                 (optimization-level #f)
                                 (whole-unit? 'default)
                                 (concurrent? #f) (lane #f)
                                 (cancel-operation #f) (on-id #f))
  (repl-client-request
   c 'file/load
   (repl-append-eval-opts `((path . ,path)
                            (capture-output? . ,capture-output?))
                          #:module module
                          #:optimization-level optimization-level
                          #:whole-unit? whole-unit?
                          #:concurrent? concurrent?
                          #:lane lane)
   #:cancel-operation cancel-operation
   #:on-id on-id))

(define* (repl-client-describe c #:key (target #f) (object-id #f) (symbol #f) (module #f))
  (repl-client-request
   c 'inspect/describe
   (repl-filter-opt-pairs `((target . ,target)
                            (object-id . ,object-id)
                            (symbol . ,symbol)
                            (module . ,module)))))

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
   (append (repl-filter-opt-pairs `((symbol . ,symbol)
                                    (object-id . ,object-id)
                                    (module . ,module)
                                    (context-module . ,context-module)))
           `((excerpt? . ,excerpt?)
             (before . ,before)
             (after . ,after)))))

(define (repl-client-shutdown! c)
  (repl-client-request c 'rpc/shutdown '()))
