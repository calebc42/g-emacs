;;; guixmacs --- Single-Fiber CML actor wrapper around C11 I/O worker pool
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs kernel pool)
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs kernel reactor)
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers scheduler) (current-scheduler)
  #:autoload (fibers channels) (make-channel get-operation put-operation)
  #:autoload (fibers conditions) (make-condition signal-condition! wait-operation)
  #:autoload (fibers operations) (choice-operation wrap-operation perform-operation)
  #:export (<io-stat>
            io-stat?
            io-stat-size
            io-stat-mode
            io-stat-mtime-sec
            io-stat-mtime-nsec
            io-stat-type
            <io-pool>
            io-pool?
            start-io-pool
            stop-io-pool!
            with-io-pool
            io-read-file
            io-write-file
            io-stat
            io-readdir
            io-getaddrinfo
            io-fsync
            io-sleep-us))

(define %ecanceled 125)
(define %u64-max (- (ash 1 64) 1))
(define %i32-max (- (ash 1 31) 1))

(define-record-type <io-stat>
  (%make-io-stat size mode mtime-sec mtime-nsec type)
  io-stat?
  (size io-stat-size)
  (mode io-stat-mode)
  (mtime-sec io-stat-mtime-sec)
  (mtime-nsec io-stat-mtime-nsec)
  (type io-stat-type))

;; C pool.c packs #(size mtime-sec mtime-nsec mode type)
(define (vector->io-stat vec)
  (%make-io-stat (vector-ref vec 0)   ; size
                 (vector-ref vec 3)   ; mode
                 (vector-ref vec 1)   ; mtime-sec
                 (vector-ref vec 2)   ; mtime-nsec
                 (vector-ref vec 4))) ; type

;; Non-blocking single-shot reply cell so the actor can NEVER block
;; waiting on a slow or aborted caller fiber.
(define-record-type <pool-reply>
  (%make-pool-reply val-box cond)
  pool-reply?
  (val-box pool-reply-val-box)
  (cond pool-reply-cond))

(define (make-pool-reply)
  (%make-pool-reply (make-atomic-box #f) (make-condition)))

(define (complete-reply! reply val)
  (atomic-box-set! (pool-reply-val-box reply) val)
  (signal-condition! (pool-reply-cond reply)))

(define (await-reply reply)
  (perform-operation (wait-operation (pool-reply-cond reply)))
  (atomic-box-ref (pool-reply-val-box reply)))

(define-record-type <io-pool>
  (%make-io-pool raw notify-mfd cmd-ch stop-req-cond stop-done-cond destroyed-cond closed-box)
  io-pool?
  (raw io-pool-raw)
  (notify-mfd io-pool-notify-mfd)
  (cmd-ch io-pool-cmd-ch)
  (stop-req-cond io-pool-stop-req-cond)
  (stop-done-cond io-pool-stop-done-cond)
  (destroyed-cond io-pool-destroyed-cond)
  (closed-box io-pool-closed-box))

;;; --- Caller-side validation helpers ---

(define (assert-exact-int-range who name val lo hi)
  (unless (and (integer? val) (exact? val) (>= val lo) (<= val hi))
    (raise-assertion-error
     who
     (format #f "~a must be an exact integer in [~a, ~a], got ~s"
             name lo hi val))))

(define (assert-nul-free-string who name val)
  (unless (string? val)
    (raise-assertion-error
     who
     (format #f "~a must be a string, got ~s" name val)))
  (when (string-index val #\nul)
    (raise-assertion-error
     who
     (format #f "~a contains NUL character" name))))

(define (path->c-bytes who path)
  (cond
   ((os-path? path) (%os-path-bytes path))
   ((string? path)
    (when (string-index path #\nul)
      (raise-assertion-error who "path string contains NUL character"))
    (%os-path-bytes (string->os-path path)))
   (else
    (raise-assertion-error
     who
     (format #f "expected os-path or string, got ~s" path)))))

;;; --- Single-Fiber CML actor (multiplexes stop, cmd-ch, and notify_fd) ---

(define (poll-result->result op err-code payload)
  (cond
   ((= err-code 0)
    (case op
      ((stat) (ok (vector->io-stat payload)))
      ((readdir) (ok (map %bytevector->os-path/owned payload)))
      (else (ok payload))))
   ((eq? op 'getaddrinfo)
    (err (make-kernel-error op
                            err-code
                            (if (string? payload)
                                payload
                                "getaddrinfo failed"))))
   (else
    (err (errno->kernel-error op err-code)))))

(define (safe-poll-result->result op err-code payload)
  (with-exception-handler
    (lambda (ex)
      (let ((msg (if (exception-with-message? ex)
                     (exception-message ex)
                     (format #f "~s" ex))))
        (err (make-kernel-error op
                                %ecanceled
                                (format #f "poll result conversion error: ~a" msg)))))
    (lambda ()
      (poll-result->result op err-code payload))
    #:unwind? #t))

(define (spawn-actor! pool)
  (let ((raw (io-pool-raw pool))
        (notify-mfd (io-pool-notify-mfd pool))
        (cmd-ch (io-pool-cmd-ch pool))
        (stop-req-cond (io-pool-stop-req-cond pool))
        (stop-done-cond (io-pool-stop-done-cond pool))
        (closed-box (io-pool-closed-box pool)))
    (spawn-fiber
     (lambda ()
       (let ((waiters (make-hash-table 64))
             (stop-op (wrap-operation (wait-operation stop-req-cond)
                                      (lambda () '(stop))))
             (cmd-op (wrap-operation (get-operation cmd-ch)
                                     (lambda (msg) (cons 'cmd msg))))
             (poll-op
              (wrap-operation
               (make-managed-fd-operation
                notify-mfd
                'read
                'io-pool-poll
                (lambda (_fd)
                  (call-with-values (lambda () (gm-pool-poll! raw))
                    (lambda (jid op err-code payload)
                      (if jid
                          (ok (list jid op err-code payload))
                          'would-block)))))
               (lambda (res) (cons 'poll res)))))
         (let ((choice-op (choice-operation stop-op cmd-op poll-op)))
           (define (cancel-all-and-signal!)
             (let ((canceled
                    (cons 'result
                          (err (make-kernel-error 'io-pool
                                                  %ecanceled
                                                  "io pool stopped")))))
               (hash-for-each
                (lambda (_jid reply)
                  (complete-reply! reply canceled))
                waiters)
               (hash-clear! waiters)
               (signal-condition! stop-done-cond)))
           (define (deliver-poll-result! poll-res)
             (let* ((item (ok-value poll-res))
                    (jid (car item))
                    (op (cadr item))
                    (err-code (caddr item))
                    (payload (cadddr item))
                    (reply (hashv-ref waiters jid)))
               (when reply
                 (hashv-remove! waiters jid)
                 (complete-reply!
                  reply
                  (cons 'result
                        (safe-poll-result->result op err-code payload))))))
           (define (drain-loop! mode)
             (let ((cancel-queued? (not (eq? mode 'drain))))
               (if (not (gm-pool-begin-shutdown! raw cancel-queued?))
                   (cancel-all-and-signal!)
                   (let dloop ()
                     (if (= (hash-count (const #t) waiters) 0)
                         (signal-condition! stop-done-cond)
                         (let* ((ev (perform-operation poll-op))
                                (poll-res (cdr ev)))
                           (if (err? poll-res)
                               (cancel-all-and-signal!)
                               (begin
                                 (deliver-poll-result! poll-res)
                                 (dloop)))))))))
           (with-exception-handler
             (lambda (_ex)
               (cancel-all-and-signal!))
             (lambda ()
               (let loop ()
                 (let ((mode (atomic-box-ref closed-box)))
                   (if mode
                       (drain-loop! mode)
                       (let ((ev (perform-operation choice-op)))
                         (case (car ev)
                           ((stop)
                            (drain-loop! (or (atomic-box-ref closed-box) 'cancel)))
                           ((cmd)
                            (let* ((msg (cdr ev))
                                   (op (cadr msg))
                                   (submit-thunk (caddr msg))
                                   (reply (cadddr msg))
                                   (cur-mode (atomic-box-ref closed-box)))
                              (if cur-mode
                                  (begin
                                    (complete-reply!
                                     reply
                                     (cons 'result
                                           (err (make-kernel-error op
                                                                   %ecanceled
                                                                   "io pool stopped"))))
                                    (drain-loop! cur-mode))
                                  (let ((sub-res
                                         (with-exception-handler
                                           (lambda (ex) (cons 'raise ex))
                                           (lambda () (cons 'ok (submit-thunk)))
                                           #:unwind? #t)))
                                    (if (eq? (car sub-res) 'raise)
                                        (complete-reply! reply sub-res)
                                        (hashv-set! waiters (cdr sub-res) reply))
                                    (loop)))))
                           ((poll)
                            (let ((poll-res (cdr ev)))
                              (if (err? poll-res)
                                  (cancel-all-and-signal!)
                                  (begin
                                    (deliver-poll-result! poll-res)
                                    (loop)))))))))))
             #:unwind? #t)))))))

;;; --- Pool lifecycle ---

(define* (start-io-pool #:key (threads 4))
  (assert-exact-int-range 'start-io-pool 'threads threads 1 %i32-max)
  (unless (current-scheduler)
    (raise-assertion-error
     'start-io-pool
     "must be called inside a Fibers scheduler"))
  (let ((raw (gm-pool-create threads)))
    (if (integer? raw)
        (err (errno->kernel-error 'io-pool-create raw))
        (let* ((notify-mfd (make-managed-fd (gm-pool-notify-fd raw) #:guarded? #f))
               (cmd-ch (make-channel))
               (stop-req-cond (make-condition))
               (stop-done-cond (make-condition))
               (destroyed-cond (make-condition))
               (pool (%make-io-pool raw
                                    notify-mfd
                                    cmd-ch
                                    stop-req-cond
                                    stop-done-cond
                                    destroyed-cond
                                    (make-atomic-box #f))))
          (spawn-actor! pool)
          (ok pool)))))

(define* (stop-io-pool! pool #:key (drain? #f))
  (unless (io-pool? pool)
    (raise-assertion-error
     'stop-io-pool!
     (format #f "expected io-pool, got ~s" pool)))
  (unless (current-scheduler)
    (raise-assertion-error
     'stop-io-pool!
     "must be called inside a Fibers scheduler"))
  (let ((destroyed-cond (io-pool-destroyed-cond pool))
        (mode (if drain? 'drain 'cancel)))
    (if (atomic-box-compare-and-swap! (io-pool-closed-box pool) #f mode)
        (begin
          (perform-operation (wait-operation destroyed-cond))
          (ok #t))
        (with-exception-handler
          (lambda (ex)
            (signal-condition! destroyed-cond)
            (raise-exception ex))
          (lambda ()
            (signal-condition! (io-pool-stop-req-cond pool))
            (perform-operation (wait-operation (io-pool-stop-done-cond pool)))
            (let ((res (managed-fd-close!
                        (io-pool-notify-mfd pool)
                        'io-pool-close
                        #:before-close
                        (lambda (_fd)
                          (gm-pool-destroy-detach-fd! (io-pool-raw pool))))))
              (signal-condition! destroyed-cond)
              res))
          #:unwind? #t))))

(define* (with-io-pool proc #:key (threads 4))
  (unless (procedure? proc)
    (raise-assertion-error
     'with-io-pool
     (format #f "expected procedure, got ~s" proc)))
  (result-match (start-io-pool #:threads threads)
    ((err e) (err e))
    ((ok pool)
     (let ((cleaned? #f))
       (define (cleanup!)
         (unless cleaned?
           (set! cleaned? #t)
           (stop-io-pool! pool)))
       (let ((res (with-exception-handler
                    (lambda (ex)
                      (cleanup!)
                      (raise-exception ex))
                    (lambda () (proc pool))
                    #:unwind? #t)))
         (cleanup!)
         res)))))

(define (pool-request pool op submit-thunk)
  (unless (io-pool? pool)
    (raise-assertion-error
     op
     (format #f "expected io-pool, got ~s" pool)))
  (unless (current-scheduler)
    (raise-assertion-error
     op
     "must be called inside a Fibers scheduler"))
  (if (atomic-box-ref (io-pool-closed-box pool))
      (err (make-kernel-error op %ecanceled "io pool stopped"))
      (let* ((reply (make-pool-reply))
             (sent?
              (perform-operation
               (choice-operation
                (wrap-operation
                 (put-operation (io-pool-cmd-ch pool)
                                (list 'submit op submit-thunk reply))
                 (lambda () #t))
                (wrap-operation
                 (wait-operation (io-pool-stop-req-cond pool))
                 (lambda () #f))
                (wrap-operation
                 (wait-operation (io-pool-stop-done-cond pool))
                 (lambda () #f))))))
        (if (not sent?)
            (err (make-kernel-error op %ecanceled "io pool stopped"))
            (let ((res (await-reply reply)))
              (if (eq? (car res) 'raise)
                  (raise-exception (cdr res))
                  (cdr res)))))))

;;; --- Public I/O operations ---

(define* (io-read-file pool path #:key (max-bytes 0))
  (unless (io-pool? pool)
    (raise-assertion-error 'io-read-file (format #f "expected io-pool, got ~s" pool)))
  (let ((c-path (path->c-bytes 'io-read-file path)))
    (assert-exact-int-range 'io-read-file 'max-bytes max-bytes 0 %u64-max)
    (pool-request pool 'read-file
                  (lambda ()
                    (gm-pool-submit-read-file! (io-pool-raw pool) c-path max-bytes)))))

(define* (io-write-file pool path data #:key (start 0) (count #f) (atomic? #f))
  "Write DATA (bytevector or string encoded as UTF-8) to PATH.
START and COUNT are byte offsets into the encoded bytevector."
  (unless (io-pool? pool)
    (raise-assertion-error 'io-write-file (format #f "expected io-pool, got ~s" pool)))
  (let* ((c-path (path->c-bytes 'io-write-file path))
         (bv (cond
              ((bytevector? data) data)
              ((string? data) (string->utf8 data))
              (else
               (raise-assertion-error
                'io-write-file
                (format #f "expected bytevector or string, got ~s" data)))))
         (blen (bytevector-length bv)))
    (assert-exact-int-range 'io-write-file 'start start 0 blen)
    (let* ((avail (- blen start))
           (len (if count
                    (begin
                      (assert-exact-int-range 'io-write-file 'count count 0 avail)
                      count)
                    avail)))
      (pool-request pool 'write-file
                    (lambda ()
                      (gm-pool-submit-write-file! (io-pool-raw pool)
                                                  c-path bv start len atomic?))))))

(define* (io-stat pool path #:key (follow-links? #t))
  (unless (io-pool? pool)
    (raise-assertion-error 'io-stat (format #f "expected io-pool, got ~s" pool)))
  (let ((c-path (path->c-bytes 'io-stat path)))
    (pool-request pool 'stat
                  (lambda ()
                    (gm-pool-submit-stat! (io-pool-raw pool) c-path follow-links?)))))

(define (io-readdir pool path)
  (unless (io-pool? pool)
    (raise-assertion-error 'io-readdir (format #f "expected io-pool, got ~s" pool)))
  (let ((c-path (path->c-bytes 'io-readdir path)))
    (pool-request pool 'readdir
                  (lambda ()
                    (gm-pool-submit-readdir! (io-pool-raw pool) c-path)))))

(define* (io-getaddrinfo pool host #:key (service #f))
  (unless (io-pool? pool)
    (raise-assertion-error 'io-getaddrinfo (format #f "expected io-pool, got ~s" pool)))
  (assert-nul-free-string 'io-getaddrinfo 'host host)
  (when service
    (assert-nul-free-string 'io-getaddrinfo 'service service))
  (pool-request pool 'getaddrinfo
                (lambda ()
                  (gm-pool-submit-getaddrinfo! (io-pool-raw pool) host service))))

(define (io-fsync pool target)
  (unless (io-pool? pool)
    (raise-assertion-error 'io-fsync (format #f "expected io-pool, got ~s" pool)))
  (let ((c-target
         (cond
          ((and (integer? target) (exact? target))
           (assert-exact-int-range 'io-fsync 'fd target 0 %i32-max)
           target)
          ((or (os-path? target) (string? target))
           (path->c-bytes 'io-fsync target))
          (else
           (raise-assertion-error
            'io-fsync
            (format #f "expected exact fd integer, os-path, or string, got ~s"
                    target))))))
    (pool-request pool 'fsync
                  (lambda ()
                    (gm-pool-submit-fsync! (io-pool-raw pool) c-target)))))

(define (io-sleep-us pool usec)
  (unless (io-pool? pool)
    (raise-assertion-error 'io-sleep-us (format #f "expected io-pool, got ~s" pool)))
  (assert-exact-int-range 'io-sleep-us 'usec usec 0 %u64-max)
  (pool-request pool 'sleep-us
                (lambda ()
                  (gm-pool-submit-sleep-us! (io-pool-raw pool) usec))))
