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
  #:use-module (guixmacs util)
  #:use-module (guixmacs kernel reactor)
  #:autoload (fibers) (spawn-fiber)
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
  (%make-io-pool raw-box notify-mfd cmd-queue-box cmd-wake-box
                 stop-req-cond stop-done-cond destroyed-cond closed-box)
  io-pool?
  (raw-box io-pool-raw-box)
  (notify-mfd io-pool-notify-mfd)
  (cmd-queue-box io-pool-cmd-queue-box)
  (cmd-wake-box io-pool-cmd-wake-box)
  (stop-req-cond io-pool-stop-req-cond)
  (stop-done-cond io-pool-stop-done-cond)
  (destroyed-cond io-pool-destroyed-cond)
  (closed-box io-pool-closed-box))

(define (io-pool-raw pool)
  (atomic-box-ref (io-pool-raw-box pool)))

(define %io-pool-guardian (make-guardian))

(define (finalize-abandoned-io-pool! p)
  (atomic-box-compare-and-swap! (io-pool-closed-box p) #f 'cancel)
  (atomic-box-set! (io-pool-cmd-queue-box p) 'stopped)
  (let ((raw (atomic-box-swap! (io-pool-raw-box p) #f)))
    (when raw
      (false-if-exception (gm-pool-begin-shutdown! raw #t))))
  (false-if-exception (signal-condition! (io-pool-stop-req-cond p)))
  (false-if-exception (managed-fd-close! (io-pool-notify-mfd p) 'gc-io-pool))
  (false-if-exception (signal-condition! (io-pool-destroyed-cond p))))

;; Non-blocking 3-state after-GC drain: breaks Fibers's
;; fdes-finalizers[notify_fd] -> fd-waiters -> actor-task -> {notify-mfd, raw}
;; root cycle via close-fdes (INV-F2) whenever an <io-pool> is dropped
;; without stop-io-pool!.
(define pump-io-pool-guardian!
  (make-guardian-pump %io-pool-guardian finalize-abandoned-io-pool!))

(register-after-gc-callback! pump-io-pool-guardian!)

;;; --- Caller-side validation helpers ---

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
   ((and (eq? op 'getaddrinfo) (string? payload))
    (err (make-kernel-error op err-code payload)))
   ((and (eq? op 'getaddrinfo) (< err-code 0))
    (err (make-kernel-error op err-code "getaddrinfo failed")))
   (else
    (err (errno->kernel-error op err-code)))))

(define (safe-poll-result->result op err-code payload)
  (with-exception-handler
    (lambda (ex)
      (let ((msg (if (exception-with-message? ex)
                     (exception-message ex)
                     (format #f "~s" ex))))
        (err (make-kernel-error op
                                GM_ECANCELED
                                (format #f "poll result conversion error: ~a" msg)))))
    (lambda ()
      (poll-result->result op err-code payload))
    #:unwind? #t))

(define (spawn-actor! pool)
  (let ((raw-box (io-pool-raw-box pool))
        (notify-mfd (io-pool-notify-mfd pool))
        (cmd-queue-box (io-pool-cmd-queue-box pool))
        (cmd-wake-box (io-pool-cmd-wake-box pool))
        (stop-req-cond (io-pool-stop-req-cond pool))
        (stop-done-cond (io-pool-stop-done-cond pool))
        (closed-box (io-pool-closed-box pool)))
    (spawn-fiber
     (lambda ()
       (let ((waiters (make-hash-table 64))
             (stop-op (wrap-operation (wait-operation stop-req-cond)
                                      (lambda () '(stop))))
             (poll-op
              (wrap-operation
               (make-managed-fd-operation
                notify-mfd
                'read
                'io-pool-poll
                (lambda (_fd)
                  (let ((raw (atomic-box-ref raw-box)))
                    (if (not raw)
                        (err (make-kernel-error 'io-pool-poll GM_ECANCELED "io pool stopped"))
                        (call-with-values (lambda () (gm-pool-poll! raw))
                          (lambda (jid op err-code payload)
                            (if jid
                                (ok (list jid op err-code payload))
                                'would-block)))))))
               (lambda (res) (cons 'poll res)))))
         (define (cancel-reply! op reply)
           (complete-reply!
            reply
            (cons 'result
                  (err (make-kernel-error op GM_ECANCELED "io pool stopped")))))
         (define (submit-one! msg)
           (let* ((op (car msg))
                  (submit-proc (cadr msg))
                  (reply (caddr msg))
                  (raw (atomic-box-ref raw-box)))
             (if (not raw)
                 (cancel-reply! op reply)
                 (let ((sub-res
                        (with-exception-handler
                          (lambda (ex) (cons 'raise ex))
                          (lambda () (cons 'ok (submit-proc raw)))
                          #:unwind? #t)))
                   (if (eq? (car sub-res) 'raise)
                       (complete-reply! reply sub-res)
                       (hashv-set! waiters (cdr sub-res) reply))))))
         (define (take-pending-cmds!)
           (let lp ()
             (let ((cur (atomic-box-ref cmd-queue-box)))
               (if (or (null? cur) (eq? cur 'stopped))
                   '()
                   (let ((prev (atomic-box-compare-and-swap!
                                cmd-queue-box cur '())))
                     (if (eq? prev cur)
                         (reverse cur)
                         (lp)))))))
         (define (cancel-all-and-signal!)
           (let ((rem (atomic-box-swap! cmd-queue-box 'stopped)))
             (when (pair? rem)
               (for-each (lambda (msg) (cancel-reply! (car msg) (caddr msg)))
                         rem)))
           (let ((canceled
                  (cons 'result
                        (err (make-kernel-error 'io-pool
                                                GM_ECANCELED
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
           (let ((rem (atomic-box-swap! cmd-queue-box 'stopped)))
             (when (pair? rem)
               (if (eq? mode 'drain)
                   (for-each submit-one! (reverse rem))
                   (for-each (lambda (msg)
                               (cancel-reply! (car msg) (caddr msg)))
                             rem))))
           (let ((cancel-queued? (not (eq? mode 'drain)))
                 (raw (atomic-box-ref raw-box)))
             (if (not (and raw (gm-pool-begin-shutdown! raw cancel-queued?)))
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
                     (let ((batch (take-pending-cmds!)))
                       (if (pair? batch)
                           (begin
                             (for-each submit-one! batch)
                             (loop))
                           (let ((wake-cvar (make-condition)))
                             (atomic-box-set! cmd-wake-box wake-cvar)
                             (let ((batch2 (take-pending-cmds!)))
                               (if (pair? batch2)
                                   (begin
                                     (for-each submit-one! batch2)
                                     (loop))
                                   (let* ((wake-op
                                           (wrap-operation
                                            (wait-operation wake-cvar)
                                            (lambda () '(wake))))
                                          (ev (perform-operation
                                               (choice-operation stop-op
                                                                 wake-op
                                                                 poll-op))))
                                     (case (car ev)
                                       ((stop)
                                        (drain-loop!
                                         (or (atomic-box-ref closed-box)
                                             'cancel)))
                                       ((wake)
                                        (loop))
                                       ((poll)
                                        (let ((poll-res (cdr ev)))
                                          (if (err? poll-res)
                                              (cancel-all-and-signal!)
                                              (begin
                                                (deliver-poll-result! poll-res)
                                                (loop))))))))))))))))
           #:unwind? #t))))))

;;; --- Pool lifecycle ---

(define* (start-io-pool #:key (threads 4))
  (assert-exact-int-range 'start-io-pool 'threads threads 1 %i32-max)
  (require-fibers-scheduler 'start-io-pool)
  (let ((raw (gm-pool-create threads)))
    (if (integer? raw)
        (err (errno->kernel-error 'io-pool-create raw))
        (let* ((dup-err #f)
               (notify-mfd
                (adopt-managed-fd!
                 (lambda ()
                   (let ((dfd (gm-pool-dup-notify-fd raw)))
                     (when (< dfd 0)
                       (set! dup-err dfd))
                     dfd)))))
          (if dup-err
              (begin
                (gm-pool-destroy! raw)
                (err (errno->kernel-error 'io-pool-create dup-err)))
              (let* ((cmd-queue-box (make-atomic-box '()))
                     (cmd-wake-box (make-atomic-box (make-condition)))
                     (stop-req-cond (make-condition))
                     (stop-done-cond (make-condition))
                     (destroyed-cond (make-condition))
                     (pool (%make-io-pool (make-atomic-box raw)
                                          notify-mfd
                                          cmd-queue-box
                                          cmd-wake-box
                                          stop-req-cond
                                          stop-done-cond
                                          destroyed-cond
                                          (make-atomic-box #f))))
                (%io-pool-guardian pool)
                (spawn-actor! pool)
                (ok pool)))))))

(define* (stop-io-pool! pool #:key (drain? #f))
  (unless (io-pool? pool)
    (raise-assertion-error
     'stop-io-pool!
     (format #f "expected io-pool, got ~s" pool)))
  (require-fibers-scheduler 'stop-io-pool!)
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
            (let ((raw (atomic-box-swap! (io-pool-raw-box pool) #f)))
              (when raw
                (gm-pool-destroy! raw)))
            (let ((res (managed-fd-close!
                        (io-pool-notify-mfd pool)
                        'io-pool-close)))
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

(define (enqueue-pool-cmd! pool msg)
  (let ((box (io-pool-cmd-queue-box pool)))
    (let lp ()
      (let ((cur (atomic-box-ref box)))
        (if (eq? cur 'stopped)
            #f
            (let ((prev (atomic-box-compare-and-swap! box cur (cons msg cur))))
              (if (eq? prev cur)
                  (begin
                    (signal-condition!
                     (atomic-box-ref (io-pool-cmd-wake-box pool)))
                    #t)
                  (lp))))))))

(define (pool-request pool op submit-proc)
  (unless (io-pool? pool)
    (raise-assertion-error
     op
     (format #f "expected io-pool, got ~s" pool)))
  (require-fibers-scheduler op)
  (if (atomic-box-ref (io-pool-closed-box pool))
      (err (make-kernel-error op GM_ECANCELED "io pool stopped"))
      (let ((reply (make-pool-reply)))
        (if (not (enqueue-pool-cmd! pool (list op submit-proc reply)))
            (err (make-kernel-error op GM_ECANCELED "io pool stopped"))
            (let ((res (await-reply reply)))
              ;; Retain `pool' across `await-reply' so `%io-pool-guardian'
              ;; cannot collect an ephemeral pool while a request is in flight.
              (atomic-box-ref (io-pool-closed-box pool))
              (if (eq? (car res) 'raise)
                  (raise-exception (cdr res))
                  (cdr res)))))))

;;; --- Public I/O operations ---

(define* (io-read-file pool path #:key (max-bytes #f))
  (unless (io-pool? pool)
    (raise-assertion-error 'io-read-file (format #f "expected io-pool, got ~s" pool)))
  (let ((c-path (path->c-bytes 'io-read-file path)))
    (when max-bytes
      (assert-exact-int-range 'io-read-file 'max-bytes max-bytes 0 %u64-max))
    (pool-request pool 'read-file
                  (lambda (raw)
                    (gm-pool-submit-read-file! raw c-path max-bytes)))))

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
         (len (validate-bv-slice 'io-write-file bv start count)))
    (pool-request pool 'write-file
                  (lambda (raw)
                    (gm-pool-submit-write-file! raw
                                                c-path bv start len atomic?)))))

(define* (io-stat pool path #:key (follow-links? #t))
  (unless (io-pool? pool)
    (raise-assertion-error 'io-stat (format #f "expected io-pool, got ~s" pool)))
  (let ((c-path (path->c-bytes 'io-stat path)))
    (pool-request pool 'stat
                  (lambda (raw)
                    (gm-pool-submit-stat! raw c-path follow-links?)))))

(define* (io-readdir pool path #:key (max-bytes #f))
  (unless (io-pool? pool)
    (raise-assertion-error 'io-readdir (format #f "expected io-pool, got ~s" pool)))
  (let ((c-path (path->c-bytes 'io-readdir path)))
    (when max-bytes
      (assert-exact-int-range 'io-readdir 'max-bytes max-bytes 0 %u64-max))
    (pool-request pool 'readdir
                  (lambda (raw)
                    (gm-pool-submit-readdir! raw c-path max-bytes)))))

(define* (io-getaddrinfo pool host #:key (service #f))
  (unless (io-pool? pool)
    (raise-assertion-error 'io-getaddrinfo (format #f "expected io-pool, got ~s" pool)))
  (assert-nul-free-string 'io-getaddrinfo 'host host)
  (when service
    (assert-nul-free-string 'io-getaddrinfo 'service service))
  (pool-request pool 'getaddrinfo
                (lambda (raw)
                  (gm-pool-submit-getaddrinfo! raw host service))))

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
                  (lambda (raw)
                    (gm-pool-submit-fsync! raw c-target)))))

(define (io-sleep-us pool usec)
  (unless (io-pool? pool)
    (raise-assertion-error 'io-sleep-us (format #f "expected io-pool, got ~s" pool)))
  (assert-exact-int-range 'io-sleep-us 'usec usec 0 %u64-max)
  (pool-request pool 'sleep-us
                (lambda (raw)
                  (gm-pool-submit-sleep-us! raw usec))))
