;;; guixmacs --- Pure-Guile Fibers-integrated Concurrent ML event reactor
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs kernel reactor)
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 threads)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:autoload (fibers scheduler) (current-scheduler
                                 suspend-current-task
                                 schedule-task-when-fd-readable
                                 schedule-task-when-fd-writable
                                 cancel-fd-waiter)
  #:autoload (fibers operations) (make-base-operation/internal
                                  wrap-operation
                                  choice-operation
                                  perform-operation)
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:export (await-fd-readable
            await-fd-writable
            close-fd!
            ;; close-safe, GC-guarded managed FD spine & CML primitives
            <managed-fd>
            make-managed-fd
            managed-fd?
            managed-fd-fd
            with-managed-fd
            make-managed-fd-operation
            managed-fd-readable-operation
            managed-fd-writable-operation
            managed-fd-await-readable
            managed-fd-await-writable
            managed-fd-close!
            ;; eventfd
            <event-signal>
            make-event-signal
            event-signal?
            event-signal-fd
            event-signal!
            event-signal-drain!
            event-signal-operation
            await-event-signal
            close-event-signal!
            call-with-event-signal
            ;; timerfd
            <monotonic-timer>
            make-monotonic-timer
            monotonic-timer?
            timer-fd
            timer-arm-ns!
            timer-arm-ms!
            timer-disarm!
            timer-operation
            await-timer
            close-timer!
            call-with-monotonic-timer
            ;; signalfd
            <signal-info>
            signal-info?
            signal-info-signo
            signal-info-pid
            signal-info-status
            <signal-watcher>
            make-signal-watcher
            signal-watcher?
            signal-watcher-fd
            signal-watcher-read!
            signal-watcher-operation
            await-signal
            close-signal-watcher!
            call-with-signal-watcher
            ;; epoll multiplexer
            <fd-multiplexer>
            make-fd-multiplexer
            fd-multiplexer?
            mux-fd
            mux-capacity
            mux-add!
            mux-mod!
            mux-del!
            mux-poll-ready!
            mux-ready-operation
            await-mux-ready
            mux-ready-fd
            mux-ready-events
            close-fd-multiplexer!
            call-with-fd-multiplexer))

(define %ebadf 9)

(define (require-scheduler who)
  (let ((sched (current-scheduler)))
    (unless sched
      (raise-assertion-error who "must be called inside a Fibers scheduler"))
    sched))

(define (await-fd-readable fd)
  (require-scheduler 'await-fd-readable)
  (suspend-current-task
   (lambda (sched task)
     (schedule-task-when-fd-readable sched fd task))))

(define (await-fd-writable fd)
  (require-scheduler 'await-fd-writable)
  (suspend-current-task
   (lambda (sched task)
     (schedule-task-when-fd-writable sched fd task))))

(define* (close-fd! fd #:optional (op 'close-fd))
  "Close raw file descriptor FD via Guile's `close-fdes', running Guile's
fdes-finalizers (including Fibers's scheduler-fd-waiters cleanup) BEFORE
closing the OS descriptor."
  (if (< fd 0)
      (ok #t)
      (catch 'system-error
        (lambda ()
          (close-fdes fd)
          (ok #t))
        (lambda args
          (err (errno->kernel-error op (system-error-errno args)))))))

(define (rc->ok-or-err op rc)
  (if (< rc 0)
      (err (errno->kernel-error op rc))
      (ok #t)))

;;; --- Close-safe, GC-guarded <managed-fd> spine ---

(define-record-type <managed-fd>
  (%make-managed-fd lock raw-fd fd-box close-box before-close)
  managed-fd?
  (lock managed-fd-lock)
  (raw-fd managed-fd-raw-fd set-managed-fd-raw-fd!)
  (fd-box managed-fd-fd-box)
  (close-box managed-fd-close-box)
  (before-close managed-fd-before-close))

(define %managed-fd-guardian (make-guardian))
(define %pumping-managed-fd-guardian? (make-atomic-box #f))

(define (pump-managed-fd-guardian!)
  ;; Runs inside Guile 3.0 after-gc-hook or Guile 4.0 add-after-gc-callback!:
  ;; MUST NEVER touch suspendable ports or suspend a fiber.
  (when (not (atomic-box-compare-and-swap! %pumping-managed-fd-guardian? #f #t))
    (dynamic-wind
      (lambda () #f)
      (lambda ()
        (let loop ()
          (let ((mfd (%managed-fd-guardian)))
            (when mfd
              (false-if-exception (managed-fd-close! mfd 'gc-managed-fd))
              (loop)))))
      (lambda ()
        (atomic-box-set! %pumping-managed-fd-guardian? #f)))))

;; Portable Guile 4.0 (Whippet) / Guile 3.0 (BDW-GC) after-GC registration
;; without triggering -Wunbound-variable on either matrix cell.
(let* ((guile-mod (resolve-module '(guile)))
       (add-after-gc (and (module-bound? guile-mod 'add-after-gc-callback!)
                          (module-ref guile-mod 'add-after-gc-callback!))))
  (cond
   (add-after-gc
    (add-after-gc pump-managed-fd-guardian!))
   ((module-bound? guile-mod 'after-gc-hook)
    (add-hook! (module-ref guile-mod 'after-gc-hook) pump-managed-fd-guardian!))))

(define* (make-managed-fd fd #:key (guarded? #t) (before-close #f))
  (let ((mfd (%make-managed-fd (make-mutex)
                               fd
                               (make-atomic-box fd)
                               (make-atomic-box #f)
                               before-close)))
    (when (and guarded? (>= fd 0))
      (%managed-fd-guardian mfd))
    mfd))

(define (managed-fd-fd mfd)
  (atomic-box-ref (managed-fd-fd-box mfd)))

(define (with-managed-fd mfd closed-thunk proc)
  ;; `proc' MUST be strictly non-blocking and never suspend a fiber.
  (with-mutex (managed-fd-lock mfd)
    (let ((fd (managed-fd-raw-fd mfd)))
      (if (< fd 0)
          (closed-thunk)
          (proc fd)))))

(define (managed-fd-ensure-close-cond! mfd)
  (let* ((box (managed-fd-close-box mfd))
         (st (atomic-box-ref box)))
    (cond
     ((eq? st 'closed) #f)
     (st st)
     (else
      (let* ((cvar (make-condition))
             (prev (atomic-box-compare-and-swap! box #f cvar)))
        (cond
         ((not prev) cvar)
         ((eq? prev 'closed) #f)
         (else prev)))))))

(define* (managed-fd-close! mfd #:optional (op 'close-fd) #:key (before-close #f))
  ;; Lock-free fast path for redundant closes and already-closed GC sweeps.
  (if (< (atomic-box-ref (managed-fd-fd-box mfd)) 0)
      (ok #t)
      (call-with-values
          (lambda ()
            (with-mutex (managed-fd-lock mfd)
              (let ((fd (atomic-box-swap! (managed-fd-fd-box mfd) -1)))
                (if (< fd 0)
                    (values (ok #t) #f)
                    (begin
                      (set-managed-fd-raw-fd! mfd -1)
                      (let* ((prev-cond (atomic-box-swap! (managed-fd-close-box mfd) 'closed))
                             (hook (or before-close (managed-fd-before-close mfd)))
                             (target-fd (if hook (hook fd) fd))
                             (res (if (>= target-fd 0)
                                      (close-fd! target-fd op)
                                      (ok #t))))
                        (values res prev-cond)))))))
        (lambda (res prev-cond)
          ;; Signal OUTSIDE lock to prevent recursive mutex acquisition via nack.
          (when (and prev-cond (not (eq? prev-cond 'closed)))
            (signal-condition! prev-cond))
          res))))

;;; --- Composable Fibers CML operations on <managed-fd> ---

(define (make-ready-operation thunk)
  (make-base-operation/internal #f
                                (lambda () thunk)
                                (lambda (_flag _sched _resume) #f)
                                #f))

(define (make-managed-fd-operation mfd direction op-name try-fd)
  "Construct a composable Fibers CML operation over managed FD MFD.
DIRECTION is 'read or 'write.  TRY-FD receives the live OS fd while holding
`managed-fd-lock' and MUST be strictly non-blocking, returning 'would-block
when not ready or any other value (typically `(ok ...)' or `(err ...)') when
completed.  Uses Parallel CML 'W -> 'C -> 'S (with 'C -> 'W rollback on
spurious wakeups) so unselected `choice-operation' branches never drain MFD."
  (define schedule-fn
    (if (eq? direction 'read)
        schedule-task-when-fd-readable
        schedule-task-when-fd-writable))
  (define (closed-err)
    (err (errno->kernel-error op-name %ebadf)))
  (define (try-now)
    (with-managed-fd mfd closed-err try-fd))
  (let ((expected-fd (managed-fd-fd mfd)))
    (if (< expected-fd 0)
        (make-ready-operation closed-err)
        (let ((cvar (managed-fd-ensure-close-cond! mfd)))
          (if (not cvar)
              (make-ready-operation closed-err)
              (let* ((sched+task (make-atomic-box #f))
                     (fd-op
                      (make-base-operation/internal
                       #f
                       ;; TRY phase: reset nack state for safe sequential reuse,
                       ;; then poll/consume non-blockingly.
                       (lambda ()
                         (atomic-box-set! sched+task #f)
                         (let ((res (try-now)))
                           (if (eq? res 'would-block)
                               #f
                               (lambda () res))))
                       ;; BLOCK phase:
                       (lambda (flag sched resume)
                         (unless sched
                           (require-scheduler op-name))
                         (letrec* ((commit
                                    (lambda ()
                                      (atomic-box-compare-and-swap! sched+task entry #f)
                                      (let lp ()
                                        (let ((s (atomic-box-compare-and-swap! flag 'W 'C)))
                                          (cond
                                           ((eq? s 'W)
                                            (let ((res (try-now)))
                                              (cond
                                               ((eq? res 'would-block)
                                                (atomic-box-set! flag 'W)
                                                (arm!))
                                               (else
                                                (atomic-box-set! flag 'S)
                                                (resume (lambda () res))))))
                                           ((eq? s 'C) (lp))
                                           (else #f))))))
                                   (entry (cons sched commit))
                                   (arm!
                                    (lambda ()
                                      (unless (eq? (atomic-box-ref sched+task) 'nacked)
                                        (with-mutex (managed-fd-lock mfd)
                                          (let ((cur-fd (managed-fd-raw-fd mfd)))
                                            (when (and (>= cur-fd 0) (= cur-fd expected-fd))
                                              (schedule-fn sched cur-fd commit)
                                              (when (eq? (atomic-box-compare-and-swap!
                                                          sched+task #f entry)
                                                         'nacked)
                                                (cancel-fd-waiter sched cur-fd commit)))))))))
                           (arm!)))
                       ;; NACK phase:
                       (lambda ()
                         (let ((prev (atomic-box-swap! sched+task 'nacked)))
                           (when (and (pair? prev)
                                      (= (managed-fd-fd mfd) expected-fd))
                             (with-mutex (managed-fd-lock mfd)
                               (let ((cur-fd (managed-fd-raw-fd mfd)))
                                 (when (and (>= cur-fd 0) (= cur-fd expected-fd))
                                   (cancel-fd-waiter (car prev) cur-fd (cdr prev))))))))))
                     (close-op
                      (wrap-operation (wait-operation cvar) closed-err)))
                (choice-operation fd-op close-op)))))))

(define (make-managed-fd-ready-operation mfd direction op-name)
  (define schedule-fn
    (if (eq? direction 'read)
        schedule-task-when-fd-readable
        schedule-task-when-fd-writable))
  (let ((expected-fd (managed-fd-fd mfd)))
    (if (< expected-fd 0)
        (make-ready-operation (lambda () #f))
        (let ((cvar (managed-fd-ensure-close-cond! mfd)))
          (if (not cvar)
              (make-ready-operation (lambda () #f))
              (let* ((sched+task (make-atomic-box #f))
                     (fd-op
                      (make-base-operation/internal
                       #f
                       (lambda ()
                         (atomic-box-set! sched+task #f)
                         (if (< (managed-fd-fd mfd) 0)
                             (lambda () #f)
                             #f))
                       (lambda (flag sched resume)
                         (unless sched
                           (require-scheduler op-name))
                         (letrec* ((commit
                                    (lambda ()
                                      (atomic-box-compare-and-swap! sched+task entry #f)
                                      (let lp ()
                                        (let ((s (atomic-box-compare-and-swap! flag 'W 'S)))
                                          (cond
                                           ((eq? s 'W)
                                            (let ((open? (>= (managed-fd-fd mfd) 0)))
                                              (resume (lambda () open?))))
                                           ((eq? s 'C) (lp))
                                           (else #f))))))
                                   (entry (cons sched commit)))
                           (unless (eq? (atomic-box-ref sched+task) 'nacked)
                             (with-mutex (managed-fd-lock mfd)
                               (let ((cur-fd (managed-fd-raw-fd mfd)))
                                 (when (and (>= cur-fd 0) (= cur-fd expected-fd))
                                   (schedule-fn sched cur-fd commit)
                                   (when (eq? (atomic-box-compare-and-swap!
                                               sched+task #f entry)
                                              'nacked)
                                     (cancel-fd-waiter sched cur-fd commit))))))))
                       (lambda ()
                         (let ((prev (atomic-box-swap! sched+task 'nacked)))
                           (when (and (pair? prev)
                                      (= (managed-fd-fd mfd) expected-fd))
                             (with-mutex (managed-fd-lock mfd)
                               (let ((cur-fd (managed-fd-raw-fd mfd)))
                                 (when (and (>= cur-fd 0) (= cur-fd expected-fd))
                                   (cancel-fd-waiter (car prev) cur-fd (cdr prev))))))))))
                     (close-op
                      (wrap-operation (wait-operation cvar) (lambda () #f))))
                (choice-operation fd-op close-op)))))))

(define (managed-fd-readable-operation mfd)
  (make-managed-fd-ready-operation mfd 'read 'managed-fd-readable-operation))

(define (managed-fd-writable-operation mfd)
  (make-managed-fd-ready-operation mfd 'write 'managed-fd-writable-operation))

(define (managed-fd-await-readable mfd)
  (require-scheduler 'managed-fd-await-readable)
  (perform-operation (managed-fd-readable-operation mfd)))

(define (managed-fd-await-writable mfd)
  (require-scheduler 'managed-fd-await-writable)
  (perform-operation (managed-fd-writable-operation mfd)))

;;; --- Fibers-safe scoped cleanup helper (never uses dynamic-wind) ---

(define (call-with-managed-resource make-res close-res proc)
  (result-match (make-res)
    ((err e) (err e))
    ((ok obj)
     (let ((closed? #f))
       (define (cleanup!)
         (unless closed?
           (set! closed? #t)
           (close-res obj)))
       (let ((res (with-exception-handler
                    (lambda (ex)
                      (cleanup!)
                      (raise-exception ex))
                    (lambda () (proc obj))
                    #:unwind? #t)))
         (cleanup!)
         res)))))

;;; --- eventfd ---

(define-record-type <event-signal>
  (%make-event-signal mfd)
  event-signal?
  (mfd event-signal-mfd))

(define (event-signal-fd ev)
  (managed-fd-fd (event-signal-mfd ev)))

(define* (make-event-signal #:optional (initval 0))
  (let ((fd (gm-eventfd-create initval)))
    (if (< fd 0)
        (err (errno->kernel-error 'eventfd-create fd))
        (ok (%make-event-signal (make-managed-fd fd))))))

(define* (event-signal! ev #:optional (delta 1))
  (with-managed-fd
   (event-signal-mfd ev)
   (lambda () (err (errno->kernel-error 'eventfd-signal %ebadf)))
   (lambda (fd)
     (rc->ok-or-err 'eventfd-signal (gm-eventfd-signal! fd delta)))))

(define (event-signal-drain! ev)
  (with-managed-fd
   (event-signal-mfd ev)
   (lambda () (err (errno->kernel-error 'eventfd-drain %ebadf)))
   (lambda (fd)
     (let ((n (gm-eventfd-drain! fd)))
       (if (< n 0)
           (err (errno->kernel-error 'eventfd-drain n))
           (ok n))))))

(define (event-signal-operation ev)
  (make-managed-fd-operation
   (event-signal-mfd ev)
   'read
   'await-event-signal
   (lambda (fd)
     (let ((n (gm-eventfd-drain! fd)))
       (cond
        ((< n 0) (err (errno->kernel-error 'await-event-signal n)))
        ((> n 0) (ok n))
        (else 'would-block))))))

(define (await-event-signal ev)
  (perform-operation (event-signal-operation ev)))

(define (close-event-signal! ev)
  (managed-fd-close! (event-signal-mfd ev) 'close-event-signal))

(define* (call-with-event-signal proc #:key (initval 0))
  (call-with-managed-resource
   (lambda () (make-event-signal initval))
   close-event-signal!
   proc))

;;; --- timerfd ---

(define-record-type <monotonic-timer>
  (%make-monotonic-timer mfd)
  monotonic-timer?
  (mfd timer-mfd))

(define (timer-fd timer)
  (managed-fd-fd (timer-mfd timer)))

(define (make-monotonic-timer)
  (let ((fd (gm-timerfd-create)))
    (if (< fd 0)
        (err (errno->kernel-error 'timerfd-create fd))
        (ok (%make-monotonic-timer (make-managed-fd fd))))))

(define* (timer-arm-ns! timer initial-ns #:optional (interval-ns 0))
  (with-managed-fd
   (timer-mfd timer)
   (lambda () (err (errno->kernel-error 'timer-arm %ebadf)))
   (lambda (fd)
     (rc->ok-or-err 'timer-arm (gm-timerfd-arm! fd initial-ns interval-ns)))))

(define* (timer-arm-ms! timer initial-ms #:optional (interval-ms 0))
  (timer-arm-ns! timer
                 (* initial-ms 1000000)
                 (* interval-ms 1000000)))

(define (timer-disarm! timer)
  (timer-arm-ns! timer 0 0))

(define (timer-operation timer)
  (make-managed-fd-operation
   (timer-mfd timer)
   'read
   'await-timer
   (lambda (fd)
     (let ((n (gm-timerfd-read! fd)))
       (cond
        ((< n 0) (err (errno->kernel-error 'await-timer n)))
        ((> n 0) (ok n))
        (else 'would-block))))))

(define (await-timer timer)
  (perform-operation (timer-operation timer)))

(define (close-timer! timer)
  (managed-fd-close! (timer-mfd timer) 'close-timer))

(define (call-with-monotonic-timer proc)
  (call-with-managed-resource
   make-monotonic-timer
   close-timer!
   proc))

;;; --- signalfd ---

(define-record-type <signal-info>
  (%make-signal-info signo pid status)
  signal-info?
  (signo signal-info-signo)
  (pid signal-info-pid)
  (status signal-info-status))

(define-record-type <signal-watcher>
  (%make-signal-watcher mfd)
  signal-watcher?
  (mfd signal-watcher-mfd))

(define (validate-signal-list who signals)
  (unless (list? signals)
    (raise-assertion-error
     who
     (format #f "signals must be a proper list, got ~s" signals)))
  (let loop ((cur signals))
    (unless (null? cur)
      (let ((s (car cur)))
        (unless (and (integer? s) (exact? s))
          (raise-assertion-error
           who
           (format #f "signal must be an exact integer, got ~s" s))))
      (loop (cdr cur)))))

(define (assert-signal-watcher who watcher)
  (unless (signal-watcher? watcher)
    (raise-assertion-error
     who
     (format #f "expected signal-watcher, got ~s" watcher))))

(define (signal-watcher-fd watcher)
  (assert-signal-watcher 'signal-watcher-fd watcher)
  (managed-fd-fd (signal-watcher-mfd watcher)))

(define (make-signal-watcher signals)
  (validate-signal-list 'make-signal-watcher signals)
  (let ((fd (gm-signalfd-create signals)))
    (if (< fd 0)
        (err (errno->kernel-error 'signalfd-create fd))
        (ok (%make-signal-watcher
             (make-managed-fd
              fd
              #:before-close
              (lambda (raw-fd)
                (gm-signalfd-release-fd! raw-fd)
                raw-fd)))))))

(define (signal-watcher-read! watcher)
  (assert-signal-watcher 'signal-watcher-read! watcher)
  (with-managed-fd
   (signal-watcher-mfd watcher)
   (lambda () (err (errno->kernel-error 'signalfd-read %ebadf)))
   (lambda (fd)
     (call-with-values (lambda () (gm-signalfd-read! fd))
       (lambda (signo pid status)
         (cond
          ((not signo) (ok #f))
          ((< signo 0) (err (errno->kernel-error 'signalfd-read signo)))
          (else (ok (%make-signal-info signo pid status)))))))))

(define (signal-watcher-operation watcher)
  (assert-signal-watcher 'signal-watcher-operation watcher)
  (make-managed-fd-operation
   (signal-watcher-mfd watcher)
   'read
   'await-signal
   (lambda (fd)
     (call-with-values (lambda () (gm-signalfd-read! fd))
       (lambda (signo pid status)
         (cond
          ((not signo) 'would-block)
          ((< signo 0) (err (errno->kernel-error 'await-signal signo)))
          (else (ok (%make-signal-info signo pid status)))))))))

(define (await-signal watcher)
  (assert-signal-watcher 'await-signal watcher)
  (perform-operation (signal-watcher-operation watcher)))

(define (close-signal-watcher! watcher)
  (assert-signal-watcher 'close-signal-watcher! watcher)
  (managed-fd-close! (signal-watcher-mfd watcher) 'close-signal-watcher))

(define (call-with-signal-watcher signals proc)
  (validate-signal-list 'call-with-signal-watcher signals)
  (unless (procedure? proc)
    (raise-assertion-error
     'call-with-signal-watcher
     (format #f "expected procedure, got ~s" proc)))
  (call-with-managed-resource
   (lambda () (make-signal-watcher signals))
   close-signal-watcher!
   proc))

;;; --- epoll multiplexer (strictly timeout=0 poll + Fibers CML op on epfd) ---

(define-record-type <fd-multiplexer>
  (%make-fd-multiplexer mfd capacity fds-bv events-bv)
  fd-multiplexer?
  (mfd mux-mfd)
  (capacity mux-capacity)
  (fds-bv mux-fds-bv)
  (events-bv mux-events-bv))

(define (mux-fd mux)
  (managed-fd-fd (mux-mfd mux)))

(define* (make-fd-multiplexer #:optional (capacity 64))
  (unless (and (integer? capacity) (exact? capacity) (> capacity 0))
    (raise-assertion-error
     'make-fd-multiplexer
     (format #f "capacity must be a positive integer, got ~s" capacity)))
  (let ((epfd (gm-epoll-create)))
    (if (< epfd 0)
        (err (errno->kernel-error 'epoll-create epfd))
        (ok (%make-fd-multiplexer (make-managed-fd epfd)
                                  capacity
                                  (make-bytevector (* capacity 4) 0)
                                  (make-bytevector (* capacity 4) 0))))))

(define (mux-add! mux fd events)
  (with-managed-fd
   (mux-mfd mux)
   (lambda () (err (errno->kernel-error 'mux-add %ebadf)))
   (lambda (epfd)
     (rc->ok-or-err 'mux-add (gm-epoll-ctl! epfd GM_EPOLL_CTL_ADD fd events)))))

(define (mux-mod! mux fd events)
  (with-managed-fd
   (mux-mfd mux)
   (lambda () (err (errno->kernel-error 'mux-mod %ebadf)))
   (lambda (epfd)
     (rc->ok-or-err 'mux-mod (gm-epoll-ctl! epfd GM_EPOLL_CTL_MOD fd events)))))

(define (mux-del! mux fd)
  (with-managed-fd
   (mux-mfd mux)
   (lambda () (err (errno->kernel-error 'mux-del %ebadf)))
   (lambda (epfd)
     (rc->ok-or-err 'mux-del (gm-epoll-ctl! epfd GM_EPOLL_CTL_DEL fd 0)))))

(define (mux-poll-ready! mux)
  (with-managed-fd
   (mux-mfd mux)
   (lambda () (err (errno->kernel-error 'mux-poll %ebadf)))
   (lambda (epfd)
     (let ((n (gm-epoll-poll! epfd (mux-fds-bv mux) (mux-events-bv mux))))
       (if (< n 0)
           (err (errno->kernel-error 'mux-poll n))
           (ok n))))))

(define (mux-ready-operation mux)
  (let ((fds-bv (mux-fds-bv mux))
        (events-bv (mux-events-bv mux)))
    (make-managed-fd-operation
     (mux-mfd mux)
     'read
     'await-mux-ready
     (lambda (epfd)
       (let ((n (gm-epoll-poll! epfd fds-bv events-bv)))
         (cond
          ((< n 0) (err (errno->kernel-error 'await-mux-ready n)))
          ((> n 0) (ok n))
          (else 'would-block)))))))

(define (await-mux-ready mux)
  (perform-operation (mux-ready-operation mux)))

(define (mux-ready-fd mux idx)
  (bytevector-s32-native-ref (mux-fds-bv mux) (* idx 4)))

(define (mux-ready-events mux idx)
  (bytevector-u32-native-ref (mux-events-bv mux) (* idx 4)))

(define (close-fd-multiplexer! mux)
  (managed-fd-close! (mux-mfd mux) 'close-fd-multiplexer))

(define* (call-with-fd-multiplexer proc #:key (capacity 64))
  (call-with-managed-resource
   (lambda () (make-fd-multiplexer capacity))
   close-fd-multiplexer!
   proc))
