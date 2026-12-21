;;; guixmacs --- Pure-Guile Fibers CML wrapper around non-blocking C11 PTY leaf
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs kernel pty)
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module ((rnrs io ports) #:select (eof-object))
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs kernel reactor)
  #:autoload (fibers scheduler) (current-scheduler)
  #:autoload (fibers operations) (make-base-operation/internal
                                  choice-operation
                                  wrap-operation
                                  perform-operation)
  #:autoload (fibers timers) (sleep-operation)
  #:export (<pty>
            pty-raw
            <pty-status>
            pty-status?
            pty-status-state
            pty-status-code
            pty-spawn
            pty?
            pty-fd
            pty-pid
            pty-read-chunk-operation
            pty-read-chunk
            pty-read-all
            pty-write-some-operation
            pty-write-all
            pty-resize!
            pty-kill!
            pty-waitpid-now
            pty-wait-operation
            pty-wait
            pty-close!
            call-with-pty))

(define-record-type <pty>
  (%make-pty raw mfd pidfd-mfd)
  pty?
  (raw pty-raw)
  (mfd pty-mfd)
  (pidfd-mfd pty-pidfd-mfd))

(define-record-type <pty-status>
  (%make-pty-status state code)
  pty-status?
  (state pty-status-state)
  (code pty-status-code))

(define (pty-fd pty)
  (unless (pty? pty)
    (raise-assertion-error 'pty-fd (format #f "expected pty, got ~s" pty)))
  (managed-fd-fd (pty-mfd pty)))

(define (pty-pid pty)
  (unless (pty? pty)
    (raise-assertion-error 'pty-pid (format #f "expected pty, got ~s" pty)))
  (gm-pty-pid (pty-raw pty)))

(define (bv-has-nul? bv)
  (let ((blen (bytevector-length bv)))
    (let loop ((i 0))
      (cond
       ((>= i blen) #f)
       ((= (bytevector-u8-ref bv i) 0) #t)
       (else (loop (+ i 1)))))))

(define (coerce-pty-c-arg who arg)
  (cond
   ((os-path? arg) (%os-path-bytes arg))
   ((string? arg)
    (when (string-index arg #\nul)
      (raise-assertion-error who "argument string contains NUL character"))
    arg)
   ((bytevector? arg)
    (when (bv-has-nul? arg)
      (raise-assertion-error who "argument bytevector contains NUL byte"))
    arg)
   (else
    (raise-assertion-error
     who
     (format #f "expected os-path, string, or bytevector, got ~s" arg)))))

(define (coerce-pty-strv who name lst allow-empty?)
  (unless (list? lst)
    (raise-assertion-error who (format #f "~a must be a proper list, got ~s" name lst)))
  (when (and (not allow-empty?) (null? lst))
    (raise-assertion-error who (format #f "~a must be a non-empty list" name)))
  (map (lambda (elem) (coerce-pty-c-arg who elem)) lst))

(define* (pty-spawn argv #:key (env #f) (cwd #f) (rows 24) (cols 80))
  (let ((c-argv (coerce-pty-strv 'pty-spawn 'argv argv #f))
        (c-env (if env (coerce-pty-strv 'pty-spawn 'env env #t) #f))
        (c-cwd (cond
                ((not cwd) #f)
                ((os-path? cwd) (%os-path-bytes cwd))
                ((string? cwd)
                 (when (string-index cwd #\nul)
                   (raise-assertion-error 'pty-spawn "cwd string contains NUL character"))
                 (%os-path-bytes (string->os-path cwd)))
                (else
                 (raise-assertion-error
                  'pty-spawn
                  (format #f "cwd must be #f, os-path, or string, got ~s" cwd))))))
    (unless (and (integer? rows) (exact? rows) (>= rows 1) (<= rows 65535))
      (raise-assertion-error
       'pty-spawn
       (format #f "rows must be an exact integer in [1, 65535], got ~s" rows)))
    (unless (and (integer? cols) (exact? cols) (>= cols 1) (<= cols 65535))
      (raise-assertion-error
       'pty-spawn
       (format #f "cols must be an exact integer in [1, 65535], got ~s" cols)))
    (call-with-values (lambda () (gm-pty-spawn c-argv c-env c-cwd rows cols))
      (lambda (raw err-code)
        (if raw
            (let* ((mfd (make-managed-fd
                         (gm-pty-fd raw)
                         #:before-close (lambda (_fd) (gm-pty-detach-fd! raw))))
                   (pfd (gm-pty-pidfd raw))
                   (pidfd-mfd (and (>= pfd 0)
                                   (make-managed-fd
                                    pfd
                                    #:before-close
                                    (lambda (_fd) (gm-pty-detach-pidfd! raw))))))
              (ok (%make-pty raw mfd pidfd-mfd)))
            (err (errno->kernel-error 'pty-spawn err-code)))))))

(define (make-ready-pty-op thunk)
  (make-base-operation/internal #f
                                (lambda () thunk)
                                (lambda (_flag _sched _resume) #f)
                                #f))

(define* (pty-read-chunk-operation pty #:key (max-bytes 4096))
  (unless (pty? pty)
    (raise-assertion-error 'pty-read-chunk-operation (format #f "expected pty, got ~s" pty)))
  (unless (and (integer? max-bytes) (exact? max-bytes) (> max-bytes 0))
    (raise-assertion-error
     'pty-read-chunk-operation
     (format #f "max-bytes must be a positive exact integer, got ~s" max-bytes)))
  (let ((raw (pty-raw pty))
        (scratch (make-bytevector max-bytes 0)))
    (make-managed-fd-operation
     (pty-mfd pty)
     'read
     'pty-read
     (lambda (_fd)
       (let ((n (gm-pty-read! raw scratch 0 max-bytes)))
         (cond
          ((not n) 'would-block)
          ((< n 0) (err (errno->kernel-error 'pty-read n)))
          ((= n 0) (ok (eof-object)))
          (else
           (let ((slice (make-bytevector n 0)))
             (bytevector-copy! scratch 0 slice 0 n)
             (ok slice)))))))))

(define* (pty-read-chunk pty #:key (max-bytes 4096))
  (unless (pty? pty)
    (raise-assertion-error 'pty-read-chunk (format #f "expected pty, got ~s" pty)))
  (unless (and (integer? max-bytes) (exact? max-bytes) (> max-bytes 0))
    (raise-assertion-error
     'pty-read-chunk
     (format #f "max-bytes must be a positive exact integer, got ~s" max-bytes)))
  (perform-operation (pty-read-chunk-operation pty #:max-bytes max-bytes)))

(define (concat-bytevectors chunks total)
  (let ((out (make-bytevector total 0)))
    (let loop ((rest chunks) (off 0))
      (if (null? rest)
          out
          (let* ((chunk (car rest))
                 (len (bytevector-length chunk)))
            (bytevector-copy! chunk 0 out off len)
            (loop (cdr rest) (+ off len)))))))

(define* (pty-read-all pty #:key (chunk-size 4096) (max-bytes #f))
  (unless (pty? pty)
    (raise-assertion-error 'pty-read-all (format #f "expected pty, got ~s" pty)))
  (unless (and (integer? chunk-size) (exact? chunk-size) (> chunk-size 0))
    (raise-assertion-error
     'pty-read-all
     (format #f "chunk-size must be a positive exact integer, got ~s" chunk-size)))
  (when max-bytes
    (unless (and (integer? max-bytes) (exact? max-bytes) (>= max-bytes 0))
      (raise-assertion-error
       'pty-read-all
       (format #f "max-bytes must be #f or a non-negative exact integer, got ~s" max-bytes))))
  (if (not max-bytes)
      (let ((read-op (pty-read-chunk-operation pty #:max-bytes chunk-size)))
        (let loop ((acc '()) (total 0))
          (result-match (perform-operation read-op)
            ((err e) (err e))
            ((ok chunk)
             (if (eof-object? chunk)
                 (ok (concat-bytevectors (reverse acc) total))
                 (loop (cons chunk acc) (+ total (bytevector-length chunk))))))))
      (let loop ((acc '()) (total 0))
        (let ((step (min chunk-size (+ 1 (- max-bytes total)))))
          (result-match (pty-read-chunk pty #:max-bytes step)
            ((err e) (err e))
            ((ok chunk)
             (if (eof-object? chunk)
                 (ok (concat-bytevectors (reverse acc) total))
                 (let ((next-total (+ total (bytevector-length chunk))))
                   (if (> next-total max-bytes)
                       (err (errno->kernel-error 'pty-read-all GM_EFBIG))
                       (loop (cons chunk acc) next-total))))))))))

(define (%pty-write-some-operation pty bv start len)
  (if (= len 0)
      (make-ready-pty-op (lambda () (ok 0)))
      (let ((raw (pty-raw pty)))
        (make-managed-fd-operation
         (pty-mfd pty)
         'write
         'pty-write
         (lambda (_fd)
           (let ((n (gm-pty-write! raw bv start len)))
             (cond
              ((not n) 'would-block)
              ((< n 0) (err (errno->kernel-error 'pty-write n)))
              (else (ok n)))))))))

(define* (pty-write-some-operation pty data #:key (start 0) (count #f))
  "Return a composable CML operation that writes at least one byte of DATA
(bytevector or UTF-8 string) to PTY, yielding `(ok n-bytes)' or `(err e)'."
  (unless (pty? pty)
    (raise-assertion-error 'pty-write-some-operation (format #f "expected pty, got ~s" pty)))
  (let* ((bv (cond
              ((bytevector? data) data)
              ((string? data) (string->utf8 data))
              (else
               (raise-assertion-error
                'pty-write-some-operation
                (format #f "expected bytevector or string, got ~s" data)))))
         (blen (bytevector-length bv)))
    (unless (and (integer? start) (exact? start) (>= start 0) (<= start blen))
      (raise-assertion-error
       'pty-write-some-operation
       (format #f "start out of range [0, ~a]: ~s" blen start)))
    (let* ((avail (- blen start))
           (len (cond
                 ((not count) avail)
                 ((and (integer? count) (exact? count) (>= count 0) (<= count avail)) count)
                 (else
                  (raise-assertion-error
                   'pty-write-some-operation
                   (format #f "count out of range [0, ~a]: ~s" avail count))))))
      (%pty-write-some-operation pty bv start len))))

(define* (pty-write-all pty data #:key (start 0) (count #f))
  "Write DATA (bytevector or string encoded as UTF-8) to PTY.
START and COUNT are byte offsets into the encoded bytevector."
  (unless (pty? pty)
    (raise-assertion-error 'pty-write-all (format #f "expected pty, got ~s" pty)))
  (let* ((bv (cond
              ((bytevector? data) data)
              ((string? data) (string->utf8 data))
              (else
               (raise-assertion-error
                'pty-write-all
                (format #f "expected bytevector or string, got ~s" data)))))
         (blen (bytevector-length bv)))
    (unless (and (integer? start) (exact? start) (>= start 0) (<= start blen))
      (raise-assertion-error
       'pty-write-all
       (format #f "start out of range [0, ~a]: ~s" blen start)))
    (let* ((avail (- blen start))
           (len (cond
                 ((not count) avail)
                 ((and (integer? count) (exact? count) (>= count 0) (<= count avail)) count)
                 (else
                  (raise-assertion-error
                   'pty-write-all
                   (format #f "count out of range [0, ~a]: ~s" avail count)))))
           (end (+ start len)))
      (let loop ((pos start))
        (if (>= pos end)
            (ok len)
            (result-match (perform-operation
                           (%pty-write-some-operation pty bv pos (- end pos)))
              ((err e) (err e))
              ((ok n) (loop (+ pos n)))))))))

(define* (pty-resize! pty rows cols #:key (xpixels 0) (ypixels 0))
  (unless (pty? pty)
    (raise-assertion-error 'pty-resize! (format #f "expected pty, got ~s" pty)))
  (unless (and (integer? rows) (exact? rows) (>= rows 1) (<= rows 65535))
    (raise-assertion-error
     'pty-resize!
     (format #f "rows must be an exact integer in [1, 65535], got ~s" rows)))
  (unless (and (integer? cols) (exact? cols) (>= cols 1) (<= cols 65535))
    (raise-assertion-error
     'pty-resize!
     (format #f "cols must be an exact integer in [1, 65535], got ~s" cols)))
  (unless (and (integer? xpixels) (exact? xpixels) (>= xpixels 0) (<= xpixels 65535))
    (raise-assertion-error
     'pty-resize!
     (format #f "xpixels must be an exact integer in [0, 65535], got ~s" xpixels)))
  (unless (and (integer? ypixels) (exact? ypixels) (>= ypixels 0) (<= ypixels 65535))
    (raise-assertion-error
     'pty-resize!
     (format #f "ypixels must be an exact integer in [0, 65535], got ~s" ypixels)))
  (with-managed-fd
   (pty-mfd pty)
   (lambda () (err (errno->kernel-error 'pty-resize GM_EBADF)))
   (lambda (_fd)
     (let ((rc (gm-pty-resize! (pty-raw pty) rows cols xpixels ypixels)))
       (if (< rc 0)
           (err (errno->kernel-error 'pty-resize rc))
           (ok #t))))))

(define* (pty-kill! pty sig #:key (group? #t))
  (unless (pty? pty)
    (raise-assertion-error 'pty-kill! (format #f "expected pty, got ~s" pty)))
  (let ((rc (gm-pty-kill! (pty-raw pty) sig group?)))
    (if (< rc 0)
        (err (errno->kernel-error 'pty-kill rc))
        (ok #t))))

(define (try-waitpid raw op-name)
  (call-with-values (lambda () (gm-pty-waitpid raw))
    (lambda (state code)
      (cond
       ((or (eq? state 'exited) (eq? state 'signaled))
        (ok (%make-pty-status state code)))
       ((eq? state 'error)
        (err (errno->kernel-error op-name code)))
       (else 'would-block)))))

(define (pty-waitpid-now pty)
  (unless (pty? pty)
    (raise-assertion-error 'pty-waitpid-now (format #f "expected pty, got ~s" pty)))
  (let ((pidfd-mfd (pty-pidfd-mfd pty)))
    (call-with-values (lambda () (gm-pty-waitpid (pty-raw pty)))
      (lambda (state code)
        (cond
         ((eq? state 'error)
          (err (errno->kernel-error 'pty-waitpid code)))
         ((or (eq? state 'exited) (eq? state 'signaled))
          (when pidfd-mfd
            (managed-fd-close! pidfd-mfd 'pty-pidfd-close))
          (ok (%make-pty-status state code)))
         (else
          (ok (%make-pty-status state code))))))))

(define (pty-wait-operation pty)
  "Return a composable Fibers CML operation that resolves to `(ok <pty-status>)'
when PTY's child process exits or is signaled, backed by Linux pidfd (zero
sleep-polling)."
  (unless (pty? pty)
    (raise-assertion-error 'pty-wait-operation (format #f "expected pty, got ~s" pty)))
  (let ((raw (pty-raw pty))
        (pidfd-mfd (pty-pidfd-mfd pty)))
    (cond
     ((and pidfd-mfd (>= (managed-fd-fd pidfd-mfd) 0))
      (wrap-operation
       (make-managed-fd-operation
        pidfd-mfd
        'read
        'pty-wait
        (lambda (_fd)
          (try-waitpid raw 'pty-wait)))
       (lambda (res)
         ;; Close pidfd outside managed-fd-lock once the child has been reaped.
         ;; If pidfd was closed concurrently because another fiber already reaped
         ;; the child, return the cached reaped status instead of EBADF.
         (cond
          ((ok? res)
           (managed-fd-close! pidfd-mfd 'pty-pidfd-close)
           res)
          (else
           (let ((cached (try-waitpid raw 'pty-wait)))
             (if (ok? cached) cached res)))))))
     (else
      ;; Already reaped (pidfd closed) or platform without pidfd_open.
      (make-base-operation/internal
       #f
       (lambda ()
         (let ((res (try-waitpid raw 'pty-wait)))
           (if (eq? res 'would-block)
               (raise-assertion-error
                'pty-wait-operation
                "pidfd unavailable for running child")
               (lambda () res))))
       (lambda (_flag _sched _resume) #f)
       #f)))))

(define (next-backoff delay)
  (cond
   ((< delay 0.002) 0.002)
   ((< delay 0.005) 0.005)
   (else 0.010)))

(define (pty-wait-fallback pty timeout-ms)
  (let ((raw (pty-raw pty))
        (deadline-ns (and timeout-ms
                          (+ (gm-monotonic-ns) (* timeout-ms 1000000)))))
    (let loop ((delay 0.001))
      (let ((res (try-waitpid raw 'pty-wait)))
        (if (not (eq? res 'would-block))
            res
            (if deadline-ns
                (let ((rem-ns (- deadline-ns (gm-monotonic-ns))))
                  (if (<= rem-ns 0)
                      (ok (%make-pty-status 'timeout 0))
                      (let ((wait-s (min delay (/ rem-ns 1000000000.0))))
                        (perform-operation (sleep-operation wait-s))
                        (loop (next-backoff delay)))))
                (begin
                  (perform-operation (sleep-operation delay))
                  (loop (next-backoff delay)))))))))

(define* (pty-wait pty #:key (timeout-ms #f))
  (unless (pty? pty)
    (raise-assertion-error 'pty-wait (format #f "expected pty, got ~s" pty)))
  (let ((pidfd-mfd (pty-pidfd-mfd pty)))
    (if pidfd-mfd
        (if timeout-ms
            (if (<= timeout-ms 0)
                (let ((res (try-waitpid (pty-raw pty) 'pty-wait)))
                  (cond
                   ((eq? res 'would-block)
                    (ok (%make-pty-status 'timeout 0)))
                   (else
                    (when (ok? res)
                      (managed-fd-close! pidfd-mfd 'pty-pidfd-close))
                    res)))
                (perform-operation
                 (choice-operation
                  (pty-wait-operation pty)
                  (wrap-operation (sleep-operation (/ timeout-ms 1000.0))
                                  (lambda () (ok (%make-pty-status 'timeout 0)))))))
            (perform-operation (pty-wait-operation pty)))
        (pty-wait-fallback pty timeout-ms))))

(define (pty-close! pty)
  (unless (pty? pty)
    (raise-assertion-error 'pty-close! (format #f "expected pty, got ~s" pty)))
  (let ((res (managed-fd-close! (pty-mfd pty)
                                'pty-close
                                #:before-close
                                (lambda (_fd)
                                  (gm-pty-detach-fd! (pty-raw pty))))))
    ;; Non-blocking reap check: immediately collects already-exited children and
    ;; closes pidfd while caching exit status for any subsequent pty-wait call.
    (pty-waitpid-now pty)
    res))

(define (reap-pty-for-scope! pty reap-timeout-ms)
  (let ((st-res (pty-waitpid-now pty)))
    (when (and (ok? st-res)
               (eq? (pty-status-state (ok-value st-res)) 'running))
      (if (current-scheduler)
          (let ((r1 (pty-wait pty #:timeout-ms reap-timeout-ms)))
            (when (and (ok? r1) (eq? (pty-status-state (ok-value r1)) 'timeout))
              (pty-kill! pty GM_SIGTERM #:group? #t)
              (let ((r2 (pty-wait pty #:timeout-ms reap-timeout-ms)))
                (when (and (ok? r2) (eq? (pty-status-state (ok-value r2)) 'timeout))
                  (pty-kill! pty SIGKILL #:group? #t)
                  (pty-wait pty #:timeout-ms 500)))))
          (gm-pty-reap-terminate! (pty-raw pty) reap-timeout-ms))))
  (when (pty-pidfd-mfd pty)
    (managed-fd-close! (pty-pidfd-mfd pty) 'pty-pidfd-close)))

(define* (call-with-pty argv proc #:key (env #f) (cwd #f) (rows 24) (cols 80)
                        (reap-timeout-ms 250))
  (unless (procedure? proc)
    (raise-assertion-error 'call-with-pty
                           (format #f "expected procedure, got ~s" proc)))
  (result-match (pty-spawn argv #:env env #:cwd cwd #:rows rows #:cols cols)
    ((err e) (err e))
    ((ok pty)
     (let ((cleaned? #f))
       (define (cleanup!)
         (unless cleaned?
           (set! cleaned? #t)
           (pty-close! pty)
           (reap-pty-for-scope! pty reap-timeout-ms)))
       (let ((res (with-exception-handler
                    (lambda (ex)
                      (cleanup!)
                      (raise-exception ex))
                    (lambda () (proc pty))
                    #:unwind? #t)))
         (cleanup!)
         res)))))
