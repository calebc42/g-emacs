;;; guixmacs --- Fibers-safe S-exp RPC server, ordered eval lanes & built-in handlers
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs repl server)
  #:use-module ((srfi srfi-1) #:select (every filter))
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module ((guixmacs kernel raw) #:select (GM_EINVAL
                                                GM_ENOENT
                                                gm-kernel-version
                                                gm-kernel-abi-version))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:use-module (guixmacs env)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs image)
  #:use-module (guixmacs inspect)
  #:use-module (guixmacs wire)
  #:use-module (guixmacs rpc)
  #:use-module (guixmacs repl transport)
  ;; INV-B5: strictly lazy Fibers autoloads
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers scheduler) (yield-current-task)
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:autoload (fibers operations) (choice-operation
                                  wrap-operation
                                  perform-operation)
  #:autoload (fibers timers) (sleep-operation)
  #:export (;; Shared error & wire formatters (used by repl cli)
            repl-format-any-error
            repl-stack-frame->wire
            repl-eval-outcome->wire
            ;; Built-in RPC registry seeders
            register-core-rpc-handlers!
            register-builtin-rpc-handlers!
            make-builtin-rpc-registry
            ;; Server lifecycle
            <repl-server>
            repl-server?
            repl-server-image
            repl-server-socket-path
            repl-server-registry
            repl-server-running?
            repl-server-stopped-operation
            start-repl-server
            stop-repl-server!
            call-with-repl-server))

;;; --- Constants ---

(define %repl-max-wire-output-bytes 1048576)
(define %repl-max-wire-excerpt-line-bytes 8192)
(define %repl-max-wire-excerpt-total-bytes 524288)
(define %repl-wire-truncation-notice "\n...[output truncated]")

(define %repl-default-max-clients 64)
(define %repl-default-max-active-evals 32)
(define %repl-default-max-inflight-requests 128)
(define %repl-accept-backoff-initial-s 0.01)
(define %repl-accept-backoff-max-s 0.5)

;;; --- Error formatting & wire serialization helpers ---

(define (repl-format-any-error e)
  (cond
   ((rpc-error? e) (format-rpc-error e))
   ((wire-error? e) (format-wire-error e))
   ((kernel-error? e) (format-kernel-error e))
   ((utf8-error? e) (format-utf8-error e))
   ((eval-error? e) (format-eval-error e))
   (else (format #f "~a" e))))

(define (repl-bound-wire-string s max-wire-bytes)
  (bound-wire-string s max-wire-bytes #:suffix %repl-wire-truncation-notice))

(define (repl-stack-frame->wire frame)
  `((index . ,(stack-frame-index frame))
    (proc-name . ,(stack-frame-proc-name frame))
    (filename . ,(stack-frame-filename frame))
    (line . ,(stack-frame-line frame))
    (col . ,(stack-frame-col frame))
    (bindings . ,(map (lambda (pair)
                        (cons (car pair) (object-ref->wire (cdr pair))))
                      (stack-frame-bindings frame)))))

(define (repl-bound-wire-excerpt lines)
  (let loop ((rest lines) (rem %repl-max-wire-excerpt-total-bytes) (acc '()))
    (if (or (null? rest) (<= rem 0))
        (reverse acc)
        (let* ((p (car rest))
               (cap (min %repl-max-wire-excerpt-line-bytes rem))
               (bounded (repl-bound-wire-string (cdr p) cap))
               (used (bytevector-length (string->utf8 bounded))))
          (loop (cdr rest)
                (max 0 (- rem used))
                (cons (cons (car p) bounded) acc))))))

(define (repl-eval-outcome->wire outcome)
  `((values . ,(map object-ref->wire (eval-outcome-value-refs outcome)))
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

(define (repl-eval-result->response img id res)
  (cond
   ((ok? res)
    (make-rpc-response-ok id (repl-eval-outcome->wire (ok-value res))))
   ((eval-error? (err-error res))
    (repl-eval-error->response img id (err-error res)))
   ((kernel-error? (err-error res))
    (repl-kernel-error->response id (err-error res)))
   (else
    (make-rpc-response-err id RPC_ERR_EVAL_READ
                           (repl-format-any-error (err-error res))))))

(define (repl-safe-encode-response id envelope)
  (let ((enc (encode-rpc-frame envelope)))
    (if (ok? enc)
        (ok-value enc)
        (let* ((we (err-error enc))
               (fallback (encode-rpc-frame
                          (make-rpc-response-err
                           id
                           (if (eq? (wire-error-kind we) 'frame-too-large)
                               RPC_ERR_FRAME_TOO_LARGE
                               RPC_ERR_INTERNAL)
                           (wire-error-message we)))))
          (if (ok? fallback)
              (ok-value fallback)
              (ok-value (encode-rpc-frame
                         (make-rpc-response-err id RPC_ERR_INTERNAL "failed to encode response"))))))))

;;; --- Server & per-connection session ---

(define-record-type <repl-server>
  (%make-repl-server image socket-path listen-sock bound-dev-ino
                     stop-cond stopped-cond running-box
                     sessions-box allow-shutdown?
                     max-clients max-active-evals active-evals-box
                     max-write-queue-frames max-write-queue-bytes
                     registry max-inflight-requests)
  repl-server?
  (image repl-server-image)
  (socket-path repl-server-socket-path)
  (listen-sock repl-server-listen-sock)
  (bound-dev-ino repl-server-bound-dev-ino)
  (stop-cond repl-server-stop-cond)
  (stopped-cond repl-server-stopped-cond)
  (running-box repl-server-running-box)
  (sessions-box repl-server-sessions-box)
  (allow-shutdown? repl-server-allow-shutdown?)
  (max-clients repl-server-max-clients)
  (max-active-evals repl-server-max-active-evals)
  (active-evals-box repl-server-active-evals-box)
  (max-write-queue-frames repl-server-max-write-queue-frames)
  (max-write-queue-bytes repl-server-max-write-queue-bytes)
  (registry repl-server-registry)
  (max-inflight-requests repl-server-max-inflight-requests))

(define-record-type <repl-session>
  (%make-repl-session server sock module-box inflight-box eval-lanes-box
                      write-queue closed-box closed-cond)
  repl-session?
  (server repl-session-server)
  (sock repl-session-sock)
  (module-box repl-session-module-box)
  (inflight-box repl-session-inflight-box)
  (eval-lanes-box repl-session-eval-lanes-box)
  (write-queue repl-session-write-queue)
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

(define (repl-server-sessions-full? srv)
  (let ((cur (atomic-box-ref (repl-server-sessions-box srv))))
    (or (eq? cur 'closed)
        (>= (length cur) (repl-server-max-clients srv)))))

(define (repl-server-try-register-session! srv sess)
  (let ((box (repl-server-sessions-box srv))
        (cap (repl-server-max-clients srv)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (cond
         ((eq? cur 'closed) 'closed)
         ((>= (length cur) cap) 'overloaded)
         (else
          (let ((next (cons sess cur)))
            (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                'ok
                (loop)))))))))

(define (repl-server-unregister-session! srv sess)
  (let ((box (repl-server-sessions-box srv)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (unless (eq? cur 'closed)
          (let ((next (filter (lambda (s) (not (eq? s sess))) cur)))
            (unless (eq? (atomic-box-compare-and-swap! box cur next) cur)
              (loop))))))))

(define (repl-server-drain-sessions! srv)
  (let ((prev (atomic-box-swap! (repl-server-sessions-box srv) 'closed)))
    (if (list? prev) prev '())))

(define (repl-server-try-acquire-eval-slot! srv)
  (let ((box (repl-server-active-evals-box srv))
        (cap (repl-server-max-active-evals srv)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (if (>= cur cap)
            #f
            (if (= (atomic-box-compare-and-swap! box cur (+ cur 1)) cur)
                #t
                (loop)))))))

(define (repl-server-release-eval-slot! srv)
  (let ((box (repl-server-active-evals-box srv)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (when (> cur 0)
          (unless (= (atomic-box-compare-and-swap! box cur (- cur 1)) cur)
            (loop)))))))

(define (repl-make-overloaded-eval-response srv id)
  (let ((cap (repl-server-max-active-evals srv)))
    (make-rpc-response-err
     id
     RPC_ERR_OVERLOADED
     (format #f "server overloaded: max active evaluations (~a) reached" cap)
     #:data `((reason . max-active-evals)
              (max-active-evals . ,cap)))))

(define (repl-make-overloaded-inflight-response srv id)
  (let ((cap (repl-server-max-inflight-requests srv)))
    (make-rpc-response-err
     id
     RPC_ERR_OVERLOADED
     (format #f "server overloaded: max in-flight requests (~a) reached" cap)
     #:data `((reason . max-inflight-requests)
              (max-inflight-requests . ,cap)))))

(define (repl-make-duplicate-id-response id)
  (make-rpc-response-err
   id
   RPC_ERR_INVALID_REQUEST
   (format #f "duplicate in-flight request id: ~s" id)
   #:data `((reason . duplicate-id)
            (id . ,id))))

(define-record-type <repl-inflight-entry>
  (%make-repl-inflight-entry token cancel-thunk)
  repl-inflight-entry?
  (token repl-inflight-token)
  (cancel-thunk repl-inflight-cancel-thunk))

(define (repl-session-inflight-has? sess id)
  (let ((cur (atomic-box-ref (repl-session-inflight-box sess))))
    (and (list? cur)
         (and (assoc id cur) #t))))

(define (repl-session-try-reserve-id! sess id token cancel-thunk)
  (let ((box (repl-session-inflight-box sess))
        (cap (repl-server-max-inflight-requests (repl-session-server sess)))
        (entry (%make-repl-inflight-entry token cancel-thunk)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (cond
         ((or (eq? cur 'closed)
              (atomic-box-ref (repl-session-closed-box sess)))
          'closed)
         ((assoc id cur) 'duplicate)
         ((>= (length cur) cap) 'overloaded)
         (else
          (let ((next (cons (cons id entry) cur)))
            (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                'ok
                (loop)))))))))

(define (repl-session-release-id! sess id token)
  (let ((box (repl-session-inflight-box sess)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (when (list? cur)
          (let ((removed? #f))
            (let ((next
                   (filter (lambda (p)
                             (if (and (equal? (car p) id)
                                      (eq? (repl-inflight-token (cdr p)) token))
                                 (begin
                                   (set! removed? #t)
                                   #f)
                                 #t))
                           cur)))
              (when removed?
                (unless (eq? (atomic-box-compare-and-swap! box cur next) cur)
                  (loop))))))))))

(define (repl-session-cancel-id! sess req-id)
  (let ((cur (atomic-box-ref (repl-session-inflight-box sess))))
    (and (list? cur)
         (let ((pair (assoc req-id cur)))
           (when pair
             (let ((thunk (repl-inflight-cancel-thunk (cdr pair))))
               (when thunk
                 (false-if-exception (thunk)))))
           (and pair #t)))))

(define (repl-session-drain-inflight! sess)
  (let ((prev (atomic-box-swap! (repl-session-inflight-box sess) 'closed)))
    (if (list? prev)
        (map cdr prev)
        '())))

(define (repl-session-close! sess)
  (when (not (atomic-box-compare-and-swap! (repl-session-closed-box sess) #f #t))
    (repl-wq-close! (repl-session-write-queue sess))
    (atomic-box-swap! (repl-session-eval-lanes-box sess) 'closed)
    (let ((entries (repl-session-drain-inflight! sess)))
      (for-each (lambda (e)
                  (let ((thunk (repl-inflight-cancel-thunk e)))
                    (when thunk
                      (false-if-exception (thunk)))))
                entries))
    (repl-server-unregister-session! (repl-session-server sess) sess)
    (repl-socket-close! (repl-session-sock sess))
    (signal-condition! (repl-session-closed-cond sess)))
  #t)

(define (repl-session-enqueue! sess item)
  (if (atomic-box-ref (repl-session-closed-box sess))
      'closed
      (let ((res (repl-wq-push! (repl-session-write-queue sess) item)))
        (when (eq? res 'overflow)
          (repl-session-close! sess))
        res)))

(define (repl-session-send-response! sess id envelope)
  (if (atomic-box-ref (repl-session-closed-box sess))
      'closed
      (repl-session-enqueue! sess (cons 'frame (repl-safe-encode-response id envelope)))))

(define (repl-session-notify! sess method params)
  (if (atomic-box-ref (repl-session-closed-box sess))
      'closed
      (let ((enc (encode-rpc-frame (make-rpc-notification method params))))
        (if (ok? enc)
            (repl-session-enqueue! sess (cons 'frame (ok-value enc)))
            'error))))

(define (repl-session-flush-and-close! sess bv)
  (let ((res (repl-session-enqueue! sess (cons 'flush-and-close bv))))
    (when (eq? res 'ok)
      (spawn-fiber
       (lambda ()
         (perform-operation
          (choice-operation
           (wait-operation (repl-session-closed-cond sess))
           (wrap-operation (sleep-operation %repl-flush-close-timeout-s)
                           (lambda () (repl-session-close! sess))))))))))

(define (repl-session-run-writer! sess)
  (let ((sock (repl-session-sock sess))
        (wq (repl-session-write-queue sess))
        (stop-op (wrap-operation (wait-operation (repl-session-closed-cond sess))
                                 (lambda () 'stopped))))
    (let loop ()
      (let ((item (repl-wq-pop! wq stop-op)))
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

;;; --- Per-session lock-free ordered eval lanes ---

(define-record-type <repl-lane-job>
  (%make-repl-lane-job id token cancelled-box started-box cancel-active-box run-fn)
  repl-lane-job?
  (id repl-lane-job-id)
  (token repl-lane-job-token)
  (cancelled-box repl-lane-job-cancelled-box)
  (started-box repl-lane-job-started-box)
  (cancel-active-box repl-lane-job-cancel-active-box)
  (run-fn repl-lane-job-run-fn))

(define (repl-valid-lane-id? x)
  (or (symbol? x)
      (and (nul-free-string? x)
           (> (string-length x) 0)
           (<= (bytevector-length (string->utf8 x)) 128))))

(define (repl-valid-opt-level? x)
  (or (not x)
      (exact-int-in-range? x 0 3)))

(define (repl-parse-lane-opts params)
  ;; Returns (values #t concurrent? lane-id) or (values #f err-message #f).
  (let* ((conc-pair (assq 'concurrent? params))
         (conc? (if conc-pair (cdr conc-pair) #f))
         (lane-pair (assq 'lane params))
         (has-lane? (and lane-pair (cdr lane-pair) #t))
         (lane-val (and lane-pair (cdr lane-pair))))
    (cond
     ((not (boolean? conc?))
      (values #f "'concurrent? must be boolean" #f))
     ((and lane-pair lane-val (not (repl-valid-lane-id? lane-val)))
      (values #f "'lane must be a symbol or non-empty NUL-free string <= 128 bytes" #f))
     ((and conc? has-lane?)
      (values #f "cannot specify both 'concurrent? #t and 'lane" #f))
     (else
      (values #t conc? (or lane-val 'default))))))

(define (repl-parse-eval-common-opts method-label params default-whole-unit?)
  ;; Validates capture-output?, optimization-level, whole-unit?, concurrent?, lane.
  ;; Returns (values #t capture? opt-level whole-unit? conc? lane-id)
  ;;      or (values #f err-message #f #f #f #f).
  (let* ((cap-pair (assq 'capture-output? params))
         (capture? (if cap-pair (cdr cap-pair) #t))
         (opt-pair (assq 'optimization-level params))
         (opt-level (and opt-pair (cdr opt-pair)))
         (unit-pair (assq 'whole-unit? params))
         (whole-unit? (if unit-pair (cdr unit-pair) default-whole-unit?)))
    (call-with-values (lambda () (repl-parse-lane-opts params))
      (lambda (lane-ok? conc? lane-id)
        (cond
         ((not lane-ok?)
          (values #f (string-append method-label ": " conc?) #f #f #f #f))
         ((not (boolean? capture?))
          (values #f (string-append method-label " 'capture-output? must be boolean") #f #f #f #f))
         ((not (repl-valid-opt-level? opt-level))
          (values #f (string-append method-label " 'optimization-level must be #f or exact integer in [0, 3]") #f #f #f #f))
         ((not (boolean? whole-unit?))
          (values #f (string-append method-label " 'whole-unit? must be boolean") #f #f #f #f))
         (else
          (values #t capture? opt-level whole-unit? conc? lane-id)))))))

(define (repl-lanes-update-entry alist lane-id new-q)
  (map (lambda (p)
         (if (equal? (car p) lane-id)
             (cons lane-id new-q)
             p))
       alist))

(define (repl-lanes-remove-entry alist lane-id)
  (filter (lambda (p) (not (equal? (car p) lane-id))) alist))

(define (repl-session-enqueue-lane-job! sess lane-id job)
  (let ((box (repl-session-eval-lanes-box sess)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (if (or (eq? cur 'closed)
                (atomic-box-ref (repl-session-closed-box sess)))
            'closed
            (let ((hit (assoc lane-id cur)))
              (if (not hit)
                  (let ((next (cons (cons lane-id (cons '() '())) cur)))
                    (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                        'run-now
                        (loop)))
                  (let* ((q (cdr hit))
                         (new-q (cons (car q) (cons job (cdr q))))
                         (next (repl-lanes-update-entry cur lane-id new-q)))
                    (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                        'queued
                        (loop))))))))))

(define (repl-session-pop-lane-job! sess lane-id)
  (let ((box (repl-session-eval-lanes-box sess)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (if (eq? cur 'closed)
            'done
            (let ((hit (assoc lane-id cur)))
              (if (not hit)
                  'done
                  (let* ((q (cdr hit))
                         (front (car q))
                         (back (cdr q)))
                    (cond
                     ((pair? front)
                      (let ((next (repl-lanes-update-entry cur lane-id (cons (cdr front) back))))
                        (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                            (car front)
                            (loop))))
                     ((pair? back)
                      (let* ((rev (reverse back))
                             (next (repl-lanes-update-entry cur lane-id (cons (cdr rev) '()))))
                        (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                            (car rev)
                            (loop))))
                     (else
                      (let ((next (repl-lanes-remove-entry cur lane-id)))
                        (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                            'done
                            (loop)))))))))))))

(define (repl-run-lane-job! sess job)
  (let ((started-box (repl-lane-job-started-box job))
        (id (repl-lane-job-id job))
        (token (repl-lane-job-token job)))
    (when (not (atomic-box-compare-and-swap! started-box #f 'running))
      (let ((reply
             (with-exception-handler
               (lambda (ex)
                 (make-rpc-response-err
                  id RPC_ERR_INTERNAL
                  (if (exception-with-message? ex)
                      (exception-message ex)
                      (format #f "internal error: ~s" ex))))
               (lambda ()
                 ((repl-lane-job-run-fn job) job))
               #:unwind? #t)))
        (atomic-box-set! started-box 'done)
        (repl-session-release-id! sess id token)
        (unless (atomic-box-ref (repl-session-closed-box sess))
          (repl-session-send-response! sess id reply))))))

(define (repl-run-lane-worker! sess lane-id first-job)
  (let loop ((job first-job))
    (repl-run-lane-job! sess job)
    (let ((nxt (repl-session-pop-lane-job! sess lane-id)))
      (unless (eq? nxt 'done)
        (loop nxt)))))

(define (repl-submit-lane-request! sess id concurrent? lane-id run-fn)
  (let* ((token (list 'lane-job))
         (cancelled-box (make-atomic-box #f))
         (started-box (make-atomic-box #f))
         (cancel-active-box (make-atomic-box #f))
         (job (%make-repl-lane-job id token cancelled-box started-box cancel-active-box run-fn))
         (cancel-thunk
          (lambda ()
            (atomic-box-set! cancelled-box #t)
            (let ((prev (atomic-box-compare-and-swap! started-box #f 'cancelled-queued)))
              (cond
               ((not prev)
                (repl-session-release-id! sess id token)
                (unless (atomic-box-ref (repl-session-closed-box sess))
                  (repl-session-send-response!
                   sess id
                   (make-rpc-response-err id
                                          RPC_ERR_CANCELLED
                                          "request-cancelled"
                                          #:data '((kind . interrupted)
                                                   (queued? . #t))))))
               ((eq? prev 'running)
                (let ((act (atomic-box-ref cancel-active-box)))
                  (when act
                    (false-if-exception (act)))))))))
         (reserve-res (repl-session-try-reserve-id! sess id token cancel-thunk)))
    (cond
     ((eq? reserve-res 'closed) #f)
     ((eq? reserve-res 'duplicate)
      (repl-session-send-response! sess id (repl-make-duplicate-id-response id)))
     ((eq? reserve-res 'overloaded)
      (repl-session-send-response!
       sess id (repl-make-overloaded-inflight-response (repl-session-server sess) id)))
     (concurrent?
      (spawn-fiber (lambda () (repl-run-lane-job! sess job))))
     (else
      (let ((enq (repl-session-enqueue-lane-job! sess lane-id job)))
        (cond
         ((eq? enq 'closed)
          (repl-session-release-id! sess id token))
         ((eq? enq 'run-now)
          (spawn-fiber (lambda () (repl-run-lane-worker! sess lane-id job))))
         (else #t)))))))

;;; --- Server RPC method handlers ---

(define (repl-run-cancellable-eval! sess id concurrent? lane-id launch-handle format-result)
  (let ((srv (repl-session-server sess)))
    (repl-submit-lane-request!
     sess id concurrent? lane-id
     (lambda (job)
       (let ((cancelled-box (repl-lane-job-cancelled-box job))
             (cancel-active-box (repl-lane-job-cancel-active-box job)))
         (cond
          ((or (atomic-box-ref cancelled-box)
               (atomic-box-ref (repl-session-closed-box sess)))
           (make-rpc-response-err id
                                  RPC_ERR_CANCELLED
                                  "request-cancelled"
                                  #:data '((kind . interrupted))))
          ((not (repl-server-try-acquire-eval-slot! srv))
           (repl-make-overloaded-eval-response srv id))
          (else
           (let ((slot-released? (make-atomic-box #f)))
             (define (release-slot!)
               (when (not (atomic-box-compare-and-swap! slot-released? #f #t))
                 (repl-server-release-eval-slot! srv)))
             (let ((reply
                    (with-exception-handler
                      (lambda (ex)
                        (release-slot!)
                        (make-rpc-response-err
                         id RPC_ERR_INTERNAL
                         (if (exception-with-message? ex)
                             (exception-message ex)
                             (format #f "internal error: ~s" ex))))
                      (lambda ()
                        (let ((handle (launch-handle)))
                          (atomic-box-set! cancel-active-box
                                           (lambda () (eval-handle-interrupt! handle)))
                          (when (or (atomic-box-ref cancelled-box)
                                    (atomic-box-ref (repl-session-closed-box sess)))
                            (false-if-exception (eval-handle-interrupt! handle)))
                          (let ((res (eval-handle-await handle)))
                            (format-result res))))
                      #:unwind? #t)))
               (release-slot!)
               reply)))))))))

(define (repl-handle-eval-region! sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (code (assq-ref params 'code))
         (mod-param (assq-ref params 'module))
         (filename (or (assq-ref params 'filename) "repl"))
         (line (or (assq-ref params 'line) 0))
         (col (or (assq-ref params 'col) 0)))
    (call-with-values
      (lambda () (repl-parse-eval-common-opts "eval/region" params #f))
      (lambda (opts-ok? capture?-or-err opt-level whole-unit? conc? lane-id)
        (cond
         ((not opts-ok?)
          (repl-session-send-response!
           sess id (make-rpc-response-err id RPC_ERR_INVALID_PARAMS capture?-or-err)))
         ((not (string? code))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region requires string param 'code")))
         ((and mod-param (not (valid-module-name? mod-param)))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region 'module must be symbol list")))
         ((not (nul-free-string? filename))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region 'filename must be NUL-free string")))
         ((not (and (repl-i32-nonneg? line) (repl-i32-nonneg? col)))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/region 'line and 'col must be exact integers in [0, 2147483647]")))
         (else
          (repl-run-cancellable-eval!
           sess id conc? lane-id
           (lambda ()
             (let ((mod (or mod-param (atomic-box-ref (repl-session-module-box sess)))))
               (image-eval-async img code
                                 #:module mod
                                 #:filename filename
                                 #:line line
                                 #:col col
                                 #:capture-output? capture?-or-err
                                 #:optimization-level opt-level
                                 #:whole-unit? whole-unit?)))
           (lambda (res) (repl-eval-result->response img id res)))))))))

(define (repl-handle-eval-file-region! sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (path (assq-ref params 'path))
         (start-line (assq-ref params 'start-line))
         (end-line (assq-ref params 'end-line))
         (mod-param (assq-ref params 'module)))
    (call-with-values
      (lambda () (repl-parse-eval-common-opts "eval/file-region" params #f))
      (lambda (opts-ok? capture?-or-err opt-level whole-unit? conc? lane-id)
        (cond
         ((not opts-ok?)
          (repl-session-send-response!
           sess id (make-rpc-response-err id RPC_ERR_INVALID_PARAMS capture?-or-err)))
         ((not (nul-free-string? path))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/file-region requires NUL-free string 'path")))
         ((not (and (repl-i32-pos? start-line) (repl-i32-pos? end-line) (>= end-line start-line)))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/file-region requires 1-based start-line <= end-line within [1, 2147483647]")))
         ((and mod-param (not (valid-module-name? mod-param)))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "eval/file-region 'module must be symbol list")))
         (else
          (repl-run-cancellable-eval!
           sess id conc? lane-id
           (lambda ()
             (let ((mod (or mod-param (atomic-box-ref (repl-session-module-box sess)))))
               (image-eval-file-region-async img path start-line end-line
                                             #:module mod
                                             #:capture-output? capture?-or-err
                                             #:optimization-level opt-level
                                             #:whole-unit? whole-unit?)))
           (lambda (res) (repl-eval-result->response img id res)))))))))

(define (repl-handle-file-load! sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (path (assq-ref params 'path))
         (mod (assq-ref params 'module)))
    (call-with-values
      (lambda () (repl-parse-eval-common-opts "file/load" params #t))
      (lambda (opts-ok? capture?-or-err opt-level whole-unit? conc? lane-id)
        (cond
         ((not opts-ok?)
          (repl-session-send-response!
           sess id (make-rpc-response-err id RPC_ERR_INVALID_PARAMS capture?-or-err)))
         ((not (nul-free-string? path))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "file/load requires NUL-free string 'path")))
         ((and mod (not (valid-module-name? mod)))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "file/load 'module must be #f or symbol list")))
         (else
          (repl-run-cancellable-eval!
           sess id conc? lane-id
           (lambda ()
             (image-load-file-async img path
                                    #:module mod
                                    #:capture-output? capture?-or-err
                                    #:optimization-level opt-level
                                    #:whole-unit? whole-unit?))
           (lambda (res) (repl-eval-result->response img id res)))))))))

(define (repl-handle-module-reload! sess id params)
  (let* ((img (repl-server-image (repl-session-server sess)))
         (mod (assq-ref params 'module)))
    (call-with-values
      (lambda () (repl-parse-eval-common-opts "module/reload" params #t))
      (lambda (opts-ok? capture?-or-err opt-level whole-unit? conc? lane-id)
        (cond
         ((not opts-ok?)
          (repl-session-send-response!
           sess id (make-rpc-response-err id RPC_ERR_INVALID_PARAMS capture?-or-err)))
         ((not (valid-module-name? mod))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS "module/reload requires symbol list 'module")))
         (else
          (repl-run-cancellable-eval!
           sess id conc? lane-id
           (lambda ()
             (image-reload-module-async! img mod
                                         #:capture-output? capture?-or-err
                                         #:optimization-level opt-level
                                         #:whole-unit? whole-unit?))
           (lambda (res)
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
               (let ((ev-err (err-error res)))
                 (if (eq? (eval-error-kind ev-err) 'interrupted)
                     (repl-eval-error->response img id ev-err)
                     (let ((ref (image-register-object! img ev-err)))
                       (make-rpc-response-err
                        id
                        RPC_ERR_RELOAD_FAILED
                        (eval-error-message ev-err)
                        #:data `((kind . ,(eval-error-kind ev-err))
                                 (error-object-id . ,(object-ref-id ref))
                                 (frames . ,(map repl-stack-frame->wire (eval-error-frames ev-err)))))))))
              ((kernel-error? (err-error res))
               (let ((ke (err-error res)))
                 (if (= (kernel-error-errno ke) GM_ENOENT)
                     (make-rpc-response-err id RPC_ERR_NOT_FOUND (kernel-error-message ke))
                     (make-rpc-response-err id RPC_ERR_RELOAD_FAILED (kernel-error-message ke)))))
              (else
               (make-rpc-response-err id RPC_ERR_RELOAD_FAILED
                                      (repl-format-any-error (err-error res)))))))))))))

(define (repl-handle-inspect-describe ctx params)
  (let* ((img (rpc-context-image ctx))
         (target (assq-ref params 'target))
         (obj-id (assq-ref params 'object-id))
         (sym (assq-ref params 'symbol))
         (mod (assq-ref params 'module))
         (sess-mod (rpc-context-module ctx)))
    (cond
     ((eq? target 'image)
      (let ((desc (describe-image img)))
        (ok `((description . ,(description->wire desc))
              (text . ,(format-description desc))))))
     (obj-id
      (if (not (exact-pos-int? obj-id))
          (err (make-rpc-error RPC_ERR_INVALID_PARAMS "object-id must be positive integer"))
          (result-map
           (lambda (desc)
             `((description . ,(description->wire desc))
               (text . ,(format-description desc))))
           (describe-object img obj-id))))
     (sym
      (let ((ctx-mod (or mod sess-mod)))
        (cond
         ((not (symbol? sym))
          (err (make-rpc-error RPC_ERR_INVALID_PARAMS "'symbol must be a symbol")))
         ((not (valid-module-name? ctx-mod))
          (err (make-rpc-error RPC_ERR_INVALID_PARAMS "'module must be a symbol list")))
         (else
          (result-map
           (lambda (desc)
             `((description . ,(description->wire desc))
               (text . ,(format-description desc))))
           (describe-symbol img sym #:module ctx-mod))))))
     (mod
      (if (not (valid-module-name? mod))
          (err (make-rpc-error RPC_ERR_INVALID_PARAMS "'module must be a symbol list"))
          (result-map
           (lambda (desc)
             `((description . ,(description->wire desc))
               (text . ,(format-description desc))))
           (describe-module img mod))))
     (else
      (err (make-rpc-error
            RPC_ERR_INVALID_PARAMS
            "inspect/describe requires one of 'target=image, 'object-id, 'symbol, or 'module"))))))

(define (repl-valid-slot-key? k)
  (or (symbol? k) (string? k) (exact-nonneg-int? k)))

(define (repl-handle-inspect-slot ctx params)
  (let* ((img (rpc-context-image ctx))
         (obj-id (assq-ref params 'object-id))
         (path-pair (assq 'path params))
         (key-pair (assq 'key params)))
    (cond
     ((not (exact-pos-int? obj-id))
      (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/slot requires positive integer 'object-id")))
     (path-pair
      (let ((path (cdr path-pair)))
        (if (not (and (list? path) (every repl-valid-slot-key? path)))
            (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/slot 'path must be list of slot keys"))
            (result-map
             (lambda (desc)
               `((description . ,(description->wire desc))
                 (text . ,(format-description desc))))
             (inspect-path img obj-id path)))))
     (key-pair
      (let ((key (cdr key-pair)))
        (if (not (repl-valid-slot-key? key))
            (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/slot 'key must be symbol, string, or non-negative integer"))
            (result-map
             (lambda (desc)
               `((description . ,(description->wire desc))
                 (text . ,(format-description desc))))
             (inspect-slot img obj-id key)))))
     (else
      (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/slot requires 'key or 'path"))))))

(define (repl-handle-inspect-apropos ctx params)
  (let* ((img (rpc-context-image ctx))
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
      (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/apropos requires string 'pattern")))
     ((and mod (not (valid-module-name? mod)))
      (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/apropos 'module must be #f or symbol list")))
     ((not (and (boolean? exported-only?) (boolean? include-docs?)))
      (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/apropos boolean flags invalid")))
     ((not (exact-nonneg-int? limit))
      (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/apropos 'limit must be non-negative integer")))
     (else
      (let ((hits (apropos img pattern
                           #:module mod
                           #:exported-only? exported-only?
                           #:include-docs? include-docs?
                           #:limit limit)))
        (ok `((hits . ,(map apropos-hit->wire hits))
              (text . ,(format-apropos-hits hits))
              (count . ,(length hits)))))))))

(define (repl-handle-inspect-source ctx params)
  (let* ((img (rpc-context-image ctx))
         (obj-id (assq-ref params 'object-id))
         (sym (assq-ref params 'symbol))
         (mod (assq-ref params 'module))
         (ctx-mod (or (assq-ref params 'context-module)
                      (and sym mod)
                      (rpc-context-module ctx)))
         (excerpt? (and (assq-ref params 'excerpt?) #t))
         (before (or (assq-ref params 'before) 2))
         (after (or (assq-ref params 'after) 8)))
    (cond
     ((not (and (exact-nonneg-int? before) (exact-nonneg-int? after)))
      (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/source 'before and 'after must be non-negative integers")))
     ((not (valid-module-name? ctx-mod))
      (err (make-rpc-error RPC_ERR_INVALID_PARAMS "inspect/source context module must be symbol list")))
     (else
      (let ((target-res
             (cond
              (obj-id
               (if (exact-pos-int? obj-id)
                   (find-source img obj-id #:module ctx-mod)
                   (err (make-kernel-error 'inspect/source GM_EINVAL "object-id must be positive integer"))))
              (sym
               (if (symbol? sym)
                   (find-source img sym #:module ctx-mod)
                   (err (make-kernel-error 'inspect/source GM_EINVAL "symbol must be a symbol"))))
              (mod
               (if (valid-module-name? mod)
                   (find-source img mod #:module ctx-mod)
                   (err (make-kernel-error 'inspect/source GM_EINVAL "module must be a symbol list"))))
              (else
               (err (make-kernel-error 'inspect/source GM_EINVAL
                                       "inspect/source requires 'symbol, 'object-id, or 'module"))))))
        (result-map
         (lambda (loc)
           (let ((ex-lines (and excerpt?
                                (let ((ex-res (source-loc-excerpt loc #:before before #:after after)))
                                  (and (ok? ex-res)
                                       (repl-bound-wire-excerpt (ok-value ex-res)))))))
             `((source . ,(source-loc->wire loc))
               (text . ,(format-source-loc loc))
               (excerpt . ,ex-lines))))
         target-res))))))

(define (repl-handle-session-hello ctx _params)
  (let* ((srv (rpc-context-server ctx))
         (reg (repl-server-registry srv)))
    (ok `((protocol-version . ,%wire-protocol-version)
          (guixmacs-version . ,(gm-kernel-version))
          (guile-version . ,(effective-version))
          (gc-backend . ,(gc-backend))
          (kernel-abi . ,(gm-kernel-abi-version))
          (module . ,(rpc-context-module ctx))
          (capabilities . ,(rpc-registry-capabilities #:registry reg #:server srv))))))

(define (repl-handle-rpc-ping ctx params)
  (ok `((pong . #t)
        (uptime-ns . ,(live-image-uptime-ns (rpc-context-image ctx)))
        (nonce . ,(assq-ref params 'nonce)))))

(define (repl-handle-rpc-describe ctx _params)
  (let* ((srv (rpc-context-server ctx))
         (reg (repl-server-registry srv)))
    (ok (rpc-registry-describe #:registry reg #:server srv))))

(define (repl-handle-rpc-shutdown! sess id _params)
  (let ((srv (repl-session-server sess)))
    (if (not (repl-server-allow-shutdown? srv))
        (repl-session-send-response!
         sess id
         (make-rpc-response-err id RPC_ERR_METHOD_NOT_FOUND "rpc/shutdown disabled"))
        (let* ((bv (repl-safe-encode-response
                    id (make-rpc-response-ok id '((shutting-down . #t)))))
               (res (repl-session-enqueue!
                     sess
                     (cons 'frame-then-thunk
                           (cons bv (lambda () (stop-repl-server! srv)))))))
          (if (eq? res 'ok)
              (spawn-fiber
               (lambda ()
                 (let ((ev (perform-operation
                            (choice-operation
                             (wrap-operation (wait-operation (repl-server-stop-cond srv))
                                             (lambda () 'stopping))
                             (wrap-operation (wait-operation (repl-session-closed-cond sess))
                                             (lambda () 'session-closed))
                             (wrap-operation (sleep-operation %repl-flush-close-timeout-s)
                                             (lambda () 'timeout))))))
                   (unless (eq? ev 'stopping)
                     (stop-repl-server! srv)))))
              (stop-repl-server! srv))))))

(define (repl-handle-module-set! sess id params)
  (let ((mod-name (assq-ref params 'module)))
    (call-with-values (lambda () (repl-parse-lane-opts params))
      (lambda (lane-ok? conc? lane-id)
        (cond
         ((not lane-ok?)
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS
                                  (string-append "module/set: " conc?))))
         ((not (valid-module-name? mod-name))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_INVALID_PARAMS
                                  "module/set requires non-empty symbol list 'module")))
         (else
          (repl-submit-lane-request!
           sess id conc? lane-id
           (lambda (job)
             (if (or (atomic-box-ref (repl-lane-job-cancelled-box job))
                     (atomic-box-ref (repl-session-closed-box sess)))
                 (make-rpc-response-err id
                                        RPC_ERR_CANCELLED
                                        "request-cancelled"
                                        #:data '((kind . interrupted)))
                 (with-exception-handler
                   (lambda (ex)
                     (make-rpc-response-err
                      id
                      RPC_ERR_NOT_FOUND
                      (if (exception-with-message? ex)
                          (exception-message ex)
                          (format #f "~s" ex))))
                   (lambda ()
                     (let ((m (resolve-user-module! mod-name)))
                       (unless (atomic-box-ref (repl-session-closed-box sess))
                         (atomic-box-set! (repl-session-module-box sess)
                                          (module-name m)))
                       (make-rpc-response-ok id `((module . ,(module-name m))))))
                   #:unwind? #t))))))))))

(define (repl-handle-eval-list ctx _params)
  (let ((img (rpc-context-image ctx)))
    (ok `((evals . ,(map (lambda (h)
                           `((id . ,(eval-handle-id h))
                             (module . ,(eval-handle-module-name h))
                             (filename . ,(eval-handle-filename h))
                             (line . ,(eval-handle-line h))
                             (started-ns . ,(eval-handle-started-ns h))
                             (done? . ,(eval-handle-done? h))
                             (interrupted? . ,(eval-handle-interrupted? h))))
                         (image-active-evals img)))))))

(define (repl-handle-rpc-cancel! sess _method params)
  (let* ((req-id (assq-ref params 'id))
         (eval-id (assq-ref params 'eval-id))
         (img (repl-server-image (repl-session-server sess))))
    (cond
     ((and req-id (valid-rpc-id? req-id))
      (repl-session-cancel-id! sess req-id))
     ((and eval-id (exact-pos-int? eval-id))
      (let ((h (image-lookup-eval img eval-id)))
        (when h
          (eval-handle-interrupt! h)))))))

;;; --- Built-in RPC Registry Seeders ---

(define (register-core-rpc-handlers! reg)
  (unless (rpc-registry? reg)
    (raise-assertion-error 'register-core-rpc-handlers!
                           (format #f "expected rpc-registry, got ~s" reg)))
  (register-rpc-method!
   'session/hello repl-handle-session-hello
   #:registry reg #:mode 'sync
   #:doc "Negotiate protocol version, runtime metadata, and dynamic server capabilities."
   #:params '((client-name #f "Optional client identifier string")
              (protocol-version #f "Requested wire protocol version")))
  (register-rpc-method!
   'rpc/ping repl-handle-rpc-ping
   #:registry reg #:mode 'sync
   #:doc "Return server liveness, uptime in nanoseconds, and optional echoed nonce."
   #:params '((nonce #f "Optional value echoed back in response")))
  (register-rpc-method!
   'rpc/describe repl-handle-rpc-describe
   #:registry reg #:mode 'sync
   #:doc "Return structured metadata for all active RPC methods and notifications.")
  (%register-raw-rpc-notification!
   reg 'rpc/cancel repl-handle-rpc-cancel!
   #:doc "Request cancellation of an in-flight RPC request by session id or active eval-id."
   #:params '((id #f "Session-local in-flight request id")
              (eval-id #f "Image-global active eval handle id")))
  reg)

(define (register-builtin-rpc-handlers! reg)
  (unless (rpc-registry? reg)
    (raise-assertion-error 'register-builtin-rpc-handlers!
                           (format #f "expected rpc-registry, got ~s" reg)))
  (register-core-rpc-handlers! reg)
  (%register-raw-rpc-method!
   reg 'rpc/shutdown repl-handle-rpc-shutdown!
   #:doc "Gracefully flush reply and stop the REPL server."
   #:enabled? repl-server-allow-shutdown?)
  (register-rpc-method!
   'eval/list repl-handle-eval-list
   #:registry reg #:mode 'sync
   #:doc "List currently active concurrent evaluations in the live image.")
  (%register-raw-rpc-method!
   reg 'module/set repl-handle-module-set!
   #:doc "Switch the current session evaluation module."
   #:params '((module #t "Non-empty list of valid module name symbols")
              (concurrent? #f "Bypass per-session FIFO lane (default #f)")
              (lane #f "Optional lane symbol or non-empty string (default 'default)")))
  (%register-raw-rpc-method!
   reg 'eval/region repl-handle-eval-region!
   #:doc "Evaluate Scheme source code string in a target module with output capture."
   #:params '((code #t "Scheme source code string")
              (module #f "Target module symbol list")
              (filename #f "Source filename for backtraces")
              (line #f "0-based starting line")
              (col #f "0-based starting column")
              (capture-output? #f "Capture stdout/stderr/warnings (default #t)")
              (optimization-level #f "Guile compiler optimization level 0..3 (default 0)")
              (whole-unit? #f "Compile all forms together via read-and-compile (default #f)")
              (concurrent? #f "Bypass per-session FIFO lane (default #f)")
              (lane #f "Optional lane symbol or non-empty string (default 'default)")))
  (%register-raw-rpc-method!
   reg 'eval/file-region repl-handle-eval-file-region!
   #:doc "Evaluate a 1-based inclusive line slice of a Scheme source file."
   #:params '((path #t "UTF-8 file path")
              (start-line #t "1-based inclusive start line")
              (end-line #t "1-based inclusive end line")
              (module #f "Target module symbol list")
              (capture-output? #f "Capture stdout/stderr/warnings (default #t)")
              (optimization-level #f "Guile compiler optimization level 0..3 (default 0)")
              (whole-unit? #f "Compile slice together via read-and-compile (default #f)")
              (concurrent? #f "Bypass per-session FIFO lane (default #f)")
              (lane #f "Optional lane symbol or non-empty string (default 'default)")))
  (%register-raw-rpc-method!
   reg 'file/load repl-handle-file-load!
   #:doc "Load and evaluate a Scheme source file."
   #:params '((path #t "UTF-8 file path")
              (module #f "Optional target module symbol list")
              (capture-output? #f "Capture stdout/stderr/warnings (default #t)")
              (optimization-level #f "Guile compiler optimization level 0..3 (default 0)")
              (whole-unit? #f "Compile whole file via read-and-compile (default #t)")
              (concurrent? #f "Bypass per-session FIFO lane (default #f)")
              (lane #f "Optional lane symbol or non-empty string (default 'default)")))
  (%register-raw-rpc-method!
   reg 'module/reload repl-handle-module-reload!
   #:doc "Hot-reload a module from source with staged interface reconciliation."
   #:params '((module #t "Non-empty list of valid module name symbols")
              (capture-output? #f "Capture stdout/stderr/warnings (default #t)")
              (optimization-level #f "Guile compiler optimization level 0..3 (default 0)")
              (whole-unit? #f "Compile whole module via read-and-compile (default #t)")
              (concurrent? #f "Bypass per-session FIFO lane (default #f)")
              (lane #f "Optional lane symbol or non-empty string (default 'default)")))
  (register-rpc-method!
   'inspect/describe repl-handle-inspect-describe
   #:registry reg #:mode 'async
   #:doc "Describe the live image, an object id, a symbol, or a loaded module."
   #:params '((target #f "Optional special target symbol (e.g. 'image)")
              (object-id #f "Positive live object table id")
              (symbol #f "Symbol to describe")
              (module #f "Module symbol list")))
  (register-rpc-method!
   'inspect/slot repl-handle-inspect-slot
   #:registry reg #:mode 'async
   #:doc "Drill down into a slot or path of a registered live object."
   #:params '((object-id #t "Positive live object table id")
              (key #f "Single slot key (symbol, string, or non-negative integer)")
              (path #f "List of slot keys for multi-step drill-down")))
  (register-rpc-method!
   'inspect/apropos repl-handle-inspect-apropos
   #:registry reg #:mode 'async
   #:doc "Search loaded modules for symbols or docstrings matching a pattern."
   #:params '((pattern #t "Case-insensitive search pattern string")
              (module #f "Optional module symbol list scope")
              (exported-only? #f "Restrict to exported bindings")
              (include-docs? #f "Search procedure/macro docstrings")
              (limit #f "Maximum number of hits")))
  (register-rpc-method!
   'inspect/source repl-handle-inspect-source
   #:registry reg #:mode 'async
   #:doc "Resolve source location and optional line excerpt for a symbol, object, or module."
   #:params '((symbol #f "Symbol to locate")
              (object-id #f "Positive live object table id")
              (module #f "Module symbol list")
              (context-module #f "Context module for symbol resolution")
              (excerpt? #f "Include surrounding source lines")
              (before #f "Context lines before target line")
              (after #f "Context lines after target line")))
  reg)

(define (make-builtin-rpc-registry)
  (register-builtin-rpc-handlers! (make-rpc-registry)))

(register-builtin-rpc-handlers! (default-rpc-registry))

(register-describer!
 'guixmacs:rpc-registry rpc-registry?
 (lambda (_img val ref)
   (let ((methods (registered-rpc-methods #:registry val))
         (notifs (registered-rpc-notifications #:registry val)))
     (make-description
      'rpc-registry
      (format #f "rpc-registry (~a methods, ~a notifications)"
              (length methods) (length notifs))
      #:name 'rpc-registry
      #:object-ref ref
      #:meta `((methods . ,methods)
               (notifications . ,notifs)
               (method-count . ,(length methods))
               (notification-count . ,(length notifs))))))
 #:priority 100)

;;; --- Registry-driven Request & Notification Dispatch ---

(define (repl-result->response id res)
  (cond
   ((ok? res)
    (make-rpc-response-ok id (ok-value res)))
   ((err? res)
    (let ((e (err-error res)))
      (cond
       ((rpc-error? e)
        (make-rpc-response-err id
                               (rpc-error-code e)
                               (rpc-error-message e)
                               #:data (rpc-error-data e)))
       ((kernel-error? e)
        (repl-kernel-error->response id e))
       ((utf8-error? e)
        (make-rpc-response-err id RPC_ERR_INVALID_PARAMS (format-utf8-error e)))
       ((wire-error? e)
        (make-rpc-response-err id (wire-error-code e) (wire-error-message e)))
       (else
        (make-rpc-response-err id RPC_ERR_INTERNAL (repl-format-any-error e))))))
   (else
    (make-rpc-response-err id RPC_ERR_INTERNAL "RPC handler returned non-result value"))))

(define (repl-make-session-context sess id method cancel-cond cancelled-box)
  (let* ((srv (repl-session-server sess))
         (img (repl-server-image srv)))
    (make-rpc-context
     #:server srv
     #:image img
     #:id id
     #:method method
     #:get-module (lambda () (atomic-box-ref (repl-session-module-box sess)))
     #:set-module! (lambda (mod-name)
                     (let ((m (resolve-user-module! mod-name)))
                       (unless (atomic-box-ref (repl-session-closed-box sess))
                         (atomic-box-set! (repl-session-module-box sess)
                                          (module-name m)))
                       (module-name m)))
     #:closed? (lambda () (atomic-box-ref (repl-session-closed-box sess)))
     #:closed-operation (wait-operation (repl-session-closed-cond sess))
     #:cancelled? (lambda () (and cancelled-box (atomic-box-ref cancelled-box)))
     #:cancel-operation (and cancel-cond (wait-operation cancel-cond))
     #:notify! (lambda (m p) (repl-session-notify! sess m p)))))

(define (repl-dispatch-request! sess id method params)
  (if (repl-session-inflight-has? sess id)
      (repl-session-send-response! sess id (repl-make-duplicate-id-response id))
      (let* ((srv (repl-session-server sess))
             (reg (repl-server-registry srv))
             (entry (lookup-rpc-method method #:registry reg)))
        (cond
         ((not entry)
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_METHOD_NOT_FOUND
                                  (format #f "unknown RPC method: ~a" method))))
         ((and (rpc-method-entry-enabled? entry)
               (not (false-if-exception ((rpc-method-entry-enabled? entry) srv))))
          (repl-session-send-response!
           sess id
           (make-rpc-response-err id RPC_ERR_METHOD_NOT_FOUND
                                  (format #f "~a disabled" method))))
         (else
          (let ((mode (rpc-method-entry-mode entry))
                (handler (rpc-method-entry-handler entry)))
            (case mode
              ((raw)
               (with-exception-handler
                 (lambda (ex)
                   (repl-session-send-response!
                    sess id
                    (make-rpc-response-err
                     id RPC_ERR_INTERNAL
                     (if (exception-with-message? ex)
                         (exception-message ex)
                         (format #f "internal error: ~s" ex)))))
                 (lambda () (handler sess id params))
                 #:unwind? #t))
              ((sync)
               (let* ((ctx (repl-make-session-context sess id method #f #f))
                      (reply
                       (with-exception-handler
                         (lambda (ex)
                           (make-rpc-response-err
                            id RPC_ERR_INTERNAL
                            (if (exception-with-message? ex)
                                (exception-message ex)
                                (format #f "internal error: ~s" ex))))
                         (lambda ()
                           (repl-result->response id (handler ctx params)))
                         #:unwind? #t)))
                 (repl-session-send-response! sess id reply)))
              ((async)
               (let* ((token (list 'in-flight))
                      (cancel-cond (make-condition))
                      (cancelled-box (make-atomic-box #f))
                      (cancel-thunk (lambda ()
                                      (atomic-box-set! cancelled-box #t)
                                      (signal-condition! cancel-cond)))
                      (rres (repl-session-try-reserve-id! sess id token cancel-thunk)))
                 (cond
                  ((eq? rres 'closed) #f)
                  ((eq? rres 'duplicate)
                   (repl-session-send-response! sess id (repl-make-duplicate-id-response id)))
                  ((eq? rres 'overloaded)
                   (repl-session-send-response!
                    sess id (repl-make-overloaded-inflight-response srv id)))
                  (else
                   (let ((ctx (repl-make-session-context
                               sess id method cancel-cond cancelled-box)))
                     (spawn-fiber
                      (lambda ()
                        (let ((reply
                               (with-exception-handler
                                 (lambda (ex)
                                   (repl-session-release-id! sess id token)
                                   (make-rpc-response-err
                                    id RPC_ERR_INTERNAL
                                    (if (exception-with-message? ex)
                                        (exception-message ex)
                                        (format #f "internal error: ~s" ex))))
                                 (lambda ()
                                   (repl-result->response id (handler ctx params)))
                                 #:unwind? #t)))
                          (repl-session-release-id! sess id token)
                          (repl-session-send-response! sess id reply)))))))))
              (else
               (repl-session-send-response!
                sess id
                (make-rpc-response-err id RPC_ERR_INTERNAL
                                       (format #f "invalid RPC dispatch mode: ~s" mode)))))))))))

(define (repl-dispatch-notification! sess method params)
  (let* ((srv (repl-session-server sess))
         (reg (repl-server-registry srv))
         (entry (lookup-rpc-notification method #:registry reg)))
    (when (and entry
               (or (not (rpc-notification-entry-enabled? entry))
                   (false-if-exception ((rpc-notification-entry-enabled? entry) srv))))
      (let ((mode (rpc-notification-entry-mode entry))
            (handler (rpc-notification-entry-handler entry)))
        (case mode
          ((raw)
           (with-exception-handler
             (lambda (_ex) #f)
             (lambda () (handler sess method params))
             #:unwind? #t))
          ((sync)
           (let ((ctx (repl-make-session-context sess #f method #f #f)))
             (with-exception-handler
               (lambda (_ex) #f)
               (lambda () (handler ctx params))
               #:unwind? #t)))
          ((async)
           (let ((ctx (repl-make-session-context sess #f method #f #f)))
             (spawn-fiber
              (lambda ()
                (with-exception-handler
                  (lambda (_ex) #f)
                  (lambda () (handler ctx params))
                  #:unwind? #t)))))
          (else #f))))))

(define (repl-session-run-reader! sess)
  (let ((sock (repl-session-sock sess))
        (dec (make-frame-decoder))
        (buf (make-bytevector %repl-recv-chunk-size 0))
        (stop-op (wrap-operation (wait-operation (repl-session-closed-cond sess))
                                 (lambda () 'stopped))))
    (let recv-loop ()
      (unless (atomic-box-ref (repl-session-closed-box sess))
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
              (unless (atomic-box-ref (repl-session-closed-box sess))
                (let ((fres (frame-decoder-next! dec)))
                  (cond
                   ((err? fres)
                    (let ((we (err-error fres)))
                      (if (eq? (wire-error-kind we) 'frame-too-large)
                          (let ((notice (encode-rpc-frame
                                         (make-rpc-log-error RPC_ERR_FRAME_TOO_LARGE
                                                             (wire-error-message we)))))
                            (if (ok? notice)
                                (repl-session-flush-and-close! sess (ok-value notice))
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
                    (drain)))))))))))))

(define (repl-classify-accept-errno eno)
  (cond
   ((or (= eno ECONNABORTED) (= eno EPROTO) (= eno EPERM))
    'retry)
   ((or (= eno EMFILE) (= eno ENFILE) (= eno ENOMEM) (= eno ENOBUFS))
    'backoff)
   (else
    'fatal)))

(define (repl-server-send-overloaded-notice! client-port max-clients)
  (let ((notice (encode-rpc-frame
                 (make-rpc-log-error
                  RPC_ERR_OVERLOADED
                  (format #f "server overloaded: max clients (~a) reached" max-clients)
                  #:data `((reason . max-clients)
                           (max-clients . ,max-clients))))))
    (when (ok? notice)
      (repl-call-nonblocking-write
       (lambda ()
         (false-if-exception (send client-port (ok-value notice))))))))

(define (repl-server-accept-client! srv client-port)
  (if (repl-server-sessions-full? srv)
      (begin
        (unless (eq? (atomic-box-ref (repl-server-sessions-box srv)) 'closed)
          (repl-server-send-overloaded-notice! client-port (repl-server-max-clients srv)))
        (false-if-exception ((@ (guile) close-port) client-port))
        #f)
      (let* ((rsock (repl-wrap-socket-port client-port))
             (sess (%make-repl-session srv
                                       rsock
                                       (make-atomic-box '(guile-user))
                                       (make-atomic-box '())
                                       (make-atomic-box '())
                                       (make-repl-write-queue
                                        (repl-server-max-write-queue-frames srv)
                                        (repl-server-max-write-queue-bytes srv))
                                       (make-atomic-box #f)
                                       (make-condition)))
             (reg (repl-server-try-register-session! srv sess)))
        (cond
         ((eq? reg 'ok)
          (spawn-fiber (lambda () (repl-session-run-writer! sess)))
          (spawn-fiber (lambda () (repl-session-run-reader! sess)))
          sess)
         ((eq? reg 'overloaded)
          (repl-server-send-overloaded-notice! client-port (repl-server-max-clients srv))
          (repl-socket-close! rsock)
          #f)
         (else
          (repl-socket-close! rsock)
          #f)))))

(define (repl-server-run-accept-loop! srv)
  (let ((listen-sock (repl-server-listen-sock srv))
        (stop-op (wrap-operation (wait-operation (repl-server-stop-cond srv))
                                 (lambda () 'stopped))))
    (let loop ((backoff %repl-accept-backoff-initial-s))
      (let ((res (perform-operation
                  (choice-operation (repl-socket-accept-operation listen-sock) stop-op))))
        (cond
         ((eq? res 'stopped) #t)
         ((ok? res)
          (let ((client-port (ok-value res)))
            (with-exception-handler
              (lambda (_ex)
                (false-if-exception ((@ (guile) close-port) client-port)))
              (lambda ()
                (repl-server-accept-client! srv client-port))
              #:unwind? #t))
          (loop %repl-accept-backoff-initial-s))
         ((err? res)
          (let* ((ke (err-error res))
                 (eno (and (kernel-error? ke) (kernel-error-errno ke))))
            (case (and (integer? eno) (repl-classify-accept-errno eno))
              ((retry)
               (yield-current-task)
               (loop %repl-accept-backoff-initial-s))
              ((backoff)
               (let ((ev (perform-operation
                          (choice-operation
                           (wrap-operation (sleep-operation backoff) (lambda () 'retry))
                           stop-op))))
                 (unless (eq? ev 'stopped)
                   (loop (min %repl-accept-backoff-max-s (* backoff 2.0))))))
              (else #t))))
         (else #t))))
    ;; Teardown: close all active client sessions, close listener, unlink socket.
    (for-each repl-session-close! (repl-server-drain-sessions! srv))
    (repl-socket-close! listen-sock)
    (repl-safe-unlink-socket! (repl-server-socket-path srv)
                              (repl-server-bound-dev-ino srv))
    (atomic-box-set! (repl-server-running-box srv) #f)
    (signal-condition! (repl-server-stopped-cond srv))))

(define* (start-repl-server #:key
                            (image #f)
                            (socket-path #f)
                            (allow-shutdown? #t)
                            (max-clients %repl-default-max-clients)
                            (max-active-evals %repl-default-max-active-evals)
                            (max-write-queue-frames %repl-default-max-write-queue-frames)
                            (max-write-queue-bytes %repl-default-max-write-queue-bytes)
                            (registry #f)
                            (max-inflight-requests %repl-default-max-inflight-requests))
  (require-fibers-scheduler 'start-repl-server)
  (repl-ignore-sigpipe!)
  (repl-warn-zero-rttime-once!)
  (when (and image (not (live-image? image)))
    (raise-assertion-error 'start-repl-server
                           (format #f "expected live-image or #f, got ~s" image)))
  (unless (boolean? allow-shutdown?)
    (raise-assertion-error 'start-repl-server
                           (format #f "allow-shutdown? must be boolean, got ~s" allow-shutdown?)))
  (unless (exact-pos-int? max-clients)
    (raise-assertion-error 'start-repl-server
                           (format #f "max-clients must be positive exact integer, got ~s"
                                   max-clients)))
  (unless (exact-pos-int? max-active-evals)
    (raise-assertion-error 'start-repl-server
                           (format #f "max-active-evals must be positive exact integer, got ~s"
                                   max-active-evals)))
  (unless (exact-pos-int? max-write-queue-frames)
    (raise-assertion-error 'start-repl-server
                           (format #f "max-write-queue-frames must be positive exact integer, got ~s"
                                   max-write-queue-frames)))
  (unless (exact-pos-int? max-write-queue-bytes)
    (raise-assertion-error 'start-repl-server
                           (format #f "max-write-queue-bytes must be positive exact integer, got ~s"
                                   max-write-queue-bytes)))
  (when (and registry (not (rpc-registry? registry)))
    (raise-assertion-error 'start-repl-server
                           (format #f "expected rpc-registry or #f, got ~s" registry)))
  (unless (exact-pos-int? max-inflight-requests)
    (raise-assertion-error 'start-repl-server
                           (format #f "max-inflight-requests must be positive exact integer, got ~s"
                                   max-inflight-requests)))
  (let ((img (or image (make-live-image)))
        (path (or socket-path (default-repl-socket-path)))
        (reg (or registry (default-rpc-registry))))
    (result-and-then
     (repl-prepare-socket-path! 'start-repl-server path)
     (lambda (_ready)
       (let ((bound-res
              (catch 'system-error
                (lambda ()
                  (let ((sock (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                        (bound? #f))
                    (with-exception-handler
                      (lambda (ex)
                        (false-if-exception ((@ (guile) close-port) sock))
                        (when bound?
                          (false-if-exception (delete-file path)))
                        (raise-exception ex))
                      (lambda ()
                        (bind sock AF_UNIX path)
                        (set! bound? #t)
                        (chmod path #o600)
                        (listen sock 64)
                        (let ((st (lstat path)))
                          (ok (cons sock (cons (stat:dev st) (stat:ino st))))))
                      #:unwind? #t)))
                (lambda args
                  (err (errno->kernel-error 'start-repl-server (system-error-errno args)))))))
         (result-map
          (lambda (pair)
            (let ((sock (car pair))
                  (dev-ino (cdr pair))
                  (rsock #f))
              (with-exception-handler
                (lambda (ex)
                  (if rsock
                      (false-if-exception (repl-socket-close! rsock))
                      (false-if-exception ((@ (guile) close-port) sock)))
                  (repl-safe-unlink-socket! path dev-ino)
                  (raise-exception ex))
                (lambda ()
                  (set! rsock (repl-wrap-socket-port sock))
                  (let ((srv (%make-repl-server img
                                                path
                                                rsock
                                                dev-ino
                                                (make-condition)
                                                (make-condition)
                                                (make-atomic-box #t)
                                                (make-atomic-box '())
                                                allow-shutdown?
                                                max-clients
                                                max-active-evals
                                                (make-atomic-box 0)
                                                max-write-queue-frames
                                                max-write-queue-bytes
                                                reg
                                                max-inflight-requests)))
                    (spawn-fiber (lambda () (repl-server-run-accept-loop! srv)))
                    srv))
                #:unwind? #t)))
          bound-res))))))

(define (stop-repl-server! srv)
  (unless (repl-server? srv)
    (raise-assertion-error 'stop-repl-server!
                           (format #f "expected repl-server, got ~s" srv)))
  (signal-condition! (repl-server-stop-cond srv))
  (ok #t))

(define* (call-with-repl-server proc #:key
                                (image #f)
                                (socket-path #f)
                                (allow-shutdown? #t)
                                (max-clients %repl-default-max-clients)
                                (max-active-evals %repl-default-max-active-evals)
                                (max-write-queue-frames %repl-default-max-write-queue-frames)
                                (max-write-queue-bytes %repl-default-max-write-queue-bytes)
                                (registry #f)
                                (max-inflight-requests %repl-default-max-inflight-requests))
  (unless (procedure? proc)
    (raise-assertion-error 'call-with-repl-server
                           (format #f "expected procedure, got ~s" proc)))
  (call-with-managed-resource
   (lambda ()
     (start-repl-server #:image image
                        #:socket-path socket-path
                        #:allow-shutdown? allow-shutdown?
                        #:max-clients max-clients
                        #:max-active-evals max-active-evals
                        #:max-write-queue-frames max-write-queue-frames
                        #:max-write-queue-bytes max-write-queue-bytes
                        #:registry registry
                        #:max-inflight-requests max-inflight-requests))
   (lambda (srv)
     (stop-repl-server! srv)
     (perform-operation (repl-server-stopped-operation srv)))
   proc))
