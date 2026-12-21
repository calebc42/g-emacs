;;; guixmacs --- 100,000+ turn concurrent Fibers stress test (#:hz 100)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Mixes channels, eventfd + CML choice, timerfd, epoll, pty, pthread pool,
;;; signalfd (SIGUSR1), and GC/guardian hygiene simultaneously under
;;; multi-threaded preemptive Fibers scheduling. Fails hard on any
;;; continuation-barrier error, unexpected exception, or FD leak.

(use-modules (srfi srfi-1)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 exceptions)
             (ice-9 ftw)
             (ice-9 threads)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs env)
             (guixmacs kernel reactor)
             (guixmacs kernel pty)
             (guixmacs kernel pool)
             (fibers)
             (fibers channels)
             (fibers operations)
             (fibers timers))

;;; --- Lock-free atomic telemetry ---

(define (atomic-add! box delta)
  (let loop ()
    (let* ((old (atomic-box-ref box))
           (new (+ old delta)))
      (if (eqv? (atomic-box-compare-and-swap! box old new) old)
          new
          (loop)))))

(define (atomic-push-error! box entry)
  (let loop ()
    (let ((old (atomic-box-ref box)))
      (when (< (length old) 32)
        (unless (eq? (atomic-box-compare-and-swap! box old (cons entry old)) old)
          (loop))))))

(define total-turns-box (make-atomic-box 0))
(define channel-turns-box (make-atomic-box 0))
(define eventfd-turns-box (make-atomic-box 0))
(define timerfd-turns-box (make-atomic-box 0))
(define epoll-turns-box (make-atomic-box 0))
(define pty-done-box (make-atomic-box 0))
(define pool-ops-box (make-atomic-box 0))
(define signal-deliveries-box (make-atomic-box 0))
(define gc-cycles-box (make-atomic-box 0))
(define barrier-errors-box (make-atomic-box 0))
(define other-errors-box (make-atomic-box 0))
(define error-log-box (make-atomic-box '()))

(define (record-failure! name err-obj)
  (if (continuation-barrier-error? err-obj)
      (atomic-add! barrier-errors-box 1)
      (atomic-add! other-errors-box 1))
  (let ((desc (cond
               ((exception-with-message? err-obj) (exception-message err-obj))
               ((string? err-obj) err-obj)
               (else (format #f "~s" err-obj)))))
    (atomic-push-error! error-log-box (cons name desc))))

(define (check-cond! name pred detail)
  (unless pred
    (record-failure! name detail)))

(define (spawn-tracked name thunk done-ch)
  (spawn-fiber
   (lambda ()
     (with-exception-handler
       (lambda (ex)
         (record-failure! name ex))
       thunk
       #:unwind? #t)
     (put-message done-ch name))))

(define (join-n ch n)
  (let loop ((i 0))
    (when (< i n)
      (get-message ch)
      (loop (+ i 1)))))

(define (snapshot-fd-targets)
  (let ((ents (filter (lambda (x)
                        (not (or (string=? x ".") (string=? x ".."))))
                      (scandir "/proc/self/fd"))))
    (map (lambda (f)
           (cons f (false-if-exception
                    (readlink (string-append "/proc/self/fd/" f)))))
         ents)))

(define (kernel-fd-target? target tmp-prefix)
  (and (string? target)
       (or (string=? target "anon_inode:[eventfd]")
           (string=? target "anon_inode:[timerfd]")
           (string=? target "anon_inode:[eventpoll]")
           (string=? target "anon_inode:[signalfd]")
           (string=? target "anon_inode:[pidfd]")
           (string=? target "/dev/ptmx")
           (string-prefix? tmp-prefix target))))

(define (count-kernel-fds targets tmp-prefix)
  (count (lambda (pair) (kernel-fd-target? (cdr pair) tmp-prefix)) targets))

(define (non-pipe-non-kernel-count targets tmp-prefix)
  (count (lambda (pair)
           (let ((t (cdr pair)))
             (and (string? t)
                  (not (string-prefix? "pipe:[" t))
                  (not (kernel-fd-target? t tmp-prefix)))))
         targets))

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

(define (pty-stream-rest pty)
  (let ((dec (make-utf8-decoder #:mode 'lossy)))
    (let loop ((acc '()))
      (let ((r (pty-read-chunk pty #:max-bytes 256)))
        (cond
         ((err? r) r)
         ((eof-object? (ok-value r))
          (let ((fin (utf8-decoder-finish! dec)))
            (if (err? fin)
                fin
                (ok (apply string-append (reverse (cons (ok-value fin) acc)))))))
         (else
          (let ((s (utf8-decoder-feed! dec (ok-value r))))
            (if (err? s)
                s
                (loop (cons (ok-value s) acc))))))))))

;;; --- Workload 1: Channel ping-pong swarm + GC allocation churn ---
;;; 64 pairs * 800 round-trips * 2 channel handoffs = 102,400 turns

(define (run-channel-pair pair-id rounds)
  (let ((req-ch (make-channel))
        (rep-ch (make-channel))
        (sub-done (make-channel)))
    (spawn-tracked
     (format #f "chan-pong-~a" pair-id)
     (lambda ()
       (let loop ((i 0))
         (when (< i rounds)
           (let ((v (get-message req-ch)))
             (atomic-add! channel-turns-box 1)
             (atomic-add! total-turns-box 1)
             (put-message rep-ch (+ v 1)))
           (loop (+ i 1)))))
     sub-done)
    (let loop ((i 0))
      (when (< i rounds)
        (when (= (modulo i 16) 0)
          ;; Short-lived allocations to provoke BDW-GC / Whippet moving-GC mid-suspension
          (let ((bv (make-bytevector 128 (modulo (+ pair-id i) 251))))
            (string-append "churn-" (number->string (bytevector-u8-ref bv 0)))))
        (put-message req-ch i)
        (let ((reply (get-message rep-ch)))
          (check-cond! 'channel-pair (= reply (+ i 1))
                       (format #f "expected ~a, got ~a" (+ i 1) reply))
          (atomic-add! channel-turns-box 1)
          (atomic-add! total-turns-box 1))
        (loop (+ i 1))))
    (get-message sub-done)))

;;; --- Workload 2: eventfd ping-pong + CML choice-operation contention ---
;;; 4 groups * 250 rounds * 2 turns = 2,000 turns (+ 200 live INV-F4 choice races)

(define (run-eventfd-group gid rounds)
  (call-with-event-signal
   (lambda (ev-a)
     (call-with-event-signal
      (lambda (ev-b)
        (call-with-event-signal
         (lambda (ev-aux)
           (let ((sub-done (make-channel))
                 (op-a (wrap-operation (event-signal-operation ev-a)
                                       (lambda (r) (cons 'a r))))
                 (op-aux (wrap-operation (event-signal-operation ev-aux)
                                         (lambda (r) (cons 'aux r)))))
             (spawn-tracked
              (format #f "eventfd-consumer-~a" gid)
              (lambda ()
                (let ((choice-op (choice-operation op-a op-aux)))
                  (let loop ((i 0))
                    (when (< i rounds)
                      (let ((picked (perform-operation choice-op)))
                        (check-cond! 'eventfd-choice (ok? (cdr picked))
                                     (format #f "choice error: ~s" picked))
                        (when (= (modulo i 5) 0)
                          ;; Both ev-a and ev-aux were signaled; unselected branch must retain 1 (INV-F4)
                          (let* ((other (if (eq? (car picked) 'a) ev-aux ev-a))
                                 (rem (event-signal-drain! other)))
                            (check-cond! 'eventfd-nonloss
                                         (and (ok? rem) (= (ok-value rem) 1))
                                         (format #f "unselected eventfd lost event: ~s" rem))))
                        (atomic-add! eventfd-turns-box 1)
                        (atomic-add! total-turns-box 1)
                        (check-cond! 'eventfd-sig-b (ok? (event-signal! ev-b 1))
                                     "event-signal! ev-b failed"))
                      (loop (+ i 1))))))
              sub-done)
             (let loop ((i 0))
               (when (< i rounds)
                 (when (= (modulo i 5) 0)
                   (check-cond! 'eventfd-sig-aux (ok? (event-signal! ev-aux 1))
                                "event-signal! ev-aux failed"))
                 (check-cond! 'eventfd-sig-a (ok? (event-signal! ev-a 1))
                              "event-signal! ev-a failed")
                 (let ((w (await-event-signal ev-b)))
                   (check-cond! 'eventfd-wait-b (and (ok? w) (>= (ok-value w) 1))
                                (format #f "await ev-b failed: ~s" w))
                   (atomic-add! eventfd-turns-box 1)
                   (atomic-add! total-turns-box 1))
                 (loop (+ i 1))))
             (get-message sub-done)))))))))

;;; --- Workload 3: timerfd periodic expirations ---
;;; 8 timers * 25 ticks = 200 turns

(define (run-timer-worker tid ticks)
  (call-with-monotonic-timer
   (lambda (tm)
     (check-cond! 'timer-arm (ok? (timer-arm-ms! tm 1 1))
                  (format #f "timer ~a arm failed" tid))
     (let loop ((i 0))
       (when (< i ticks)
         (let ((r (await-timer tm)))
           (check-cond! 'timer-await (and (ok? r) (>= (ok-value r) 1))
                        (format #f "timer ~a await failed: ~s" tid r))
           (atomic-add! timerfd-turns-box 1)
           (atomic-add! total-turns-box 1))
         (loop (+ i 1))))
     (check-cond! 'timer-disarm (ok? (timer-disarm! tm))
                  (format #f "timer ~a disarm failed" tid)))))

;;; --- Workload 4: epoll (<fd-multiplexer>) multi-FD batch wakeups ---
;;; 4 multiplexers * 4 eventfds * 100 rounds = 1,600 epoll turns

(define (run-epoll-group gid n-fds rounds-per-fd)
  (call-with-fd-multiplexer
   (lambda (mux)
     (let ((entries '()))
       (define (cleanup-evs!)
         (for-each (lambda (e) (false-if-exception (close-event-signal! (cadr e))))
                   entries))
       (with-exception-handler
         (lambda (ex)
           (cleanup-evs!)
           (raise-exception ex))
         (lambda ()
           (let ((sub-done (make-channel)))
             (let init ((k 0))
               (when (< k n-fds)
                 (let* ((ev (ok-value (make-event-signal)))
                        (fd (event-signal-fd ev))
                        (ack-ch (make-channel)))
                   (set! entries (cons (list fd ev ack-ch) entries))
                   (check-cond! 'epoll-add (ok? (mux-add! mux fd GM_EPOLLIN))
                                (format #f "mux-add! failed for fd ~a" fd)))
                 (init (+ k 1))))
             (for-each
              (lambda (entry)
                (let ((ev (cadr entry))
                      (ack-ch (caddr entry)))
                  (spawn-tracked
                   (format #f "epoll-prod-~a-~a" gid (car entry))
                   (lambda ()
                     (let loop ((i 0))
                       (when (< i rounds-per-fd)
                         (check-cond! 'epoll-ev-sig (ok? (event-signal! ev 1))
                                      "epoll producer event-signal! failed")
                         (get-message ack-ch)
                         (loop (+ i 1)))))
                   sub-done)))
              entries)
             (let ((target (* n-fds rounds-per-fd)))
               (let loop ((handled 0))
                 (when (< handled target)
                   (let ((r (await-mux-ready mux)))
                     (check-cond! 'epoll-await (and (ok? r) (>= (ok-value r) 1))
                                  (format #f "await-mux-ready failed: ~s" r))
                     (let ((n (if (ok? r) (ok-value r) 0)))
                       (let drain ((idx 0) (acc handled))
                         (if (< idx n)
                             (let* ((rfd (mux-ready-fd mux idx))
                                    (entry (assv rfd entries)))
                               (if entry
                                   (let ((dr (event-signal-drain! (cadr entry))))
                                     (check-cond! 'epoll-drain (and (ok? dr) (>= (ok-value dr) 1))
                                                  (format #f "epoll drain failed: ~s" dr))
                                     (atomic-add! epoll-turns-box 1)
                                     (atomic-add! total-turns-box 1)
                                     (put-message (caddr entry) 'ok)
                                     (drain (+ idx 1) (+ acc 1)))
                                   (begin
                                     (record-failure! 'epoll-lookup (format #f "unknown fd ~a" rfd))
                                     (drain (+ idx 1) acc))))
                             (loop acc))))))))
             (join-n sub-done n-fds)
             (cleanup-evs!)))
         #:unwind? #t)))))

;;; --- Workload 5: PTY streaming UTF-8 + live resize ---
;;; 2 waves * 4 concurrent PTYs = 8 PTY jobs

(define (run-pty-job id)
  (call-with-pty
   '("sh" "-c" "stty -echo; stty size; read _l; stty size; IFS= read -r msg; printf 'OK:%s\\n' \"$msg\"")
   (lambda (p)
     (call-with-values (lambda () (pty-read-first-line p))
       (lambda (line1 leftover)
         (check-cond! 'pty-init-size (equal? line1 "24 80")
                      (format #f "pty ~a expected initial '24 80', got ~s" id line1))
         (let ((new-r (+ 25 id))
               (new-c (+ 81 id)))
           (check-cond! 'pty-resize
                        (ok? (pty-resize! p new-r new-c
                                          #:xpixels (* new-c 8)
                                          #:ypixels (* new-r 16)))
                        (format #f "pty ~a resize failed" id))
           (check-cond! 'pty-write
                        (ok? (pty-write-all p (format #f "go\nstress-λ-~a\n" id)))
                        (format #f "pty ~a write failed" id))
           (let* ((rest-r (pty-stream-rest p))
                  (text (and (ok? rest-r) (string-append leftover (ok-value rest-r))))
                  (st (pty-wait p))
                  (exp-size (format #f "~a ~a" new-r new-c))
                  (exp-msg (format #f "OK:stress-λ-~a" id)))
             (check-cond! 'pty-output
                          (and (string? text)
                               (string-contains text exp-size)
                               (string-contains text exp-msg))
                          (format #f "pty ~a output mismatch: got ~s" id text))
             (check-cond! 'pty-exit
                          (and (ok? st)
                               (eq? (pty-status-state (ok-value st)) 'exited)
                               (= (pty-status-code (ok-value st)) 0))
                          (format #f "pty ~a exit status: ~s" id st))
             (atomic-add! pty-done-box 1)
             (atomic-add! total-turns-box 4))))))
   #:rows 24 #:cols 80))

(define (run-pty-waves)
  (let wave ((w 0))
    (when (< w 2)
      (let ((sub-done (make-channel)))
        (let spawn-wave ((k 0))
          (when (< k 4)
            (let ((id (+ (* w 4) k)))
              (spawn-tracked (format #f "pty-~a" id)
                             (lambda () (run-pty-job id))
                             sub-done))
            (spawn-wave (+ k 1))))
        (join-n sub-done 4))
      (wave (+ w 1)))))

;;; --- Workload 6: <io-pool> off-thread async I/O ---
;;; 16 concurrent workers * 20 iterations * 4 ops = 1,280 async pool ops

(define (run-pool-workers tmp-dir)
  (with-io-pool
   (lambda (pool)
     (let ((sub-done (make-channel)))
       (let spawn-w ((w 0))
         (when (< w 16)
           (let ((wid w)
                 (fpath (format #f "~a/pool-~a.dat" tmp-dir w)))
             (spawn-tracked
              (format #f "pool-worker-~a" wid)
              (lambda ()
                (let loop ((it 0))
                  (when (< it 20)
                    (let* ((payload-str (format #f "w=~a:it=~a:λ" wid it))
                           (payload-bv (string->utf8 payload-str))
                           (wr (io-write-file pool fpath payload-bv #:atomic? #t))
                           (rd (io-read-file pool fpath))
                           (st (io-stat pool fpath))
                           (extra
                            (case (modulo it 4)
                              ((0) (io-fsync pool fpath))
                              ((1) (io-readdir pool tmp-dir))
                              ((2) (io-getaddrinfo pool "127.0.0.1" #:service "80"))
                              (else (io-sleep-us pool 200)))))
                      (check-cond! 'pool-write (ok? wr) (format #f "write err: ~s" wr))
                      (check-cond! 'pool-read
                                   (and (ok? rd) (equal? (ok-value rd) payload-bv))
                                   (format #f "read mismatch: ~s" rd))
                      (check-cond! 'pool-stat
                                   (and (ok? st)
                                        (= (io-stat-size (ok-value st))
                                           (bytevector-length payload-bv)))
                                   (format #f "stat mismatch: ~s" st))
                      (case (modulo it 4)
                        ((0) (check-cond! 'pool-fsync (ok? extra) (format #f "fsync err: ~s" extra)))
                        ((1) (check-cond! 'pool-readdir
                                          (and (ok? extra) (every os-path? (ok-value extra)))
                                          (format #f "readdir err: ~s" extra)))
                        ((2) (check-cond! 'pool-getaddrinfo
                                          (and (ok? extra)
                                               (member "127.0.0.1" (ok-value extra))
                                               #t)
                                          (format #f "getaddrinfo err: ~s" extra)))
                        (else (check-cond! 'pool-sleep (ok? extra) (format #f "sleep err: ~s" extra))))
                      (atomic-add! pool-ops-box 4)
                      (atomic-add! total-turns-box 4))
                    (loop (+ it 1)))))
              sub-done))
           (spawn-w (+ w 1))))
       ;; Join all 16 workers BEFORE with-io-pool stops the pool
       (join-n sub-done 16)))
   #:threads 4))

;;; --- Workload 7: signalfd (GM_SIGUSR1) under full churn (INV-F5) ---

(define (run-signalfd-stress count)
  (call-with-signal-watcher
   (list GM_SIGUSR1)
   (lambda (w)
     (let ((ack-ch (make-channel))
           (sub-done (make-channel)))
       (spawn-tracked
        "signalfd-sender"
        (lambda ()
          (let loop ((i 0))
            (when (< i count)
              (kill (getpid) SIGUSR1)
              (get-message ack-ch)
              (loop (+ i 1)))))
        sub-done)
       (let loop ((i 0))
         (when (< i count)
           (let ((r (await-signal w)))
             (check-cond! 'signalfd-await
                          (and (ok? r)
                               (signal-info? (ok-value r))
                               (= (signal-info-signo (ok-value r)) GM_SIGUSR1))
                          (format #f "signalfd await failed: ~s" r))
             (atomic-add! signal-deliveries-box 1)
             (atomic-add! total-turns-box 1)
             (put-message ack-ch 'ack))
           (loop (+ i 1))))
       (get-message sub-done)))))

;;; --- Workload 8: GC & managed-fd guardian pump hygiene (INV-F2, INV-F3) ---

(define (run-gc-hygiene rounds)
  (let loop ((i 0))
    (when (< i rounds)
      (let ((e1 (ok-value (make-event-signal)))
            (e2 (ok-value (make-event-signal))))
        (close-event-signal! e1)
        (close-event-signal! e2))
      ;; Intentionally drop one unclosed <event-signal> for after-GC guardian reaping
      (let ((_ephemeral (ok-value (make-event-signal))))
        #f)
      (gc)
      (perform-operation (sleep-operation 0.005))
      (atomic-add! gc-cycles-box 1)
      (atomic-add! total-turns-box 1)
      (loop (+ i 1)))))

;;; --- Main driver ---

(define tmp-dir
  (string-append (or (getenv "TMPDIR") "/tmp")
                 "/guixmacs-stress-"
                 (number->string (getpid))))

(system* "rm" "-rf" tmp-dir)
(mkdir tmp-dir)

(define parallelism (min 4 (max 2 (current-processor-count))))
;; Initialize Guile's lazy internal finalizer/signal pipes before taking FD baseline
(gc)
(gc)
(usleep 10000)
(define before-targets (snapshot-fd-targets))
(define before-fds (length before-targets))
(define before-kernel-fds (count-kernel-fds before-targets tmp-dir))
(define before-other-fds (non-pipe-non-kernel-count before-targets tmp-dir))
(define max-total-fd-delta (if (whippet?) (* parallelism 2) 0))
(define t0-ns (monotonic-ns))

(with-exception-handler
  (lambda (ex)
    (system* "rm" "-rf" tmp-dir)
    (raise-exception ex))
  (lambda ()
    (run-fibers
     (lambda ()
       (let ((done-ch (make-channel))
             (expected-workers 0))
         ;; 1. 64 channel pairs (102,400 turns)
         (let loop ((p 0))
           (when (< p 64)
             (let ((pid p))
               (spawn-tracked (format #f "chan-pair-~a" pid)
                              (lambda () (run-channel-pair pid 800))
                              done-ch)
               (set! expected-workers (+ expected-workers 1)))
             (loop (+ p 1))))

         ;; 2. 4 eventfd groups (2,000 turns + 200 choice races)
         (let loop ((g 0))
           (when (< g 4)
             (let ((gid g))
               (spawn-tracked (format #f "eventfd-group-~a" gid)
                              (lambda () (run-eventfd-group gid 250))
                              done-ch)
               (set! expected-workers (+ expected-workers 1)))
             (loop (+ g 1))))

         ;; 3. 8 timerfd workers (200 ticks)
         (let loop ((t 0))
           (when (< t 8)
             (let ((tid t))
               (spawn-tracked (format #f "timer-~a" tid)
                              (lambda () (run-timer-worker tid 25))
                              done-ch)
               (set! expected-workers (+ expected-workers 1)))
             (loop (+ t 1))))

         ;; 4. 4 epoll multiplexers (1,600 turns)
         (let loop ((e 0))
           (when (< e 4)
             (let ((eid e))
               (spawn-tracked (format #f "epoll-group-~a" eid)
                              (lambda () (run-epoll-group eid 4 100))
                              done-ch)
               (set! expected-workers (+ expected-workers 1)))
             (loop (+ e 1))))

         ;; 5. PTY waves (8 PTYs)
         (spawn-tracked "pty-waves" run-pty-waves done-ch)
         (set! expected-workers (+ expected-workers 1))

         ;; 6. <io-pool> workers (1,280 ops)
         (spawn-tracked "pool-workers" (lambda () (run-pool-workers tmp-dir)) done-ch)
         (set! expected-workers (+ expected-workers 1))

         ;; 7. signalfd SIGUSR1 (25 deliveries)
         (spawn-tracked "signalfd-stress" (lambda () (run-signalfd-stress 25)) done-ch)
         (set! expected-workers (+ expected-workers 1))

         ;; 8. GC & guardian hygiene (15 cycles)
         (spawn-tracked "gc-hygiene" (lambda () (run-gc-hygiene 15)) done-ch)
         (set! expected-workers (+ expected-workers 1))

         (join-n done-ch expected-workers)))
     #:hz 100 #:parallelism parallelism #:drain? #t)
    (system* "rm" "-rf" tmp-dir))
  #:unwind? #t)

(define elapsed-ms (/ (- (monotonic-ns) t0-ns) 1000000.0))

;; Sweep any remaining unclosed ephemeral <managed-fd>s via after-GC guardian
;; and allow Guile 4.0's asynchronous finalizer thread to close exited worker sleep_pipes.
(define after-targets
  (let loop ((attempt 0))
    (gc)
    (usleep 10000)
    (let* ((snap (snapshot-fd-targets))
           (af (length snap))
           (akf (count-kernel-fds snap tmp-dir))
           (aof (non-pipe-non-kernel-count snap tmp-dir)))
      (if (or (and (<= af before-fds)
                   (<= akf before-kernel-fds)
                   (<= aof before-other-fds))
              (and (>= attempt 4)
                   (<= akf before-kernel-fds)
                   (<= aof before-other-fds)
                   (<= (- af before-fds) max-total-fd-delta))
              (>= attempt 9))
          snap
          (loop (+ attempt 1))))))

(define after-fds (length after-targets))
(define after-kernel-fds (count-kernel-fds after-targets tmp-dir))
(define after-other-fds (non-pipe-non-kernel-count after-targets tmp-dir))
(define total-turns (atomic-box-ref total-turns-box))
(define chan-turns (atomic-box-ref channel-turns-box))
(define ev-turns (atomic-box-ref eventfd-turns-box))
(define tmr-turns (atomic-box-ref timerfd-turns-box))
(define ep-turns (atomic-box-ref epoll-turns-box))
(define pty-done (atomic-box-ref pty-done-box))
(define pool-ops (atomic-box-ref pool-ops-box))
(define sig-done (atomic-box-ref signal-deliveries-box))
(define gc-done (atomic-box-ref gc-cycles-box))
(define barrier-errs (atomic-box-ref barrier-errors-box))
(define other-errs (atomic-box-ref other-errors-box))
(define err-log (reverse (atomic-box-ref error-log-box)))

(for-each
 (lambda (entry)
   (format (current-error-port) "[STRESS-ERR] ~a: ~a~%" (car entry) (cdr entry)))
 err-log)

(format #t "Fibers stress summary: turns=~a elapsed=~,1fms (~a turns/s) parallelism=~a~%"
        total-turns elapsed-ms
        (if (> elapsed-ms 0.0)
            (inexact->exact (round (* (/ total-turns elapsed-ms) 1000.0)))
            0)
        parallelism)
(format #t "  breakdown: channels=~a eventfd=~a timerfd=~a epoll=~a pty=~a/8 pool=~a signals=~a/25 gc=~a/15~%"
        chan-turns ev-turns tmr-turns ep-turns pty-done pool-ops sig-done gc-done)
(format #t "  errors: continuation-barrier=~a other=~a | fds: total=~a->~a (delta=~a), kernel=~a->~a (delta=~a)~%"
        barrier-errs other-errs
        before-fds after-fds (- after-fds before-fds)
        before-kernel-fds after-kernel-fds (- after-kernel-fds before-kernel-fds))

(when (or (> (- after-fds before-fds) max-total-fd-delta)
          (> after-kernel-fds before-kernel-fds)
          (> after-other-fds before-other-fds))
  (format (current-error-port) "[STRESS-FD] after-targets: ~s~%" after-targets))

(define passed?
  (and (= barrier-errs 0)
       (= other-errs 0)
       (>= total-turns 100000)
       (>= chan-turns 102400)
       (>= ev-turns 2000)
       (>= tmr-turns 200)
       (>= ep-turns 1600)
       (= pty-done 8)
       (>= pool-ops 320)
       (= sig-done 25)
       (= gc-done 15)
       (<= after-kernel-fds before-kernel-fds)
       (<= after-other-fds before-other-fds)
       (<= (- after-fds before-fds) max-total-fd-delta)))

(unless passed?
  (format (current-error-port) "FAIL: Fibers stress exit gates not satisfied~%"))

(exit (if passed? 0 1))
