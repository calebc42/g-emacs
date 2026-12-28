;;; guixmacs --- Shared SRFI-64 test runner, seeding, shrinking & deterministic Fibers (T2/G8/G9)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (ice-9 atomic)
             (ice-9 exceptions)
             (ice-9 format)
             ((guixmacs env) #:select (monotonic-ns))
             ((guixmacs util) #:select (%test-yield-hook maybe-test-yield!)))

;;; --- Canonical SplitMix64 PRNG & Environment-Driven Seeding (T2, G9) ---

(define %u64-mask (- (ash 1 64) 1))
(define %default-test-seed #x123456789ABCDEF)

(define (splitmix64 x)
  (let* ((z (logand (+ x #x9e3779b97f4a7c15) %u64-mask))
         (z (logand (* (logxor z (ash z -30)) #xbf58476d1ce4e5b9) %u64-mask))
         (z (logand (* (logxor z (ash z -27)) #x94d049bb133111eb) %u64-mask)))
    (logxor z (ash z -31))))

(define (make-prng seed)
  (let ((state (logand seed %u64-mask)))
    (lambda (bound)
      (set! state (logand (+ state #x9e3779b97f4a7c15) %u64-mask))
      (let* ((z state)
             (z (logand (* (logxor z (ash z -30)) #xbf58476d1ce4e5b9) %u64-mask))
             (z (logand (* (logxor z (ash z -27)) #x94d049bb133111eb) %u64-mask))
             (z (logxor z (ash z -31))))
        (if (<= bound 0) z (modulo z bound))))))

(define (derive-seed base-seed salt)
  (let ((s (cond
            ((and (integer? salt) (exact? salt)) salt)
            ((symbol? salt) (symbol-hash salt))
            ((string? salt) (string-hash salt))
            (else (equal-hash salt)))))
    (splitmix64 (logxor (logand base-seed %u64-mask)
                        (splitmix64 (logand s %u64-mask))))))

(define (format-seed seed)
  (format #f "0x~16,'0x" (logand seed %u64-mask)))

(define (parse-test-seed raw)
  (cond
   ((or (not raw) (string=? raw ""))
    %default-test-seed)
   ((string-ci=? raw "random")
    (splitmix64 (logxor (monotonic-ns) (ash (getpid) 16))))
   ((or (string-prefix? "0x" raw) (string-prefix? "0X" raw)
        (string-prefix? "#x" raw) (string-prefix? "#X" raw))
    (let ((n (string->number (substring raw 2) 16)))
      (unless (and n (integer? n) (exact? n) (>= n 0))
        (error "invalid hex GUIXMACS_SEED" raw))
      (logand n %u64-mask)))
   (else
    (let ((n (string->number raw 10)))
      (unless (and n (integer? n) (exact? n) (>= n 0))
        (error "invalid GUIXMACS_SEED (expected decimal, 0xHEX, #xHEX, or random)" raw))
      (logand n %u64-mask)))))

(define (parse-pos-env var-name default-val)
  (let ((raw (getenv var-name)))
    (if (or (not raw) (string=? raw ""))
        default-val
        (let ((n (string->number raw 10)))
          (unless (and n (integer? n) (exact? n) (> n 0))
            (error (format #f "invalid ~a (expected positive exact integer)" var-name) raw))
          n))))

(define-once %initial-test-seed
  (let* ((raw (getenv "GUIXMACS_SEED"))
         (s (parse-test-seed raw)))
    (when (and raw (not (string=? raw "")))
      (format #t "[seed] GUIXMACS_SEED=~a (reproduce with: GUIXMACS_SEED=~a)~%"
              (format-seed s) (format-seed s)))
    s))

(define-once %current-test-seed (make-parameter %initial-test-seed))

(define (test-seed)
  (%current-test-seed))

(define (test-iterations)
  (parse-pos-env "GUIXMACS_ITERATIONS" 1))

(define (test-operations default-ops)
  (parse-pos-env "GUIXMACS_OPERATIONS" default-ops))

(define* (call-with-seed-iterations label proc #:key (min-iterations 1))
  (let ((count (max min-iterations (test-iterations)))
        (base (test-seed)))
    (let loop ((i 0) (last-val #f))
      (if (>= i count)
          last-val
          (let ((iter-seed (if (= i 0) base (derive-seed base i))))
            (let ((val (parameterize ((%current-test-seed iter-seed))
                         (with-exception-handler
                           (lambda (ex)
                             (format (current-error-port)
                                     "Failing Seed: ~a (in ~a, iter ~a/~a — reproduce with: GUIXMACS_SEED=~a)~%"
                                     (format-seed iter-seed) label (+ i 1) count
                                     (format-seed iter-seed))
                             (raise-exception ex))
                           (lambda () (proc iter-seed i))
                           #:unwind? #t))))
              (loop (+ i 1) val)))))))

;;; --- Delta-Debugging Op-Sequence Shrinker (G9, Zeller's ddmin) ---

(define (list-range lst start end)
  (let loop ((xs (drop lst start)) (rem (- end start)) (acc '()))
    (if (or (<= rem 0) (null? xs))
        (reverse acc)
        (loop (cdr xs) (- rem 1) (cons (car xs) acc)))))

(define (list-drop-range lst start end)
  (let ((prefix (list-range lst 0 start))
        (suffix (drop lst end)))
    (append prefix suffix)))

(define* (shrink-failing-ops ops fails? #:key (max-probes 500))
  "Minimize list OPS via Zeller's ddmin algorithm while `(fails? candidate)` holds.
Stops when 1-minimal or after MAX-PROBES candidate evaluations."
  (cond
   ((or (null? ops) (null? (cdr ops))) ops)
   ((fails? '()) '())
   (else
    (let ((probes 0))
      (define (probe? cand)
        (set! probes (+ probes 1))
        (fails? cand))
      (let loop ((cur ops) (n 2))
        (let ((len (length cur)))
          (cond
           ((<= len 1) cur)
           ((>= probes max-probes) cur)
           (else
            (let* ((eff-n (min len (max 2 n)))
                   (chunk-bounds
                    (let bloop ((i 0) (acc '()))
                      (if (>= i eff-n)
                          (reverse acc)
                          (let ((s (quotient (* i len) eff-n))
                                (e (quotient (* (+ i 1) len) eff-n)))
                            (bloop (+ i 1) (cons (cons s e) acc)))))))
              ;; When n == 2, try each half directly first for fast logarithmic collapse.
              (let ((half-hit
                     (and (= eff-n 2)
                          (let try-h ((bs chunk-bounds))
                            (if (or (null? bs) (>= probes max-probes))
                                #f
                                (let* ((b (car bs))
                                       (cand (list-range cur (car b) (cdr b))))
                                  (if (and (pair? cand) (< (length cand) len) (probe? cand))
                                      cand
                                      (try-h (cdr bs)))))))))
                (if half-hit
                    (loop half-hit 2)
                    ;; Try complements (cur minus one chunk)
                    (let ((comp-hit
                           (let try-c ((bs chunk-bounds))
                             (if (or (null? bs) (>= probes max-probes))
                                 #f
                                 (let* ((b (car bs))
                                        (cand (list-drop-range cur (car b) (cdr b))))
                                   (if (and (pair? cand) (< (length cand) len) (probe? cand))
                                       cand
                                       (try-c (cdr bs))))))))
                      (cond
                       (comp-hit (loop comp-hit (max 2 (- eff-n 1))))
                       ((>= eff-n len) cur)
                       (else (loop cur (min len (* eff-n 2)))))))))))))))))

(define (report-shrunk-ops! label seed orig-count shrunk-ops)
  (let ((sstr (format-seed seed)))
    (format (current-error-port)
            "[G9 shrink] ~a Failing Seed: ~a (reproduce with: GUIXMACS_SEED=~a) — shrunk ~a -> ~a ops:~%"
            label sstr sstr orig-count (length shrunk-ops))
    (let loop ((xs shrunk-ops) (i 0))
      (unless (null? xs)
        (format (current-error-port) "  [~a] ~s~%" i (car xs))
        (loop (cdr xs) (+ i 1))))))

;;; --- Deterministic Seeded Fibers Runner & Deadlock Watchdog (G8) ---

(define* (run-deterministic-fibers seed body
                                   #:key
                                   (max-extra-yields 20)
                                   (watchdog-ms 5000)
                                   (max-idle-yields 200000))
  "Execute `(body progress!)` inside single-threaded non-preemptive Fibers
(`#:parallelism 1 #:hz 0 #:drain? #f`) with `%test-yield-hook` injecting 0..MAX-EXTRA-YIELDS
deterministic yields seeded from SEED, plus an idle-yield livelock guard and a timer-based
deadlock watchdog. Lazily resolves `(fibers ...)` so non-Fibers suites stay INV-B5 clean."
  (let* ((fibers-mod (resolve-interface '(fibers)))
         (sched-mod (resolve-interface '(fibers scheduler)))
         (ch-mod (resolve-interface '(fibers channels)))
         (ops-mod (resolve-interface '(fibers operations)))
         (timers-mod (resolve-interface '(fibers timers)))
         (run-fibers (module-ref fibers-mod 'run-fibers))
         (spawn-fiber (module-ref fibers-mod 'spawn-fiber))
         (current-scheduler (module-ref sched-mod 'current-scheduler))
         (yield-current-task (module-ref sched-mod 'yield-current-task))
         (make-channel (module-ref ch-mod 'make-channel))
         (put-message (module-ref ch-mod 'put-message))
         (get-operation (module-ref ch-mod 'get-operation))
         (choice-operation (module-ref ops-mod 'choice-operation))
         (perform-operation (module-ref ops-mod 'perform-operation))
         (fibers-sleep (module-ref timers-mod 'sleep))
         (yield-rng (make-prng (derive-seed seed 'g8-yield)))
         (progress-box (make-atomic-box 0))
         (last-yield-progress 0)
         (idle-yields 0)
         (done-box (make-atomic-box #f))
         (abort-reason-box (make-atomic-box #f))
         (seed-str (format-seed seed))
         (outcome #f)
         (progress! (lambda ()
                      (atomic-box-set! progress-box (+ (atomic-box-ref progress-box) 1))))
         (hook-fn (lambda ()
                    (when (and (not (atomic-box-ref done-box)) (current-scheduler))
                      (let ((cur-p (atomic-box-ref progress-box)))
                        (if (= cur-p last-yield-progress)
                            (set! idle-yields (+ idle-yields 1))
                            (begin
                              (set! last-yield-progress cur-p)
                              (set! idle-yields 0)))
                        (when (> idle-yields max-idle-yields)
                          (let ((msg (format #f
                                             "G8 livelock / no progress after ~a yields (progress=~a, Failing Seed: ~a — reproduce with: GUIXMACS_SEED=~a)"
                                             idle-yields cur-p seed-str seed-str)))
                            (atomic-box-compare-and-swap! abort-reason-box #f msg)
                            (atomic-box-set! done-box #t)
                            (raise-exception (make-exception (make-error)
                                                             (make-exception-with-message msg))))))
                      ;; INV-F1: zero dynamic-wind/parameterize wrappers across yield-current-task.
                      (let ((n (yield-rng (+ max-extra-yields 1))))
                        (do ((k 0 (+ k 1))) ((>= k n))
                          (yield-current-task)))))))
    (parameterize ((%current-test-seed seed)
                   (%test-yield-hook hook-fn))
      (run-fibers
       (lambda ()
         (let* ((res-ch (make-channel))
                (wd-ch (make-channel))
                (poll-ms (max 10 (min watchdog-ms 50)))
                (poll-sec (/ poll-ms 1000.0)))
           ;; Watchdog Fiber: never invokes maybe-test-yield! or yield-rng.
           (spawn-fiber
            (lambda ()
              (let loop ((last-p (atomic-box-ref progress-box))
                         (stall-ms 0))
                (fibers-sleep poll-sec)
                (let ((ab (atomic-box-ref abort-reason-box)))
                  (cond
                   (ab (put-message wd-ch (cons 'livelock ab)))
                   ((atomic-box-ref done-box) #t)
                   (else
                    (let ((cur-p (atomic-box-ref progress-box)))
                      (if (= cur-p last-p)
                          (let ((next-stall (+ stall-ms poll-ms)))
                            (if (>= next-stall watchdog-ms)
                                (put-message wd-ch (cons 'deadlock cur-p))
                                (loop cur-p next-stall)))
                          (loop cur-p 0)))))))))
           ;; Driver Fiber
           (spawn-fiber
            (lambda ()
              (with-exception-handler
                (lambda (ex)
                  (atomic-box-set! done-box #t)
                  (put-message res-ch (cons 'exn ex)))
                (lambda ()
                  (let ((v (body progress!)))
                    (atomic-box-set! done-box #t)
                    (put-message res-ch (cons 'ok v))))
                #:unwind? #t)))
           (set! outcome
                 (perform-operation
                  (choice-operation
                   (get-operation res-ch)
                   (get-operation wd-ch))))
           (atomic-box-set! done-box #t)))
       #:parallelism 1 #:hz 0 #:drain? #f))
    (cond
     ((not outcome)
      (raise-exception
       (make-exception (make-error)
                       (make-exception-with-message
                        (format #f "G8 deterministic Fibers exited without outcome (Failing Seed: ~a — reproduce with: GUIXMACS_SEED=~a)"
                                seed-str seed-str)))))
     ((eq? (car outcome) 'ok) (cdr outcome))
     ((eq? (car outcome) 'exn) (raise-exception (cdr outcome)))
     ((eq? (car outcome) 'livelock)
      (raise-exception (make-exception (make-error)
                                       (make-exception-with-message (cdr outcome)))))
     ((eq? (car outcome) 'deadlock)
      (raise-exception
       (make-exception (make-error)
                       (make-exception-with-message
                        (format #f "G8 watchdog: deadlock / no progress for ~a ms at progress=~a (Failing Seed: ~a — reproduce with: GUIXMACS_SEED=~a)"
                                watchdog-ms (cdr outcome) seed-str seed-str)))))
     (else (error "G8 unexpected outcome" outcome)))))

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
           (let ((sstr (format-seed (test-seed))))
             (format (current-error-port)
                     "[~a] ~a (Failing Seed: ~a — reproduce with: GUIXMACS_SEED=~a): ~s~%"
                     (string-upcase (symbol->string kind))
                     (test-runner-test-name runner)
                     sstr sstr
                     (test-result-alist runner)))))))
    (test-runner-on-final!
     r
     (lambda (runner)
       (let ((fails (+ (test-runner-fail-count runner)
                       (test-runner-xpass-count runner))))
         (format #t "SRFI-64 summary: ~a passed, ~a failed, ~a xpass, ~a skipped~%"
                 (test-runner-pass-count runner)
                 (test-runner-fail-count runner)
                 (test-runner-xpass-count runner)
                 (test-runner-skip-count runner))
         (when (> fails 0)
           (let ((sstr (format-seed (test-seed))))
             (format (current-error-port)
                     "Failing Seed: ~a (reproduce with: GUIXMACS_SEED=~a)~%"
                     sstr sstr))))))
    r))

(test-runner-factory make-clean-runner)

(define (finish-test-suite! suite-name)
  (let* ((runner (test-runner-current))
         (fails (+ (test-runner-fail-count runner)
                   (test-runner-xpass-count runner))))
    (test-end suite-name)
    (exit (if (= fails 0) 0 1))))

;;; --- Common exception, filesystem & bytevector test helpers ---

(define (raises-assertion? thunk)
  (with-exception-handler
    (lambda (ex)
      (and (error? ex)
           (assertion-failure? ex)
           (exception-with-message? ex)))
    (lambda ()
      (thunk)
      #f)
    #:unwind? #t))

(define (raises-any? thunk)
  (with-exception-handler
    (lambda (_ex) #t)
    (lambda ()
      (thunk)
      #f)
    #:unwind? #t))

(define (make-temp-dir prefix)
  (let ((dir (format #f "/tmp/~a-~a-~a" prefix (getpid) (monotonic-ns))))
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

(define (call-with-temp-dir prefix proc)
  (let ((dir (make-temp-dir prefix)))
    (let ((res (with-exception-handler
                 (lambda (ex)
                   (rm-rf-temp! dir)
                   (raise-exception ex))
                 (lambda () (proc dir))
                 #:unwind? #t)))
      (rm-rf-temp! dir)
      res)))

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
