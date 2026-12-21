;;; guixmacs --- Cold-boot --boot-probe latency benchmark
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Invoked via:
;;;   guile --no-auto-compile tests/bench-boot.scm <launcher-bin> [runs]
;;;
;;; Optional environment variables:
;;;   BENCH_WARMUP              Warmup iterations (default: 3)
;;;   BENCH_RUNS                Measured iterations (default: 20; overridden by argv[2])
;;;   GUIXMACS_BOOT_BUDGET_MS   Max allowed median ms (default: 150.0)
;;;   BENCH_CLEAN_ENV=1         Strip GUILE_*/LD_LIBRARY_PATH/GUIXMACS_* before exec

(use-modules (ice-9 format)
             (srfi srfi-1))

(define (env-int name default)
  (let ((s (getenv name)))
    (if (and s (> (string-length s) 0))
        (let ((v (string->number s)))
          (if (and v (integer? v) (exact? v)) v default))
        default)))

(define (env-real name default)
  (let ((s (getenv name)))
    (if (and s (> (string-length s) 0))
        (let ((v (string->number s)))
          (if (and v (real? v)) (exact->inexact v) default))
        default)))

(define (env-truthy? name)
  (let ((s (getenv name)))
    (and s (> (string-length s) 0) (not (string=? s "0")))))

(let ((args (command-line)))
  (when (< (length args) 2)
    (format (current-error-port)
            "Usage: guile --no-auto-compile tests/bench-boot.scm <launcher-bin> [runs]~%")
    (exit 2))

  (let* ((launcher (cadr args))
         (warmup (max 0 (env-int "BENCH_WARMUP" 3)))
         (runs (if (>= (length args) 3)
                   (let ((n (string->number (caddr args))))
                     (if (and n (integer? n) (exact? n) (> n 0))
                         n
                         (begin
                           (format (current-error-port)
                                   "bench-boot: invalid runs argument: ~a~%" (caddr args))
                           (exit 2))))
                   (max 1 (env-int "BENCH_RUNS" 20))))
         (budget-ms (env-real "GUIXMACS_BOOT_BUDGET_MS" 150.0))
         (ticks-per-sec (exact->inexact internal-time-units-per-second)))

    (unless (file-exists? launcher)
      (format (current-error-port) "bench-boot: launcher not found: ~a~%" launcher)
      (exit 2))

    (when (env-truthy? "BENCH_CLEAN_ENV")
      (for-each (lambda (var) (setenv var #f))
                '("GUILE_LOAD_PATH"
                  "GUILE_LOAD_COMPILED_PATH"
                  "GUILE_EXTENSIONS_PATH"
                  "GUILE_AUTO_COMPILE"
                  "GUILE_GC_OPTIONS"
                  "LD_LIBRARY_PATH"
                  "GUIXMACS_CORE_GO"
                  "GUIXMACS_DEV")))

    (force-output (current-output-port))
    (force-output (current-error-port))

    (let ((failed-rc #f)
          (times '())
          (saved-out (dup 1))
          (saved-err (dup 2))
          (devnull (open-fdes "/dev/null" O_WRONLY)))
      (dynamic-wind
        (lambda ()
          (dup2 devnull 1)
          (dup2 devnull 2))
        (lambda ()
          ;; Warmup runs
          (let wloop ((i 0))
            (when (and (< i warmup) (not failed-rc))
              (let* ((st (system* launcher "--boot-probe"))
                     (code (status:exit-val st)))
                (unless (equal? code 0)
                  (set! failed-rc st)))
              (wloop (+ i 1))))
          ;; Measured runs
          (let mloop ((i 0) (acc '()))
            (cond
             (failed-rc #f)
             ((>= i runs)
              (set! times (reverse acc)))
             (else
              (let* ((t0 (get-internal-real-time))
                     (st (system* launcher "--boot-probe"))
                     (t1 (get-internal-real-time))
                     (code (status:exit-val st)))
                (if (not (equal? code 0))
                    (set! failed-rc st)
                    (let ((ms (* (/ (- t1 t0) ticks-per-sec) 1000.0)))
                      (mloop (+ i 1) (cons ms acc)))))))))
        (lambda ()
          (dup2 saved-out 1)
          (dup2 saved-err 2)
          (close-fdes saved-out)
          (close-fdes saved-err)
          (close-fdes devnull)))

      (when failed-rc
        (format (current-error-port)
                "bench-boot: ~a --boot-probe failed (status=~s)~%"
                launcher failed-rc)
        (exit 1))

      (let* ((sorted (sort times <))
             (n (length sorted))
             (min-ms (car sorted))
             (median-ms (list-ref sorted (quotient n 2)))
             (p95-idx (min (- n 1) (inexact->exact (floor (* 0.95 (- n 1))))))
             (p95-ms (list-ref sorted p95-idx))
             (max-ms (last sorted)))
        (format #t "boot-bench (~a, runs=~a): min=~,2fms median=~,2fms p95=~,2fms max=~,2fms (budget<=~,1fms)~%"
                launcher n min-ms median-ms p95-ms max-ms budget-ms)
        (when (> median-ms budget-ms)
          (format (current-error-port)
                  "FAIL: cold-boot median ~,2fms exceeded budget ~,1fms~%"
                  median-ms budget-ms)
          (exit 1))
        (exit 0)))))
