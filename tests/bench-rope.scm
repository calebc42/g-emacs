;;; guixmacs --- Milestone 1A Rope Performance Gate Benchmark
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Verifies M1A exit gates on both Guile 3.0.11 (BDW-GC) and Guile 4.0 (Whippet):
;;;   - 100 MiB file load into Rope in < 250 ms
;;;   - Point insert/delete/replace on 100 MiB Rope in < 10 us median
;;;   - Coordinate conversions (byte <-> point/char/utf16):
;;;       * cold first-touch (lazy bitmask materialization) < 2.5 us median
;;;       * warm cached chunk bitmasks < 1.0 us median

(use-modules (rnrs bytevectors)
             (guixmacs env)
             (guixmacs sumtree)
             (guixmacs rope))

(define (median-ns samples)
  (let* ((sorted (sort samples <))
         (n (length sorted)))
    (list-ref sorted (quotient n 2))))

(define (p95-ns samples)
  (let* ((sorted (sort samples <))
         (n (length sorted)))
    (list-ref sorted (min (- n 1) (quotient (* n 95) 100)))))

(define %target-bytes (* 100 1024 1024)) ; 100 MiB

(format #t "=== guixmacs M1A Rope Benchmark (~a, Guile ~a) ===~%"
        (gc-backend) (effective-version))

;; Build a 100 MiB synthetic source buffer with realistic code lines & UTF-8
(define %line-bv
  (string->utf8 "(define (fibonacci n) ; λ compute\n  (if (< n 2) n (+ (fibonacci (- n 1)) (fibonacci (- n 2)))))\n"))

(define %big-bv
  (let* ((line-len (bytevector-length %line-bv))
         (bv (make-bytevector %target-bytes 0)))
    (let loop ((off 0))
      (when (< off %target-bytes)
        (let ((take (min line-len (- %target-bytes off))))
          (bytevector-copy! %line-bv 0 bv off take)
          (loop (+ off take)))))
    bv))

;; 1. 100 MiB load benchmark
(gc)
(define t0 (monotonic-ns))
(define big-rope (bytevector->rope %big-bv))
(define t1 (monotonic-ns))
(define load-ms (/ (- t1 t0) 1000000.0))

(format #t "100 MiB load: ~,2f ms (bytes=~a, chars=~a, lines=~a, chunks=~a, height=~a)~%"
        load-ms
        (rope-byte-length big-rope)
        (rope-char-length big-rope)
        (rope-line-count big-rope)
        (sumtree-item-count (rope-sumtree big-rope))
        (sumtree-height (rope-sumtree big-rope)))

;; Release %big-bv reference before edit/lookup microbenchmarks
(set! %big-bv #f)

;; 2. Random point edit benchmark on 100 MiB Rope (1,000 edits)
(define edit-samples
  (let* ((ins (string->rope "edited"))
         (n 1000))
    ;; Warmup
    (do ((i 0 (+ i 1))) ((>= i 50))
      (rope-replace/delta big-rope 1024 1024 ins))
    (let loop ((i 0) (r big-rope) (acc '()))
      (if (>= i n)
          acc
          (let* ((pos (modulo (* (+ i 1) 104729) (- (rope-byte-length r) 64)))
                 (pos (rope-clip-offset r pos 'left))
                 (s (monotonic-ns)))
            (call-with-values (lambda () (rope-replace/delta r pos pos ins))
              (lambda (r2 _delta)
                (let ((e (monotonic-ns)))
                  (loop (+ i 1) r2 (cons (- e s) acc))))))))))

(define edit-med-us (/ (median-ns edit-samples) 1000.0))
(define edit-p95-us (/ (p95-ns edit-samples) 1000.0))
(format #t "100 MiB point edit (replace/delta): median ~,2f us, p95 ~,2f us~%"
        edit-med-us edit-p95-us)

;; 3. Coordinate conversion microbenchmarks on 100 MiB Rope (cold first-touch + warm cached)
(define (bench-lookup-pass label fn n)
  (let ((samples
         (let loop ((i 0) (acc '()))
           (if (>= i n)
               acc
               (let ((s (monotonic-ns)))
                 (fn i)
                 (let ((e (monotonic-ns)))
                   (loop (+ i 1) (cons (- e s) acc))))))))
    (let ((med-us (/ (median-ns samples) 1000.0))
          (p95-us (/ (p95-ns samples) 1000.0)))
      (format #t "100 MiB ~a: median ~,3f us, p95 ~,3f us~%" label med-us p95-us)
      med-us)))

(define total-b (rope-byte-length big-rope))
(define total-l (rope-line-count big-rope))
(define total-c (rope-char-length big-rope))

;; Use disjoint strides so cold pass hits fresh uncached chunks across 100 MiB
(define (b2p-fn i)
  (rope-byte->point big-rope (modulo (+ 50000 (* (+ i 1) 51977)) total-b)))
(define (p2b-fn i)
  (rope-point->byte big-rope (modulo (+ 1000 (* (+ i 1) 1009)) total-l) 12))
(define (c2b-fn i)
  (rope-char->byte big-rope (modulo (+ 25000 (* (+ i 1) 51193)) total-c)))
(define (b2pu16-fn i)
  (rope-byte->point-utf16 big-rope (modulo (+ 12288 (* (+ i 1) 51977)) total-b)))
(define (p2bu16-fn i)
  (rope-point-utf16->byte big-rope (modulo (+ 500 (* (+ i 1) 1009)) total-l) 12))

(define b2p-cold-us (bench-lookup-pass "byte->point (cold)" b2p-fn 2000))
(define p2b-cold-us (bench-lookup-pass "point->byte (cold)" p2b-fn 2000))
(define c2b-cold-us (bench-lookup-pass "char->byte (cold)"  c2b-fn 2000))
(define b2pu16-cold-us (bench-lookup-pass "byte->point-utf16 (cold)" b2pu16-fn 2000))
(define p2bu16-cold-us (bench-lookup-pass "point-utf16->byte (cold)" p2bu16-fn 2000))

;; Warm pass over the same 2,000 offsets now that their chunk masks are cached
(define b2p-warm-us (bench-lookup-pass "byte->point (warm)" b2p-fn 2000))
(define p2b-warm-us (bench-lookup-pass "point->byte (warm)" p2b-fn 2000))
(define c2b-warm-us (bench-lookup-pass "char->byte (warm)"  c2b-fn 2000))
(define b2pu16-warm-us (bench-lookup-pass "byte->point-utf16 (warm)" b2pu16-fn 2000))
(define p2bu16-warm-us (bench-lookup-pass "point-utf16->byte (warm)" p2bu16-fn 2000))

;; Gate summary
(define load-ok? (< load-ms 250.0))
(define edit-ok? (< edit-med-us 10.0))
(define cold-ok? (and (< b2p-cold-us 2.5) (< p2b-cold-us 2.5) (< c2b-cold-us 2.5)
                      (< b2pu16-cold-us 2.5) (< p2bu16-cold-us 2.5)))
(define warm-ok? (and (< b2p-warm-us 1.0) (< p2b-warm-us 1.0) (< c2b-warm-us 1.0)
                      (< b2pu16-warm-us 1.0) (< p2bu16-warm-us 1.0)))

(format #t "Gates: load<250ms=~a (~,2fms), edit<10us=~a (~,2fus), cold<2.5us=~a (~,3f/~,3f/~,3f/~,3f/~,3fus), warm<1.0us=~a (~,3f/~,3f/~,3f/~,3f/~,3fus)~%"
        load-ok? load-ms
        edit-ok? edit-med-us
        cold-ok? b2p-cold-us p2b-cold-us c2b-cold-us b2pu16-cold-us p2bu16-cold-us
        warm-ok? b2p-warm-us p2b-warm-us c2b-warm-us b2pu16-warm-us p2bu16-warm-us)

(exit (if (and load-ok? edit-ok? cold-ok? warm-ok?) 0 1))
