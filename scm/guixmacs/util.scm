;;; guixmacs --- Shared pure & lazy-autoloaded utilities (INV-B5 compliant)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs util)
  #:use-module ((srfi srfi-1) #:select (every))
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 binary-ports)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module ((guixmacs kernel raw) #:select (GM_EINVAL GM_EFBIG))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  ;; INV-B5: strictly lazy autoloads; never import (srfi srfi-13) or (ice-9 textual-ports).
  #:autoload (fibers scheduler) (current-scheduler yield-current-task)
  #:autoload (ice-9 pretty-print) (truncated-print)
  #:re-export (validate-bv-slice)
  #:export (;; Numeric, string & alist validation
            exact-nonneg-int?
            exact-pos-int?
            exact-int-in-range?
            assert-exact-int-range
            nul-free-string?
            assert-nul-free-string
            symbol-alist?
            ;; Pure ASCII case-insensitive string ops & truncation
            ascii-downcase
            ascii-contains-ci?
            ascii-prefix-ci?
            ascii-ci=?
            truncate-string
            ;; Module-name validation, path mapping & locked user-module resolution
            symbol-list-nonempty?
            valid-module-segment?
            valid-module-name?
            module-name->rel-path
            resolve-user-module!
            ;; Wire-escaped string byte bounding
            char-wire-bytes
            bound-wire-string/used
            bound-wire-string
            ;; Bignum & cycle-safe value representation
            huge-number-repr
            scrub-for-repr
            safe-value-repr
            ;; Bounded bytevector concatenation & TOCTOU-hardened regular-file I/O
            concat-bytevectors
            concat-bytevectors-rev
            read-port-bounded
            read-regular-file-bounded
            read-regular-file-utf8
            ;; Concurrency, Fibers-safe locks, prompt-abort cleanup, GC cohort & hot records
            require-fibers-scheduler
            atomic-next-id!
            make-nonblocking-lock
            with-nonblocking-lock
            %eval-cleanup-box
            %eval-cancel-defer-box
            %eval-abort-check
            %test-yield-hook
            maybe-test-yield!
            call-with-eval-cleanup
            call-with-managed-resource
            register-after-gc-callback!
            make-guardian-pump
            ensure-hot-record-type!
            define-hot-record-type
            extract-guile-source-loc))

;;; ============================================================================
;;; 1. Numeric, string & alist validation
;;; ============================================================================

(define (exact-nonneg-int? x)
  (and (integer? x) (exact? x) (>= x 0)))

(define (exact-pos-int? x)
  (and (integer? x) (exact? x) (> x 0)))

(define (exact-int-in-range? x lo hi)
  (and (integer? x) (exact? x) (>= x lo) (<= x hi)))

(define (assert-exact-int-range who name val lo hi)
  (unless (exact-int-in-range? val lo hi)
    (raise-assertion-error
     who
     (format #f "~a must be an exact integer in [~a, ~a], got ~s"
             name lo hi val))))

(define (nul-free-string? x)
  (and (string? x) (not (string-index x #\nul))))

(define (assert-nul-free-string who name val)
  (unless (string? val)
    (raise-assertion-error
     who
     (format #f "~a must be a string, got ~s" name val)))
  (when (string-index val #\nul)
    (raise-assertion-error
     who
     (format #f "~a contains NUL character" name))))

(define (symbol-alist? xs)
  (and (list? xs)
       (every (lambda (entry) (and (pair? entry) (symbol? (car entry)))) xs)))

;;; ============================================================================
;;; 2. Pure ASCII case-insensitive string ops & truncation
;;; ============================================================================

(define (ascii-downcase ch)
  (if (and (char>=? ch #\A) (char<=? ch #\Z))
      (integer->char (+ (char->integer ch) 32))
      ch))

(define (ascii-contains-ci? haystack needle)
  (let ((hlen (string-length haystack))
        (nlen (string-length needle)))
    (cond
     ((= nlen 0) #t)
     ((> nlen hlen) #f)
     (else
      (let ((limit (- hlen nlen)))
        (let outer ((i 0))
          (cond
           ((> i limit) #f)
           ((let inner ((j 0))
              (cond
               ((= j nlen) #t)
               ((char=? (ascii-downcase (string-ref haystack (+ i j)))
                        (ascii-downcase (string-ref needle j)))
                (inner (+ j 1)))
               (else #f)))
            #t)
           (else (outer (+ i 1))))))))))

(define (ascii-prefix-ci? prefix str)
  (let ((plen (string-length prefix))
        (slen (string-length str)))
    (and (<= plen slen)
         (let loop ((i 0))
           (cond
            ((= i plen) #t)
            ((char=? (ascii-downcase (string-ref prefix i))
                     (ascii-downcase (string-ref str i)))
             (loop (+ i 1)))
            (else #f))))))

(define (ascii-ci=? a b)
  (and (= (string-length a) (string-length b))
       (ascii-prefix-ci? a b)))

(define* (truncate-string s max-len #:optional (suffix "..."))
  (if (and (string? s) (> (string-length s) max-len))
      (string-append (substring s 0 max-len) suffix)
      s))

;;; ============================================================================
;;; 3. Module-name validation, path mapping & locked user-module resolution
;;; ============================================================================

(define (symbol-list-nonempty? x)
  (and (pair? x) (list? x) (every symbol? x)))

(define (valid-module-segment? sym-or-str)
  (let ((s (cond
            ((symbol? sym-or-str) (symbol->string sym-or-str))
            ((string? sym-or-str) sym-or-str)
            (else #f))))
    (and s
         (> (string-length s) 0)
         (not (string=? s "."))
         (not (string=? s ".."))
         (not (string-index s #\/))
         (not (string-index s #\nul)))))

(define (valid-module-name? x)
  (and (symbol-list-nonempty? x)
       (every valid-module-segment? x)))

(define (module-name->rel-path mod-name)
  (and (valid-module-name? mod-name)
       (let loop ((rest mod-name) (acc ""))
         (if (null? rest)
             (string-append acc ".scm")
             (let ((seg (symbol->string (car rest))))
               (loop (cdr rest)
                     (if (string-null? acc)
                         seg
                         (string-append acc "/" seg))))))))

(define-once %user-module-init-lock (make-atomic-box #f))

(define (resolve-user-module! mod)
  "Resolve MOD (`#f' for `(guile-user)', an existing module, or a module-name
list) and safely initialize freshly created empty modules via
`beautify-user-module!' under a Fibers-safe non-blocking lock."
  (cond
   ((not mod) (resolve-module '(guile-user)))
   ((module? mod) mod)
   (else
    (let ((m (resolve-module mod)))
      (with-nonblocking-lock %user-module-init-lock
        (lambda ()
          (when (and (null? (module-uses m))
                     (not (module-public-interface m))
                     (not (equal? (module-name m) '(guile))))
            (beautify-user-module! m))))
      m))))

;;; ============================================================================
;;; 4. Wire-escaped string byte bounding
;;; ============================================================================

(define (char-wire-bytes ch)
  ;; Conservative upper bound on UTF-8 bytes emitted by Guile `write` inside a string literal.
  (let ((cp (char->integer ch)))
    (cond
     ((or (= cp 34) (= cp 92)) 2)                    ; \" or \\
     ((and (>= cp 7) (<= cp 13)) 2)                  ; \a \b \t \n \v \f \r
     ((or (< cp 32) (= cp 127)) 6)                   ; \xNN;
     ((< cp #x80) 1)
     ((< cp #x800) 2)
     ((< cp #x10000) 3)
     (else 4))))

(define (string-wire-bytes s)
  (let ((len (string-length s)))
    (let loop ((i 0) (acc 0))
      (if (>= i len)
          acc
          (loop (+ i 1) (+ acc (char-wire-bytes (string-ref s i))))))))

(define* (bound-wire-string/used s max-wire-bytes
                                 #:key
                                 (suffix "...")
                                 (non-string-fallback "")
                                 (reserve-suffix? #f))
  "Bound S to at most MAX-WIRE-BYTES of wire-escaped string body bytes.
Returns `(values bounded-string-or-fallback total-wire-bytes-including-quotes)'.
When RESERVE-SUFFIX? is `#t', truncation reserves `(string-wire-bytes suffix)'
inside MAX-WIRE-BYTES so the truncated output itself stays within the cap."
  (if (not (string? s))
      (values non-string-fallback 2)
      (let* ((len (string-length s))
             (cap (max 0 max-wire-bytes))
             (suffix-bytes (string-wire-bytes suffix)))
        (if reserve-suffix?
            (let ((cut-limit (max 0 (- cap suffix-bytes))))
              (let loop ((i 0) (used 0) (cut-i 0) (cut-used 0))
                (if (>= i len)
                    (values s (+ used 2))
                    (let* ((cb (char-wire-bytes (string-ref s i)))
                           (next-used (+ used cb)))
                      (if (<= next-used cap)
                          (if (<= next-used cut-limit)
                              (loop (+ i 1) next-used (+ i 1) next-used)
                              (loop (+ i 1) next-used cut-i cut-used))
                          (values (string-append (substring s 0 cut-i) suffix)
                                  (+ cut-used 2 suffix-bytes)))))))
            (let loop ((i 0) (used 0))
              (if (>= i len)
                  (values s (+ used 2))
                  (let ((cb (char-wire-bytes (string-ref s i))))
                    (if (<= (+ used cb) cap)
                        (loop (+ i 1) (+ used cb))
                        (values (string-append (substring s 0 i) suffix)
                                (+ used 2 suffix-bytes))))))))))

(define* (bound-wire-string s max-wire-bytes
                            #:key
                            (suffix "...")
                            (non-string-fallback "")
                            (reserve-suffix? #f))
  (call-with-values
    (lambda ()
      (bound-wire-string/used s max-wire-bytes
                              #:suffix suffix
                              #:non-string-fallback non-string-fallback
                              #:reserve-suffix? reserve-suffix?))
    (lambda (res _used) res)))

;;; ============================================================================
;;; 5. Bignum- & cycle-safe value representation
;;; ============================================================================

(define* (huge-number-repr val #:optional (max-bits 1024))
  (cond
   ((and (integer? val) (exact? val))
    (let ((bits (integer-length val)))
      (and (> bits max-bits)
           (format #f "#<bignum ~a-bit>" bits))))
   ((and (rational? val) (exact? val))
    (and (or (> (integer-length (numerator val)) max-bits)
             (> (integer-length (denominator val)) max-bits))
         "#<big-rational>"))
   ((and (complex? val) (not (real? val)))
    (and (or (huge-number-repr (real-part val) max-bits)
             (huge-number-repr (imag-part val) max-bits))
         "#<big-complex>"))
   (else #f)))

(define* (scrub-for-repr val depth
                         #:key
                         (max-bits 1024)
                         (max-items 32)
                         (max-string-chars #f)
                         (summarize-bytevectors? #f))
  (cond
   ((huge-number-repr val max-bits) => identity)
   ((and max-string-chars (string? val))
    (truncate-string val max-string-chars))
   ((and summarize-bytevectors? (bytevector? val))
    (if (> (bytevector-length val) max-items)
        (format #f "#vu8(~a bytes)" (bytevector-length val))
        val))
   ((<= depth 0)
    (if (or (pair? val) (vector? val)) '... val))
   ((pair? val)
    (let loop ((xs val) (k max-items) (acc '()))
      (cond
       ((null? xs) (reverse acc))
       ((<= k 0) (append (reverse acc) '(...)))
       ((pair? xs)
        (loop (cdr xs)
              (- k 1)
              (cons (scrub-for-repr (car xs) (- depth 1)
                                    #:max-bits max-bits
                                    #:max-items max-items
                                    #:max-string-chars max-string-chars
                                    #:summarize-bytevectors? summarize-bytevectors?)
                    acc)))
       (else
        (let ((tail (scrub-for-repr xs (- depth 1)
                                    #:max-bits max-bits
                                    #:max-items max-items
                                    #:max-string-chars max-string-chars
                                    #:summarize-bytevectors? summarize-bytevectors?)))
          (let build ((rev acc) (res tail))
            (if (null? rev) res (build (cdr rev) (cons (car rev) res)))))))))
   ((vector? val)
    (let* ((len (vector-length val))
           (take (min len max-items))
           (out (make-vector (if (> len max-items) (+ max-items 1) take))))
      (do ((i 0 (+ i 1))) ((>= i take))
        (vector-set! out i
                     (scrub-for-repr (vector-ref val i) (- depth 1)
                                     #:max-bits max-bits
                                     #:max-items max-items
                                     #:max-string-chars max-string-chars
                                     #:summarize-bytevectors? summarize-bytevectors?)))
      (when (> len max-items)
        (vector-set! out max-items '...))
      out))
   (else val)))

(define* (safe-value-repr val
                          #:key
                          (max-width 120)
                          (depth 8)
                          (max-bits 1024)
                          (max-items 32)
                          (max-string-chars #f)
                          (summarize-bytevectors? #f)
                          (truncate-output? #f))
  (or (huge-number-repr val max-bits)
      (with-exception-handler
        (lambda (_ex) "#<unprintable>")
        (lambda ()
          (let ((p (open-output-string))
                (scrubbed (scrub-for-repr val depth
                                          #:max-bits max-bits
                                          #:max-items max-items
                                          #:max-string-chars max-string-chars
                                          #:summarize-bytevectors? summarize-bytevectors?)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception (close-port p))
                (raise-exception ex))
              (lambda ()
                (truncated-print scrubbed p #:width max-width)
                (let ((s (get-output-string p)))
                  (close-port p)
                  (if truncate-output?
                      (truncate-string s max-width)
                      s)))
              #:unwind? #t)))
        #:unwind? #t)))

;;; ============================================================================
;;; 6. Bounded bytevector concatenation & TOCTOU-hardened regular-file I/O
;;; ============================================================================

(define* (concat-bytevectors bvs #:optional (total-len #f))
  (cond
   ((null? bvs) (make-bytevector 0))
   ((null? (cdr bvs)) (car bvs))
   (else
    (let* ((total (or total-len
                      (let sum ((xs bvs) (acc 0))
                        (if (null? xs)
                            acc
                            (sum (cdr xs) (+ acc (bytevector-length (car xs))))))))
           (out (make-bytevector total 0)))
      (let loop ((xs bvs) (off 0))
        (if (null? xs)
            out
            (let* ((bv (car xs))
                   (n (bytevector-length bv)))
              (when (> n 0)
                (bytevector-copy! bv 0 out off n))
              (loop (cdr xs) (+ off n)))))))))

(define (concat-bytevectors-rev rev-chunks total-len)
  (cond
   ((null? rev-chunks) (make-bytevector 0))
   ((null? (cdr rev-chunks)) (car rev-chunks))
   (else (concat-bytevectors (reverse rev-chunks) total-len))))

(define* (read-port-bounded who port max-bytes #:optional (chunk-size 65536))
  (let loop ((chunks '()) (total 0))
    (let* ((remaining (+ (- max-bytes total) 1))
           (ask (min chunk-size remaining))
           (chunk (get-bytevector-n port ask)))
      (if (eof-object? chunk)
          (ok (concat-bytevectors-rev chunks total))
          (let ((next-total (+ total (bytevector-length chunk))))
            (if (> next-total max-bytes)
                (err (make-kernel-error
                      who GM_EFBIG
                      (format #f "source file exceeds ~a-byte limit" max-bytes)))
                (loop (cons chunk chunks) next-total)))))))

(define* (read-regular-file-bounded who path max-bytes #:optional (chunk-size 65536))
  (catch 'system-error
    (lambda ()
      (let ((st (stat path)))
        (cond
         ((not (eq? (stat:type st) 'regular))
          (err (make-kernel-error
                who GM_EINVAL
                (format #f "refusing to read non-regular file (type=~a): ~a"
                        (stat:type st) path))))
         ((> (stat:size st) max-bytes)
          (err (make-kernel-error
                who GM_EFBIG
                (format #f "source file size ~a exceeds ~a-byte limit: ~a"
                        (stat:size st) max-bytes path))))
         (else
          (let ((p (open-file path "rb")))
            (let ((res
                   (with-exception-handler
                     (lambda (ex)
                       (false-if-exception (close-port p))
                       (raise-exception ex))
                     (lambda ()
                       (let ((fst (stat p)))
                         (cond
                          ((not (eq? (stat:type fst) 'regular))
                           (err (make-kernel-error
                                 who GM_EINVAL
                                 (format #f "refusing to read non-regular file (type=~a): ~a"
                                         (stat:type fst) path))))
                          ((> (stat:size fst) max-bytes)
                           (err (make-kernel-error
                                 who GM_EFBIG
                                 (format #f "source file size ~a exceeds ~a-byte limit: ~a"
                                         (stat:size fst) max-bytes path))))
                          (else
                           (read-port-bounded who p max-bytes chunk-size)))))
                     #:unwind? #t)))
              (false-if-exception (close-port p))
              res))))))
    (lambda args
      (err (errno->kernel-error who (system-error-errno args))))))

(define* (read-regular-file-utf8 who path max-bytes #:optional (chunk-size 65536))
  (result-and-then (read-regular-file-bounded who path max-bytes chunk-size)
                   utf8->string-strict))

;;; ============================================================================
;;; 7. Concurrency, scoped cleanup, dual-Guile GC guardian pump & source locs
;;; ============================================================================

(define (require-fibers-scheduler who)
  (let ((sched (current-scheduler)))
    (unless sched
      (raise-assertion-error who "must be called inside a Fibers scheduler"))
    sched))

(define (atomic-next-id! box)
  (let loop ()
    (let* ((cur (atomic-box-ref box))
           (next (+ cur 1)))
      (if (= (atomic-box-compare-and-swap! box cur next) cur)
          next
          (loop)))))

(define (make-nonblocking-lock)
  "Create a Fibers- and multi-pthread-safe non-blocking atomic lock (INV-F1)."
  (make-atomic-box #f))

(define-once %eval-cleanup-box (make-parameter #f))
(define-once %eval-cancel-defer-box (make-parameter #f))
(define-once %eval-abort-check (make-parameter #f))
(define-once %test-yield-hook (make-parameter #f))

(define-inlinable (maybe-test-yield!)
  (let ((h (%test-yield-hook)))
    (when h (h))))

(define (with-nonblocking-lock lock thunk)
  "Execute strictly non-suspending THUNK while holding atomic LOCK.
Uses a Fiber-local `%eval-cancel-defer-box' counter (avoiding Guile's C
`call-with-blocked-asyncs' / `scm_dynwind_end' frame, which triggers upstream
Guile 4.0 Whippet's `scm_async_tick' `pending_asyncs' self-cycle when GC or
finalizers run inside blocked asyncs) so `abort-to-prompt' eval cancellation is
deferred until the lock is released, while contended waiters cooperatively yield
via `yield-current-task'. Preserves multiple return values and introduces zero
`dynamic-wind' barriers (INV-F1)."
  (let ((dbox (%eval-cancel-defer-box)))
    (let acquire ((spins 0))
      (when dbox
        (atomic-box-set! dbox (+ (atomic-box-ref dbox) 1)))
      (if (eq? (atomic-box-compare-and-swap! lock #f #t) #f)
          (call-with-values
            (lambda ()
              (with-exception-handler
                (lambda (ex)
                  (atomic-box-set! lock #f)
                  (when dbox
                    (atomic-box-set! dbox (- (atomic-box-ref dbox) 1)))
                  (raise-exception ex))
                thunk
                #:unwind? #t))
            (lambda vals
              (atomic-box-set! lock #f)
              (when dbox
                (let ((rem (- (atomic-box-ref dbox) 1)))
                  (atomic-box-set! dbox rem)
                  (when (= rem 0)
                    (let ((chk (%eval-abort-check)))
                      (when chk (chk))))))
              (apply values vals)))
          (begin
            (when dbox
              (let ((rem (- (atomic-box-ref dbox) 1)))
                (atomic-box-set! dbox rem)
                (when (= rem 0)
                  (let ((chk (%eval-abort-check)))
                    (when chk (chk))))))
            (cond
             ((current-scheduler)
              (yield-current-task)
              (maybe-test-yield!))
             ((>= spins 16) (usleep 50)))
            (acquire (+ spins 1)))))))

(define (eval-cleanup-push! box fn)
  (when box
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (unless (eq? (atomic-box-compare-and-swap! box cur (cons fn cur)) cur)
          (loop))))))

(define (eval-cleanup-remove! box fn)
  (when box
    (let loop ()
      (let* ((cur (atomic-box-ref box))
             (next (let rm ((xs cur) (acc '()))
                     (cond
                      ((null? xs) (reverse acc))
                      ((eq? (car xs) fn) (append (reverse acc) (cdr xs)))
                      (else (rm (cdr xs) (cons (car xs) acc)))))))
        (unless (eq? (atomic-box-compare-and-swap! box cur next) cur)
          (loop))))))

(define (call-with-eval-cleanup cleanup! thunk)
  "Run THUNK and guarantee CLEANUP! runs at most once on normal return,
exception unwind, or `abort-to-prompt' cancellation inside an async eval
(INV-F1: zero `dynamic-wind' barriers; preserves multiple return values)."
  (let* ((ran-box (make-atomic-box #f))
         (cbox (%eval-cleanup-box))
         (once-cleanup!
          (lambda ()
            (when (eq? (atomic-box-compare-and-swap! ran-box #f #t) #f)
              (cleanup!)))))
    (eval-cleanup-push! cbox once-cleanup!)
    (call-with-values
      (lambda ()
        (with-exception-handler
          (lambda (ex)
            (eval-cleanup-remove! cbox once-cleanup!)
            (once-cleanup!)
            (raise-exception ex))
          thunk
          #:unwind? #t))
      (lambda vals
        (eval-cleanup-remove! cbox once-cleanup!)
        (once-cleanup!)
        (apply values vals)))))

(define (call-with-managed-resource make-res close-res proc)
  "Fibers-safe scoped cleanup helper (never uses `dynamic-wind', preserving INV-F1).
Calls `(make-res)'; if `(err e)' returns it unchanged, otherwise invokes
`(proc obj)' and guarantees `(close-res obj)' runs at most once on return,
exception unwind, or `abort-to-prompt' eval cancellation."
  (result-match (make-res)
    ((err e) (err e))
    ((ok obj)
     (call-with-eval-cleanup
       (lambda () (close-res obj))
       (lambda () (proc obj))))))

(define-once %after-gc-callbacks-box (make-atomic-box '()))
(define-once %after-gc-armed-box (make-atomic-box #f))
(define %whippet-sentinel-cohort-size 4)

(define (register-after-gc-callback! thunk)
  "Portable Guile 3.0 (BDW-GC) / Guile 4.0 (Whippet) after-GC registration
without triggering `-Wunbound-variable' on either matrix cell.
On Guile 3.0, attaches THUNK to `after-gc-hook'. On Guile 4.0 Whippet, arms a
4-sentinel pre-rearming `(system finalizers)' generation cohort (`%default-finalizer-priority'
= 0, running after `%guardian-finalizer-priority' = 1), defeating upstream
Whippet's `pending_asyncs' self-cycle, unarmed callback windows, concurrent
`(gc)' LIFO pop races, and single-cell conservative-stack false pinning."
  (let ((guile-mod (resolve-module '(guile))))
    (if (module-bound? guile-mod 'after-gc-hook)
        (add-hook! (module-ref guile-mod 'after-gc-hook) thunk)
        (let* ((fin-mod (false-if-exception (resolve-interface '(system finalizers))))
               (add-fin! (and fin-mod (module-ref fin-mod 'add-finalizer!))))
          (let cas-loop ()
            (let ((cur (atomic-box-ref %after-gc-callbacks-box)))
              (unless (memq thunk cur)
                (unless (eq? (atomic-box-compare-and-swap!
                              %after-gc-callbacks-box cur (cons thunk cur))
                             cur)
                  (cas-loop)))))
          (when (and add-fin!
                     (eq? (atomic-box-compare-and-swap! %after-gc-armed-box #f #t) #f))
            (letrec ((arm-generation!
                      (lambda ()
                        (let ((rearmed? (make-atomic-box #f)))
                          (let loop ((i 0))
                            (when (< i %whippet-sentinel-cohort-size)
                              (add-fin! (vector 'gc-pump i)
                                        (lambda (_sentinel)
                                          ;; Pre-rearm next generation BEFORE running pumps
                                          (when (eq? (atomic-box-compare-and-swap!
                                                      rearmed? #f #t)
                                                     #f)
                                            (arm-generation!))
                                          (for-each (lambda (cb) (false-if-exception (cb)))
                                                    (atomic-box-ref %after-gc-callbacks-box))))
                              (loop (+ i 1)))))
                        #f)))
              (arm-generation!)))))))

(define* (make-guardian-pump guardian finalize!
                             #:optional (state-box (make-atomic-box 'idle)))
  "Return a non-blocking, re-entrancy-safe 3-state CAS guardian pump thunk
(`idle' -> `pumping' -> `again'). Safe to invoke from Guile 3.0 `after-gc-hook'
or Guile 4.0 Whippet finalizer callbacks (INV-F1 / INV-F3: zero `dynamic-wind')."
  (define (drain-once!)
    (let loop ()
      (let ((obj (guardian)))
        (when obj
          (false-if-exception (finalize! obj))
          (loop)))))
  (lambda ()
    (let try-claim ()
      (let ((prev (atomic-box-compare-and-swap! state-box 'idle 'pumping)))
        (cond
         ((eq? prev 'idle)
          (with-exception-handler
            (lambda (ex)
              (atomic-box-set! state-box 'idle)
              (raise-exception ex))
            (lambda ()
              (let pump-loop ()
                (drain-once!)
                (let ((st (atomic-box-compare-and-swap! state-box 'pumping 'idle)))
                  (unless (eq? st 'pumping)
                    (atomic-box-set! state-box 'pumping)
                    (pump-loop)))))
            #:unwind? #t))
         ((eq? prev 'pumping)
          (let ((prev2 (atomic-box-compare-and-swap! state-box 'pumping 'again)))
            (when (eq? prev2 'idle)
              (try-claim))))
         (else #f))))))

;;; ============================================================================
;;; 8. Hot-reloadable non-generative record types
;;; ============================================================================

(define (ensure-hot-record-type! mod type-name fields)
  "Return an existing `record-type?' RTD bound to TYPE-NAME in MOD when its
field list matches FIELDS, preserving live instance predicates across
`module/reload'; otherwise mint a fresh `make-record-type'."
  (let* ((var (and mod (module-local-variable mod type-name)))
         (prev (and var (variable-bound? var) (variable-ref var))))
    (if (and prev
             (record-type? prev)
             (equal? (record-type-fields prev) fields))
        prev
        (make-record-type type-name fields))))

(define-syntax define-hot-record-type
  (lambda (stx)
    (syntax-case stx ()
      ((_ type-name (ctor ctor-arg ...) pred field-spec ...)
       (let* ((field-specs #'(field-spec ...))
              (field-names
               (map (lambda (fs)
                      (syntax-case fs ()
                        ((fname getter) (syntax->datum #'fname))
                        ((fname getter setter) (syntax->datum #'fname))))
                    field-specs))
              (ctor-args #'(ctor-arg ...))
              (ctor-arg-syms (map syntax->datum ctor-args))
              (ctor-arg-alist (map cons ctor-arg-syms ctor-args))
              (check-ctor-arg
               (lambda (sym)
                 (unless (memq sym field-names)
                   (syntax-violation 'define-hot-record-type
                                     "constructor argument not in record fields"
                                     stx sym))))
              (init-exprs
               (map (lambda (fn)
                      (let ((pair (assq fn ctor-arg-alist)))
                        (if pair
                            (cdr pair)
                            #'(if #f #f))))
                    field-names))
              (accessor-defs
               (let lp ((specs field-specs) (idx 0) (acc '()))
                 (if (null? specs)
                     (reverse acc)
                     (let ((fs (car specs))
                           (idx-stx (datum->syntax stx idx)))
                       (syntax-case fs ()
                         ((_fname getter)
                          (lp (cdr specs) (+ idx 1)
                              (cons
                               #`(define (getter s)
                                   (if (and (struct? s) (eq? (struct-vtable s) type-name))
                                       (struct-ref s #,idx-stx)
                                       (scm-error 'wrong-type-arg 'getter
                                                  "Wrong type argument: ~S"
                                                  (list s) (list s))))
                               acc)))
                         ((_fname getter setter)
                          (lp (cdr specs) (+ idx 1)
                              (cons
                               #`(begin
                                   (define (getter s)
                                     (if (and (struct? s) (eq? (struct-vtable s) type-name))
                                         (struct-ref s #,idx-stx)
                                         (scm-error 'wrong-type-arg 'getter
                                                    "Wrong type argument: ~S"
                                                    (list s) (list s))))
                                   (define (setter s v)
                                     (if (and (struct? s) (eq? (struct-vtable s) type-name))
                                         (struct-set! s #,idx-stx v)
                                         (scm-error 'wrong-type-arg 'setter
                                                    "Wrong type argument: ~S"
                                                    (list s) (list s)))))
                               acc)))))))))
         (for-each check-ctor-arg ctor-arg-syms)
         #`(begin
             (define type-name
               (ensure-hot-record-type! (current-module)
                                        'type-name
                                        '#,(datum->syntax stx field-names)))
             (define (ctor ctor-arg ...)
               (make-struct/simple type-name #,@init-exprs))
             (define (pred obj)
               (and (struct? obj) (eq? (struct-vtable obj) type-name)))
             #,@accessor-defs))))))

(define (extract-guile-source-loc src)
  "Normalize Guile source tuples `(offset file line . col)' and `#(file line col)'
vectors into `(values filename 1-based-line 0-based-col)'."
  (cond
   ((and (pair? src) (pair? (cdr src)) (pair? (cddr src)))
    (let ((file (cadr src))
          (line (caddr src))
          (col (cdddr src)))
      (values (and (string? file) file)
              (and (exact-nonneg-int? line) (+ line 1))
              (and (exact-nonneg-int? col) col))))
   ((and (vector? src) (>= (vector-length src) 3))
    (let ((file (vector-ref src 0))
          (line (vector-ref src 1))
          (col (vector-ref src 2)))
      (values (and (string? file) file)
              (and (exact-nonneg-int? line) (+ line 1))
              (and (exact-nonneg-int? col) col))))
   (else (values #f #f #f))))
