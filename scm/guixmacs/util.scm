;;; guixmacs --- Shared pure & lazy-autoloaded utilities (INV-B5 compliant)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs util)
  #:use-module ((srfi srfi-1) #:select (every))
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 binary-ports)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module (ice-9 threads)
  #:use-module ((guixmacs kernel raw) #:select (GM_EINVAL GM_EFBIG))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  ;; INV-B5: strictly lazy autoloads; never import (srfi srfi-13) or (ice-9 textual-ports).
  #:autoload (fibers scheduler) (current-scheduler)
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
            ;; Concurrency, scoped cleanup, dual-Guile GC guardian pump & source locs
            require-fibers-scheduler
            atomic-next-id!
            call-with-managed-resource
            register-after-gc-callback!
            make-guardian-pump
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

(define %user-module-init-lock (make-mutex))

(define (resolve-user-module! mod)
  "Resolve MOD (`#f' for `(guile-user)', an existing module, or a module-name
list) and safely initialize freshly created empty modules via
`beautify-user-module!' under a single process-wide lock."
  (cond
   ((not mod) (resolve-module '(guile-user)))
   ((module? mod) mod)
   (else
    (let ((m (resolve-module mod)))
      (with-mutex %user-module-init-lock
        (when (and (null? (module-uses m))
                   (not (module-public-interface m))
                   (not (equal? (module-name m) '(guile))))
          (beautify-user-module! m)))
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

(define (call-with-managed-resource make-res close-res proc)
  "Fibers-safe scoped cleanup helper (never uses `dynamic-wind', preserving INV-F1).
Calls `(make-res)'; if `(err e)' returns it unchanged, otherwise invokes
`(proc obj)' and guarantees `(close-res obj)' runs at most once on return or unwind."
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

(define %after-gc-callbacks-box (make-atomic-box '()))
(define %after-gc-armed-box (make-atomic-box #f))

(define (register-after-gc-callback! thunk)
  "Portable Guile 3.0 (BDW-GC) / Guile 4.0 (Whippet) after-GC registration
without triggering `-Wunbound-variable' on either matrix cell.
On Guile 3.0, attaches THUNK to `after-gc-hook'. On Guile 4.0 Whippet, uses a
self-rearming `(system finalizers)' sentinel (`%default-finalizer-priority' = 0,
running immediately after `%guardian-finalizer-priority' = 1) rather than
`add-after-gc-callback!', avoiding upstream Whippet's `pending_asyncs' self-cycle
when multiple GCs occur inside a single C primitive."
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
            (letrec ((arm!
                      (lambda ()
                        (add-fin! (cons 'gc-pump '())
                                  (lambda (_sentinel)
                                    (for-each (lambda (cb) (false-if-exception (cb)))
                                              (atomic-box-ref %after-gc-callbacks-box))
                                    (arm!)))
                        #f)))
              (arm!)))))))

(define* (make-guardian-pump guardian finalize!
                             #:optional (state-box (make-atomic-box 'idle)))
  "Return a non-blocking, re-entrancy-safe 3-state CAS guardian pump thunk
(`idle' -> `pumping' -> `again'). Safe to invoke from Guile 3.0 `after-gc-hook'
or Guile 4.0 `add-after-gc-callback!'."
  (define (drain-once!)
    (let loop ()
      (let ((obj (guardian)))
        (when obj
          (finalize! obj)
          (loop)))))
  (lambda ()
    (let try-claim ()
      (let ((prev (atomic-box-compare-and-swap! state-box 'idle 'pumping)))
        (cond
         ((eq? prev 'idle)
          (let ((clean-exit? #f))
            (dynamic-wind
              (lambda () #f)
              (lambda ()
                (let pump-loop ()
                  (drain-once!)
                  (let ((st (atomic-box-compare-and-swap! state-box 'pumping 'idle)))
                    (if (eq? st 'pumping)
                        (set! clean-exit? #t)
                        (begin
                          (atomic-box-set! state-box 'pumping)
                          (pump-loop))))))
              (lambda ()
                (unless clean-exit?
                  (atomic-box-set! state-box 'idle))))))
         ((eq? prev 'pumping)
          (let ((prev2 (atomic-box-compare-and-swap! state-box 'pumping 'again)))
            (when (eq? prev2 'idle)
              (try-claim))))
         (else #f))))))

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
