;;; guixmacs --- Transport-agnostic live Lisp image, eval/region & hot-reload
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs image)
  #:use-module ((srfi srfi-1) #:select (every lset-difference))
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 binary-ports)
  #:use-module (ice-9 control)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module ((ice-9 textual-ports) #:select (make-custom-textual-output-port
                                                put-string))
  #:use-module (ice-9 threads)
  #:use-module ((guixmacs kernel raw) #:select (GM_ENOENT GM_EINVAL GM_EFBIG))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs env)
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers scheduler) (current-scheduler)
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:autoload (fibers operations) (wrap-operation
                                  perform-operation)
  #:autoload (guixmacs kernel pool) (io-pool? io-read-file)
  #:autoload (system base compile) (compile)
  #:autoload (system vm loader) (load-thunk-from-memory)
  #:autoload (system vm frame) (frame-bindings
                                binding-name
                                binding-ref)
  #:autoload (ice-9 pretty-print) (truncated-print)
  #:export (;; Live image
            <live-image>
            make-live-image
            live-image?
            live-image-boot-ns
            live-image-uptime-ns
            live-image-object-limit
            live-image-debugger-hook
            set-live-image-debugger-hook!
            live-image-reloads
            ;; Live object presentation table
            <object-ref>
            object-ref?
            object-ref-id
            object-ref-type
            object-ref-repr
            image-register-object!
            image-object-ref
            image-recent-objects
            ;; Structured stack frames
            <stack-frame>
            stack-frame?
            stack-frame-index
            stack-frame-proc-name
            stack-frame-filename
            stack-frame-line
            stack-frame-col
            stack-frame-bindings
            ;; Eval outcomes & errors
            <eval-outcome>
            eval-outcome?
            eval-outcome-values
            eval-outcome-value-refs
            eval-outcome-forms-count
            eval-outcome-stdout
            eval-outcome-stderr
            eval-outcome-warnings
            eval-outcome-module-name
            eval-outcome-elapsed-ns
            <eval-error>
            eval-error?
            eval-error-kind
            eval-error-exception
            eval-error-message
            eval-error-frames
            eval-error-stdout
            eval-error-stderr
            eval-error-warnings
            eval-error-elapsed-ns
            format-eval-error
            ;; Async cancellable eval handles
            <eval-handle>
            eval-handle?
            eval-handle-id
            eval-handle-module-name
            eval-handle-filename
            eval-handle-line
            eval-handle-started-ns
            eval-handle-done?
            eval-handle-interrupted?
            eval-handle-interrupt!
            eval-handle-operation
            eval-handle-await
            image-active-evals
            image-lookup-eval
            ;; Module reload reports
            <reload-report>
            reload-report?
            reload-report-module-name
            reload-report-path
            reload-report-forms-count
            reload-report-previous-exports
            reload-report-current-exports
            reload-report-added-exports
            reload-report-removed-exports
            reload-report-warnings
            reload-report-elapsed-ns
            reload-report-reloaded-ns
            ;; Eval, region & reload APIs
            current-eval-cancel-operation
            image-eval-region
            image-eval-string
            image-eval-async
            image-load-file
            image-eval-file-region
            image-reload-module!))

;;; --- Constants & private sentinels ---

(define %not-found (list 'gm-image-not-found))
(define %max-repr-width 120)
(define %max-captured-frames 64)
(define %max-captured-bindings 32)
(define %image-max-error-bindings-total 128)
(define %image-max-error-msg-chars 4096)
(define %image-max-exact-int-bits 1024)
(define %image-max-error-irritants 64)
(define %image-max-irritant-chars 256)
(define %image-max-origin-chars 120)
(define %image-default-max-output-bytes 1048576)
(define %image-truncation-notice "\n...[output truncated]")
(define %image-max-source-file-bytes 16777216)
(define %image-max-i32 2147483647)
(define %cancel-preempt-grace-ns 25000000)
(define %default-warnings '(arity-mismatch unbound-variable))

(define %image-cancel-cell (make-parameter #f))
(define %image-eval-cleanup-box (make-parameter #f))
(define %image-eval-detach-box (make-parameter #f))
(define %image-eval-abort-check (make-parameter #f))
(define %image-eval-eof-cancel-check (make-parameter #f))

(define (current-eval-cancel-operation)
  (let ((cell (%image-cancel-cell)))
    (and cell
         (begin
           (atomic-box-set! (cdr cell) #t)
           (car cell)))))

;;; --- Record definitions ---

(define-record-type <live-image>
  (%make-live-image boot-ns lock reload-active reload-cvar next-eval-id next-obj-id object-limit
                    objects order-head order-tail object-count
                    active-evals reloads debugger-hook-box)
  live-image?
  (boot-ns live-image-boot-ns)
  (lock live-image-lock)
  (reload-active live-image-reload-active)
  (reload-cvar live-image-reload-cvar)
  (next-eval-id live-image-next-eval-id)
  (next-obj-id live-image-next-obj-id)
  (object-limit live-image-object-limit)
  (objects live-image-objects)
  (order-head live-image-order-head set-live-image-order-head!)
  (order-tail live-image-order-tail set-live-image-order-tail!)
  (object-count live-image-object-count set-live-image-object-count!)
  (active-evals live-image-active-evals-table)
  (reloads live-image-reloads-table)
  (debugger-hook-box live-image-debugger-hook-box))

(define-record-type <object-ref>
  (%make-object-ref id type repr)
  object-ref?
  (id object-ref-id)
  (type object-ref-type)
  (repr object-ref-repr))

(define-record-type <stack-frame>
  (%make-stack-frame index proc-name filename line col bindings)
  stack-frame?
  (index stack-frame-index)
  (proc-name stack-frame-proc-name)
  (filename stack-frame-filename)
  (line stack-frame-line)
  (col stack-frame-col)
  (bindings stack-frame-bindings))

(define-record-type <eval-outcome>
  (%make-eval-outcome values value-refs forms-count stdout stderr warnings
                      module-name elapsed-ns)
  eval-outcome?
  (values eval-outcome-values)
  (value-refs eval-outcome-value-refs)
  (forms-count eval-outcome-forms-count)
  (stdout eval-outcome-stdout)
  (stderr eval-outcome-stderr)
  (warnings eval-outcome-warnings)
  (module-name eval-outcome-module-name)
  (elapsed-ns eval-outcome-elapsed-ns))

(define-record-type <eval-error>
  (%make-eval-error kind exception message frames stdout stderr warnings
                    elapsed-ns)
  eval-error?
  (kind eval-error-kind)
  (exception eval-error-exception)
  (message eval-error-message)
  (frames eval-error-frames)
  (stdout eval-error-stdout)
  (stderr eval-error-stderr)
  (warnings eval-error-warnings)
  (elapsed-ns eval-error-elapsed-ns))

(define-record-type <eval-handle>
  (%make-eval-handle id image module-name filename line started-ns
                     cancel-box cancel-cond coop-used-box done-box done-cond
                     detach-box)
  eval-handle?
  (id eval-handle-id)
  (image eval-handle-image)
  (module-name eval-handle-module-name)
  (filename eval-handle-filename)
  (line eval-handle-line)
  (started-ns eval-handle-started-ns)
  (cancel-box eval-handle-cancel-box)
  (cancel-cond eval-handle-cancel-cond)
  (coop-used-box eval-handle-coop-used-box)
  (done-box eval-handle-done-box)
  (done-cond eval-handle-done-cond)
  (detach-box eval-handle-detach-box))

(define-record-type <reload-report>
  (%make-reload-report module-name path forms-count previous-exports
                       current-exports added-exports removed-exports
                       warnings elapsed-ns reloaded-ns)
  reload-report?
  (module-name reload-report-module-name)
  (path reload-report-path)
  (forms-count reload-report-forms-count)
  (previous-exports reload-report-previous-exports)
  (current-exports reload-report-current-exports)
  (added-exports reload-report-added-exports)
  (removed-exports reload-report-removed-exports)
  (warnings reload-report-warnings)
  (elapsed-ns reload-report-elapsed-ns)
  (reloaded-ns reload-report-reloaded-ns))

;;; --- Validation helpers ---

(define (exact-nonneg-int? x)
  (and (integer? x) (exact? x) (>= x 0)))

(define (exact-pos-int? x)
  (and (integer? x) (exact? x) (> x 0)))

(define (image-valid-module-segment? sym)
  (and (symbol? sym)
       (let ((s (symbol->string sym)))
         (and (> (string-length s) 0)
              (not (string=? s "."))
              (not (string=? s ".."))
              (not (string-index s #\/))
              (not (string-index s #\nul))))))

(define (module-name-list? x)
  (and (list? x)
       (not (null? x))
       (every symbol? x)))

(define (assert-live-image who img)
  (unless (live-image? img)
    (raise-assertion-error who (format #f "expected live-image, got ~s" img))))

(define (assert-eval-handle who handle)
  (unless (eval-handle? handle)
    (raise-assertion-error who (format #f "expected eval-handle, got ~s" handle))))

(define (assert-image-nul-free-string who label val)
  (unless (string? val)
    (raise-assertion-error who (format #f "~a must be a string, got ~s" label val)))
  (when (string-index val #\nul)
    (raise-assertion-error who (format #f "~a contains NUL character" label))))

(define (assert-module-spec who mod)
  (unless (or (not mod)
              (module? mod)
              (and (module-name-list? mod)
                   (every image-valid-module-segment? mod)))
    (raise-assertion-error
     who
     (format #f "module must be #f, a module, or a non-empty list of valid module name symbols, got ~a"
             (safe-value-repr mod)))))

(define (assert-warnings-spec who warns)
  (unless (and (list? warns) (every symbol? warns))
    (raise-assertion-error
     who
     (format #f "warnings must be a list of symbols, got ~s" warns))))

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

;;; --- Live image lifecycle ---

(define* (make-live-image #:key (object-limit 4096) (debugger-hook #f))
  (unless (exact-pos-int? object-limit)
    (raise-assertion-error
     'make-live-image
     (format #f "object-limit must be a positive exact integer, got ~s" object-limit)))
  (unless (or (not debugger-hook) (procedure? debugger-hook))
    (raise-assertion-error
     'make-live-image
     (format #f "debugger-hook must be #f or a procedure, got ~s" debugger-hook)))
  (%make-live-image (monotonic-ns)
                    (make-mutex)
                    (make-hash-table 16)
                    (make-condition-variable)
                    (make-atomic-box 0)
                    (make-atomic-box 0)
                    object-limit
                    (make-hash-table (min 128 object-limit))
                    '()
                    '()
                    0
                    (make-hash-table 16)
                    (make-hash-table 16)
                    (make-atomic-box debugger-hook)))

(define (live-image-uptime-ns img)
  (assert-live-image 'live-image-uptime-ns img)
  (max 0 (- (monotonic-ns) (live-image-boot-ns img))))

(define (live-image-debugger-hook img)
  (assert-live-image 'live-image-debugger-hook img)
  (atomic-box-ref (live-image-debugger-hook-box img)))

(define (set-live-image-debugger-hook! img hook)
  (assert-live-image 'set-live-image-debugger-hook! img)
  (unless (or (not hook) (procedure? hook))
    (raise-assertion-error
     'set-live-image-debugger-hook!
     (format #f "debugger-hook must be #f or a procedure, got ~s" hook)))
  (atomic-box-set! (live-image-debugger-hook-box img) hook))

(define (live-image-reloads img)
  (assert-live-image 'live-image-reloads img)
  (with-mutex (live-image-lock img)
    (hash-map->list (lambda (k v) (cons k v))
                    (live-image-reloads-table img))))

;;; --- Safe value classification, cycle-safe repr & bounded FIFO object table ---

(define (value-type-tag val)
  (cond
   ((unspecified? val) 'unspecified)
   ((eof-object? val) 'eof)
   ((boolean? val) 'boolean)
   ((null? val) 'null)
   ((pair? val) 'pair)
   ((number? val) 'number)
   ((char? val) 'char)
   ((string? val) 'string)
   ((symbol? val) 'symbol)
   ((keyword? val) 'keyword)
   ((vector? val) 'vector)
   ((bytevector? val) 'bytevector)
   ((hash-table? val) 'hash-table)
   ((procedure? val) 'procedure)
   ((macro? val) 'macro)
   ((module? val) 'module)
   ((port? val) 'port)
   ((record-type? val) 'record-type)
   ((false-if-exception (exception? val)) 'exception)
   ((record? val)
    (let ((rtd (false-if-exception (record-type-descriptor val))))
      (if (and rtd (record-type? rtd))
          (or (false-if-exception (record-type-name rtd)) 'record)
          'record)))
   (else 'other)))

(define (image-huge-number-repr val)
  (cond
   ((and (integer? val) (exact? val))
    (let ((bits (integer-length val)))
      (and (> bits %image-max-exact-int-bits)
           (format #f "#<bignum ~a-bit>" bits))))
   ((and (rational? val) (exact? val))
    (and (or (> (integer-length (numerator val)) %image-max-exact-int-bits)
             (> (integer-length (denominator val)) %image-max-exact-int-bits))
         "#<big-rational>"))
   ((and (complex? val) (not (real? val)))
    (and (or (image-huge-number-repr (real-part val))
             (image-huge-number-repr (imag-part val)))
         "#<big-complex>"))
   (else #f)))

(define (image-scrub-for-repr val depth)
  (cond
   ((image-huge-number-repr val) => identity)
   ((<= depth 0) val)
   ((pair? val)
    (let loop ((xs val) (k 32) (acc '()))
      (cond
       ((null? xs) (reverse acc))
       ((<= k 0) (append (reverse acc) '(...)))
       ((pair? xs)
        (loop (cdr xs) (- k 1) (cons (image-scrub-for-repr (car xs) (- depth 1)) acc)))
       (else
        (let ((tail (image-scrub-for-repr xs (- depth 1))))
          (let build ((rev acc) (res tail))
            (if (null? rev) res (build (cdr rev) (cons (car rev) res)))))))))
   ((vector? val)
    (let* ((len (vector-length val))
           (take (min len 32))
           (out (make-vector (if (> len 32) 33 take))))
      (do ((i 0 (+ i 1))) ((>= i take))
        (vector-set! out i (image-scrub-for-repr (vector-ref val i) (- depth 1))))
      (when (> len 32)
        (vector-set! out 32 '...))
      out))
   (else val)))

(define (safe-value-repr val)
  (or (image-huge-number-repr val)
      (let ((p (open-output-string))
            (scrubbed (image-scrub-for-repr val 8)))
        (with-exception-handler
          (lambda (_ex)
            (false-if-exception (close-port p))
            "#<unprintable>")
          (lambda ()
            (truncated-print scrubbed p #:width %max-repr-width)
            (let ((s (get-output-string p)))
              (close-port p)
              s))
          #:unwind? #t))))

(define (make-unspecified-ref)
  (%make-object-ref #f 'unspecified "#<unspecified>"))

(define (image-register-object! img val)
  (assert-live-image 'image-register-object! img)
  (let* ((id (atomic-next-id! (live-image-next-obj-id img)))
         (ref (%make-object-ref id (value-type-tag val) (safe-value-repr val)))
         (limit (live-image-object-limit img)))
    (with-mutex (live-image-lock img)
      (let ((tbl (live-image-objects img)))
        (hashv-set! tbl id (cons val ref))
        (set-live-image-order-tail! img (cons id (live-image-order-tail img)))
        (let ((cnt (+ (live-image-object-count img) 1)))
          (set-live-image-object-count! img cnt)
          (let evict ((c cnt))
            (when (> c limit)
              (when (null? (live-image-order-head img))
                (set-live-image-order-head! img (reverse (live-image-order-tail img)))
                (set-live-image-order-tail! img '()))
              (let ((head (live-image-order-head img)))
                (when (pair? head)
                  (hashv-remove! tbl (car head))
                  (set-live-image-order-head! img (cdr head))
                  (set-live-image-object-count! img (- c 1))
                  (evict (- c 1)))))))))
    ref))

(define (image-object-ref img id)
  (assert-live-image 'image-object-ref img)
  (unless (exact-pos-int? id)
    (raise-assertion-error
     'image-object-ref
     (format #f "object id must be a positive exact integer, got ~s" id)))
  (let ((hit (with-mutex (live-image-lock img)
               (hashv-ref (live-image-objects img) id %not-found))))
    (if (eq? hit %not-found)
        (err (make-kernel-error 'image-object-ref
                                GM_ENOENT
                                (format #f "object $~a not found or evicted" id)))
        (ok (car hit)))))

(define* (image-recent-objects img #:optional (limit 20))
  (assert-live-image 'image-recent-objects img)
  (unless (exact-nonneg-int? limit)
    (raise-assertion-error
     'image-recent-objects
     (format #f "limit must be a non-negative exact integer, got ~s" limit)))
  (if (= limit 0)
      '()
      (with-mutex (live-image-lock img)
        (let ((tbl (live-image-objects img))
              (ordered (append (live-image-order-tail img)
                               (reverse (live-image-order-head img)))))
          (let loop ((rest ordered) (n 0) (acc '()))
            (if (or (null? rest) (>= n limit))
                (reverse acc)
                (let ((entry (hashv-ref tbl (car rest) %not-found)))
                  (if (eq? entry %not-found)
                      (loop (cdr rest) n acc)
                      (loop (cdr rest) (+ n 1) (cons (cdr entry) acc))))))))))

;;; --- Exception formatting & prompt-narrowed stack capture ---

(define (image-truncate-str s limit)
  (if (<= (string-length s) limit)
      s
      (string-append (substring s 0 limit) "...")))

(define (image-take-at-most xs n)
  (let loop ((rest xs) (k n) (acc '()))
    (if (or (<= k 0) (not (pair? rest)))
        (reverse acc)
        (loop (cdr rest) (- k 1) (cons (car rest) acc)))))

(define (image-sanitize-origin origin)
  (cond
   ((not origin) #f)
   ((symbol? origin) (image-truncate-str (symbol->string origin) %image-max-origin-chars))
   ((string? origin) (image-truncate-str origin %image-max-origin-chars))
   (else (image-truncate-str (safe-value-repr origin) %image-max-origin-chars))))

(define (image-sanitize-irritant val)
  (cond
   ((image-huge-number-repr val) => identity)
   ((or (number? val) (boolean? val) (null? val) (char? val))
    val)
   ((symbol? val)
    (let ((s (symbol->string val)))
      (if (<= (string-length s) %image-max-irritant-chars)
          val
          (image-truncate-str s %image-max-irritant-chars))))
   ((string? val)
    (image-truncate-str val %image-max-irritant-chars))
   (else (safe-value-repr val))))

(define (format-guile-exception ex)
  (let* ((origin (and (exception-with-origin? ex)
                      (image-sanitize-origin (exception-origin ex))))
         (body
          (cond
           ((exception-with-message? ex)
            (let* ((raw-msg (exception-message ex))
                   (safe-msg (if (string? raw-msg)
                                 (image-truncate-str raw-msg %image-max-error-msg-chars)
                                 (safe-value-repr raw-msg))))
              (if (and (string? raw-msg) (exception-with-irritants? ex))
                  (let ((irrs (exception-irritants ex)))
                    (if (pair? irrs)
                        (let ((safe-irrs (map image-sanitize-irritant
                                              (image-take-at-most irrs %image-max-error-irritants))))
                          (or (false-if-exception (apply format #f safe-msg safe-irrs))
                              safe-msg))
                        (if (null? irrs)
                            (or (false-if-exception (format #f safe-msg))
                                safe-msg)
                            safe-msg)))
                  safe-msg)))
           (else (safe-value-repr ex))))
         (full (if origin
                   (format #f "In procedure ~a: ~a" origin body)
                   body)))
    (image-truncate-str full %image-max-error-msg-chars)))

(define (format-eval-error e)
  (unless (eval-error? e)
    (raise-assertion-error 'format-eval-error
                           (format #f "expected eval-error, got ~s" e)))
  (format #f "~a: ~a" (eval-error-kind e) (eval-error-message e)))

(define (extract-source-loc src)
  ;; Handles both Guile source tuples (offset file line . col) and #(file line col).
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

(define (image-frame-filename? filename)
  (and (string? filename)
       (string-suffix? "guixmacs/image.scm" filename)))

(define (internal-handler-frame? proc-name filename)
  (or (memq proc-name '(raise-exception with-exception-handler scm-error throw))
      (image-frame-filename? filename)))

(define (capture-frame-bindings img fr budget)
  ;; Returns (values bindings-alist remaining-budget).
  (let ((raw-bindings (or (false-if-exception (frame-bindings fr)) '())))
    (let loop ((rest raw-bindings) (n 0) (rem budget) (acc '()))
      (if (or (null? rest) (>= n %max-captured-bindings))
          (values (reverse acc) rem)
          (let* ((b (car rest))
                 (bname (false-if-exception (binding-name b))))
            (if (symbol? bname)
                (let ((val (with-exception-handler
                             (lambda (_ex) %not-found)
                             (lambda () (binding-ref b))
                             #:unwind? #t)))
                  (cond
                   ((eq? val %not-found)
                    (loop (cdr rest) (+ n 1) rem
                          (cons (cons bname (%make-object-ref #f 'unreadable "#<unreadable>")) acc)))
                   ((> rem 0)
                    (loop (cdr rest) (+ n 1) (- rem 1)
                          (cons (cons bname (image-register-object! img val)) acc)))
                   (else
                    (loop (cdr rest) (+ n 1) 0
                          (cons (cons bname (%make-object-ref #f (value-type-tag val) (safe-value-repr val)))
                                acc)))))
                (loop (cdr rest) n rem acc)))))))

(define (capture-stack-frames img escape-tag)
  (let ((st (or (false-if-exception (make-stack #t 1 escape-tag))
                (false-if-exception (make-stack #t 1)))))
    (if (not st)
        '()
        (let ((total (stack-length st)))
          (let loop ((i 0) (skipping? #t) (idx 0) (rem %image-max-error-bindings-total) (acc '()))
            (if (or (>= i total) (>= idx %max-captured-frames))
                (reverse acc)
                (let* ((fr (stack-ref st i))
                       (pname (false-if-exception (frame-procedure-name fr)))
                       (src (false-if-exception (frame-source fr))))
                  (call-with-values (lambda () (extract-source-loc src))
                    (lambda (file line col)
                      (cond
                       ((and skipping? (internal-handler-frame? pname file))
                        (loop (+ i 1) #t idx rem acc))
                       ((and (not skipping?) (image-frame-filename? file))
                        ;; Reached bottom boundary inside guixmacs/image.scm: stop walking.
                        (reverse acc))
                       (else
                        (call-with-values (lambda () (capture-frame-bindings img fr rem))
                          (lambda (bindings next-rem)
                            (loop (+ i 1)
                                  #f
                                  (+ idx 1)
                                  next-rem
                                  (cons (%make-stack-frame idx pname file line col bindings)
                                        acc)))))))))))))))

;;; --- Bounded forwarding output capture ports ---

(define (image-char-utf8-bytes ch)
  (let ((cp (char->integer ch)))
    (cond
     ((< cp #x80) 1)
     ((< cp #x800) 2)
     ((< cp #x10000) 3)
     (else 4))))

(define (image-join-rev-chunks rev-chunks)
  ;; Single-pass O(N) concatenation from reversed chunk list with O(1) VM stack depth.
  (let loop ((xs rev-chunks) (total 0))
    (if (pair? xs)
        (loop (cdr xs) (+ total (string-length (car xs))))
        (if (= total 0)
            ""
            (let ((out (make-string total)))
              (let fill ((ys rev-chunks) (pos total))
                (if (null? ys)
                    out
                    (let* ((s (car ys))
                           (len (string-length s))
                           (start (- pos len)))
                      (string-copy! out start s 0 len)
                      (fill (cdr ys) start)))))))))

(define (image-make-capture-port label outer-port max-bytes)
  (let ((active-box (make-atomic-box #t))
        (lock (make-mutex))
        (chunks '())
        (used 0)
        (truncated? #f))
    (let ((port
           (make-custom-textual-output-port
            label
            (lambda (str start count)
              (if (atomic-box-ref active-box)
                  (let ((forward?
                         (with-mutex lock
                           (if (not (atomic-box-ref active-box))
                               #t
                               (begin
                                 (if (and (not truncated?) (< used max-bytes))
                                     (let ((end (+ start count)))
                                       (let scan ((i start) (u used))
                                         (if (>= i end)
                                             (when (> i start)
                                               (set! chunks (cons (substring str start i) chunks))
                                               (set! used u))
                                             (let ((cb (image-char-utf8-bytes (string-ref str i))))
                                               (if (<= (+ u cb) max-bytes)
                                                   (scan (+ i 1) (+ u cb))
                                                   (begin
                                                     (when (> i start)
                                                       (set! chunks (cons (substring str start i) chunks))
                                                       (set! used u))
                                                     (set! truncated? #t)))))))
                                     (set! truncated? #t))
                                 #f)))))
                    (when forward?
                      (false-if-exception (put-string outer-port str start count))))
                  (false-if-exception (put-string outer-port str start count)))
              count)
            #f #f #f)))
      (define (get-text!)
        (false-if-exception (force-output port))
        (with-mutex lock
          (let ((base (image-join-rev-chunks chunks)))
            (if truncated?
                (string-append base %image-truncation-notice)
                base))))
      (define (detach!)
        (atomic-box-set! active-box #f)
        (with-mutex lock
          (set! chunks '())
          (set! used 0)))
      (define (deactivate!)
        (false-if-exception (force-output port))
        (detach!))
      (values port get-text! deactivate! detach!))))

;;; --- Synchronous Fibers-safe eval & live eval region ---

(define (resolve-target-module mod)
  (cond
   ((not mod) (resolve-module '(guile-user)))
   ((module? mod) mod)
   (else
    (let ((m (resolve-module mod)))
      (when (and (null? (module-uses m))
                 (not (equal? (module-name m) '(guile))))
        (module-use! m (resolve-interface '(guile))))
      m))))

(define (register-outcome-values! img vals)
  (cond
   ((and (pair? vals) (null? (cdr vals)) (unspecified? (car vals)))
    (list (make-unspecified-ref)))
   (else
    (map (lambda (v)
           (if (unspecified? v)
               (make-unspecified-ref)
               (image-register-object! img v)))
         vals))))

(define (phase->error-kind phase)
  (case phase
    ((read) 'read-error)
    ((compile) 'compile-error)
    (else 'runtime-error)))

(define* (image-eval-region img code
                            #:key
                            (module '(guile-user))
                            (filename "repl")
                            (line 0)
                            (col 0)
                            (capture-output? #t)
                            (max-output-bytes %image-default-max-output-bytes)
                            (warnings %default-warnings))
  (assert-live-image 'image-eval-region img)
  (unless (string? code)
    (raise-assertion-error
     'image-eval-region
     (format #f "code must be a string, got ~s" code)))
  (assert-module-spec 'image-eval-region module)
  (assert-image-nul-free-string 'image-eval-region 'filename filename)
  (unless (and (exact-nonneg-int? line) (<= line %image-max-i32))
    (raise-assertion-error
     'image-eval-region
     (format #f "line must be an exact integer in [0, ~a], got ~s" %image-max-i32 line)))
  (unless (and (exact-nonneg-int? col) (<= col %image-max-i32))
    (raise-assertion-error
     'image-eval-region
     (format #f "col must be an exact integer in [0, ~a], got ~s" %image-max-i32 col)))
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-eval-region
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (unless (exact-pos-int? max-output-bytes)
    (raise-assertion-error
     'image-eval-region
     (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
  (assert-warnings-spec 'image-eval-region warnings)

  (let* ((start-ns (monotonic-ns))
         (target-mod (resolve-target-module module))
         (in (open-input-string code))
         (orig-out (current-output-port))
         (orig-err (current-error-port))
         (orig-warn (current-warning-port))
         (escape-tag (make-prompt-tag 'gm-eval-escape))
         (phase 'read)
         (out-port #f) (get-out! (lambda () "")) (deact-out! (lambda () #f)) (detach-out! (lambda () #f))
         (err-port #f) (get-err! (lambda () "")) (deact-err! (lambda () #f)) (detach-err! (lambda () #f))
         (warn-port #f) (get-warn! (lambda () "")) (deact-warn! (lambda () #f)) (detach-warn! (lambda () #f)))
    (when capture-output?
      (call-with-values (lambda () (image-make-capture-port "gm-eval-out" orig-out max-output-bytes))
        (lambda (p g d dt) (set! out-port p) (set! get-out! g) (set! deact-out! d) (set! detach-out! dt)))
      (call-with-values (lambda () (image-make-capture-port "gm-eval-err" orig-err max-output-bytes))
        (lambda (p g d dt) (set! err-port p) (set! get-err! g) (set! deact-err! d) (set! detach-err! dt)))
      (call-with-values (lambda () (image-make-capture-port "gm-eval-warn" orig-warn max-output-bytes))
        (lambda (p g d dt) (set! warn-port p) (set! get-warn! g) (set! deact-warn! d) (set! detach-warn! dt))))
    (set-port-filename! in filename)
    (set-port-line! in line)
    (set-port-column! in col)

    (let ((cleaned? #f)
          (cbox (%image-eval-cleanup-box))
          (dbox (%image-eval-detach-box))
          (abort-check (%image-eval-abort-check))
          (eof-check (%image-eval-eof-cancel-check)))
      (define (detach-ports!)
        (detach-out!)
        (detach-err!)
        (detach-warn!))
      (define (cleanup-ports!)
        (unless cleaned?
          (set! cleaned? #t)
          (false-if-exception (close-port in))
          (deact-out!)
          (deact-err!)
          (deact-warn!)
          (when cbox
            (let pop ()
              (let ((cur (atomic-box-ref cbox)))
                (when (memq cleanup-ports! cur)
                  (unless (eq? (atomic-box-compare-and-swap! cbox cur (delq cleanup-ports! cur)) cur)
                    (pop))))))
          (when dbox
            (let pop ()
              (let ((cur (atomic-box-ref dbox)))
                (when (memq detach-ports! cur)
                  (unless (eq? (atomic-box-compare-and-swap! dbox cur (delq detach-ports! cur)) cur)
                    (pop))))))))

      (when cbox
        (let push ()
          (let ((cur (atomic-box-ref cbox)))
            (unless (eq? (atomic-box-compare-and-swap! cbox cur (cons cleanup-ports! cur)) cur)
              (push)))))
      (when dbox
        (let push ()
          (let ((cur (atomic-box-ref dbox)))
            (unless (eq? (atomic-box-compare-and-swap! dbox cur (cons detach-ports! cur)) cur)
              (push)))))

      (define (run-body)
        (call-with-prompt escape-tag
          (lambda ()
            (with-exception-handler
              (lambda (ex)
                (let* ((elapsed (max 0 (- (monotonic-ns) start-ns)))
                       (kind (phase->error-kind phase))
                       (msg (format-guile-exception ex))
                       (frames (if (eq? phase 'read)
                                   '()
                                   (capture-stack-frames img escape-tag)))
                       (hook (and (eq? kind 'runtime-error)
                                  (live-image-debugger-hook img))))
                  (when hook
                    (false-if-exception
                     (parameterize ((current-output-port orig-out)
                                    (current-error-port orig-err)
                                    (current-warning-port orig-warn))
                       (hook img ex frames))))
                  (abort-to-prompt
                   escape-tag
                   (err (%make-eval-error kind
                                          ex
                                          msg
                                          frames
                                          (get-out!)
                                          (get-err!)
                                          (get-warn!)
                                          elapsed)))))
              (lambda ()
                (let loop ((last-vals (list *unspecified*)) (count 0))
                  (when abort-check (abort-check))
                  (set! phase 'read)
                  (let ((stx (read-syntax in)))
                    (if (eof-object? stx)
                        (begin
                          (when eof-check (eof-check))
                          (let* ((elapsed (max 0 (- (monotonic-ns) start-ns)))
                                 (refs (register-outcome-values! img last-vals)))
                            (ok (%make-eval-outcome last-vals
                                                    refs
                                                    count
                                                    (get-out!)
                                                    (get-err!)
                                                    (get-warn!)
                                                    (module-name (current-module))
                                                    elapsed))))
                        (begin
                          (set! phase 'compile)
                          (let* ((bv (compile stx
                                              #:from 'scheme
                                              #:to 'bytecode
                                              #:env (current-module)
                                              #:opts (list #:warnings warnings)))
                                 (thunk (load-thunk-from-memory bv)))
                            (when abort-check (abort-check))
                            (set! phase 'runtime)
                            (call-with-values thunk
                              (lambda vals
                                (loop vals (+ count 1))))))))))
              #:unwind? #f))
          (lambda (_k err-res) err-res)))

      (let ((res
             (with-exception-handler
               (lambda (ex)
                 (cleanup-ports!)
                 (raise-exception ex))
               (lambda ()
                 (save-module-excursion
                  (lambda ()
                    (set-current-module target-mod)
                    (if capture-output?
                        (parameterize ((current-output-port out-port)
                                       (current-error-port err-port)
                                       (current-warning-port warn-port))
                          (run-body))
                        (run-body)))))
               #:unwind? #t)))
        (cleanup-ports!)
        res))))

(define* (image-eval-string img code
                            #:key
                            (module '(guile-user))
                            (filename "repl")
                            (line 0)
                            (col 0)
                            (capture-output? #t)
                            (max-output-bytes %image-default-max-output-bytes)
                            (warnings %default-warnings))
  (image-eval-region img code
                     #:module module
                     #:filename filename
                     #:line line
                     #:col col
                     #:capture-output? capture-output?
                     #:max-output-bytes max-output-bytes
                     #:warnings warnings))

;;; --- Concurrent & interruptible async eval ---

(define (make-interrupted-error started-ns)
  (err (%make-eval-error 'interrupted
                         #f
                         "evaluation interrupted"
                         '()
                         ""
                         ""
                         ""
                         (max 0 (- (monotonic-ns) started-ns)))))

(define (eval-result-interrupted? res)
  (and (err? res)
       (let ((e (err-error res)))
         (and (eval-error? e)
              (eq? (eval-error-kind e) 'interrupted)))))

(define (eval-handle-remove-active! handle)
  (let ((img (eval-handle-image handle))
        (id (eval-handle-id handle)))
    (with-mutex (live-image-lock img)
      (hashv-remove! (live-image-active-evals-table img) id))))

(define (eval-handle-detach-ports! handle)
  (let ((fns (atomic-box-swap! (eval-handle-detach-box handle) '())))
    (for-each (lambda (fn) (false-if-exception (fn))) fns)))

(define (eval-handle-done? handle)
  (assert-eval-handle 'eval-handle-done? handle)
  (not (eq? (atomic-box-ref (eval-handle-done-box handle)) #f)))

(define (eval-handle-interrupted? handle)
  (assert-eval-handle 'eval-handle-interrupted? handle)
  (let ((done (atomic-box-ref (eval-handle-done-box handle))))
    (if done
        (eval-result-interrupted? done)
        (and (atomic-box-ref (eval-handle-cancel-box handle)) #t))))

(define (eval-handle-seal-interrupted! handle)
  (let* ((done-box (eval-handle-done-box handle))
         (existing (atomic-box-ref done-box)))
    (if existing
        (begin
          (signal-condition! (eval-handle-done-cond handle))
          existing)
        (let* ((ie (make-interrupted-error (eval-handle-started-ns handle)))
               (prev (atomic-box-compare-and-swap! done-box #f ie)))
          (signal-condition! (eval-handle-done-cond handle))
          (or prev ie)))))

(define (eval-handle-interrupt! handle)
  (assert-eval-handle 'eval-handle-interrupt! handle)
  (let ((existing (atomic-box-ref (eval-handle-done-box handle))))
    (if (and existing (not (eval-result-interrupted? existing)))
        #t
        (begin
          (atomic-box-compare-and-swap! (eval-handle-cancel-box handle)
                                        #f (monotonic-ns))
          (let ((final (eval-handle-seal-interrupted! handle)))
            (when (eval-result-interrupted? final)
              (eval-handle-remove-active! handle)
              (eval-handle-detach-ports! handle)
              (signal-condition! (eval-handle-cancel-cond handle))))
          #t))))

(define (eval-handle-operation handle)
  (assert-eval-handle 'eval-handle-operation handle)
  (let ((done-box (eval-handle-done-box handle))
        (done-cond (eval-handle-done-cond handle)))
    (wrap-operation (wait-operation done-cond)
                    (lambda () (atomic-box-ref done-box)))))

(define (eval-handle-await handle)
  (assert-eval-handle 'eval-handle-await handle)
  (require-fibers-scheduler 'eval-handle-await)
  (let ((done (atomic-box-ref (eval-handle-done-box handle))))
    (if done
        done
        (perform-operation (eval-handle-operation handle)))))

(define (image-active-evals img)
  (assert-live-image 'image-active-evals img)
  (with-mutex (live-image-lock img)
    (hash-map->list (lambda (_k v) v)
                    (live-image-active-evals-table img))))

(define (image-lookup-eval img id)
  (assert-live-image 'image-lookup-eval img)
  (unless (exact-pos-int? id)
    (raise-assertion-error
     'image-lookup-eval
     (format #f "eval id must be a positive exact integer, got ~s" id)))
  (with-mutex (live-image-lock img)
    (hashv-ref (live-image-active-evals-table img) id #f)))

(define* (image-eval-async img code
                           #:key
                           (module '(guile-user))
                           (filename "repl")
                           (line 0)
                           (col 0)
                           (capture-output? #t)
                           (max-output-bytes %image-default-max-output-bytes)
                           (warnings %default-warnings))
  (assert-live-image 'image-eval-async img)
  (unless (string? code)
    (raise-assertion-error
     'image-eval-async
     (format #f "code must be a string, got ~s" code)))
  (assert-module-spec 'image-eval-async module)
  (assert-image-nul-free-string 'image-eval-async 'filename filename)
  (unless (and (exact-nonneg-int? line) (<= line %image-max-i32))
    (raise-assertion-error
     'image-eval-async
     (format #f "line must be an exact integer in [0, ~a], got ~s" %image-max-i32 line)))
  (unless (and (exact-nonneg-int? col) (<= col %image-max-i32))
    (raise-assertion-error
     'image-eval-async
     (format #f "col must be an exact integer in [0, ~a], got ~s" %image-max-i32 col)))
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-eval-async
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (unless (exact-pos-int? max-output-bytes)
    (raise-assertion-error
     'image-eval-async
     (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
  (assert-warnings-spec 'image-eval-async warnings)
  (require-fibers-scheduler 'image-eval-async)

  (let* ((id (atomic-next-id! (live-image-next-eval-id img)))
         (target-mod (resolve-target-module module))
         (mod-name (module-name target-mod))
         (started-ns (monotonic-ns))
         (cancel-box (make-atomic-box #f))
         (cancel-cond (make-condition))
         (coop-used-box (make-atomic-box #f))
         (done-box (make-atomic-box #f))
         (done-cond (make-condition))
         (detach-box (make-atomic-box '()))
         (handle (%make-eval-handle id img mod-name filename line started-ns
                                    cancel-box cancel-cond coop-used-box done-box done-cond
                                    detach-box)))
    (with-mutex (live-image-lock img)
      (hashv-set! (live-image-active-evals-table img) id handle))
    (spawn-fiber
     (lambda ()
       (let ((cleanup-box (make-atomic-box '())))
         (define (run-cleanup!)
           (let ((fns (atomic-box-swap! cleanup-box '())))
             (for-each (lambda (fn) (false-if-exception (fn))) fns)))
         (define (finish! res)
           (run-cleanup!)
           (atomic-box-set! detach-box '())
           (with-mutex (live-image-lock img)
             (hashv-remove! (live-image-active-evals-table img) id))
           (atomic-box-compare-and-swap! done-box #f res)
           (signal-condition! done-cond))
         (let ((res
                (with-exception-handler
                  (lambda (ex)
                    (err (%make-eval-error 'runtime-error
                                           ex
                                           (format-guile-exception ex)
                                           '()
                                           ""
                                           ""
                                           ""
                                           (max 0 (- (monotonic-ns) started-ns)))))
                  (lambda ()
                    (if (atomic-box-ref cancel-box)
                        (make-interrupted-error started-ns)
                        (let ((cancel-tag (make-prompt-tag 'gm-eval-cancel)))
                          (define (check-cancel-abort!)
                            (let ((cns (atomic-box-ref cancel-box)))
                              (when (and cns
                                         (or (not (atomic-box-ref coop-used-box))
                                             (>= (- (monotonic-ns) cns)
                                                 %cancel-preempt-grace-ns)))
                                (abort-to-prompt cancel-tag 'interrupted))))
                          (define (check-eof-cancel!)
                            (when (atomic-box-ref cancel-box)
                              (abort-to-prompt cancel-tag 'interrupted)))
                          (parameterize ((%image-cancel-cell
                                          (cons (wait-operation cancel-cond) coop-used-box))
                                         (%image-eval-cleanup-box cleanup-box)
                                         (%image-eval-detach-box detach-box)
                                         (%image-eval-abort-check check-cancel-abort!)
                                         (%image-eval-eof-cancel-check check-eof-cancel!))
                            (call-with-prompt cancel-tag
                              (lambda ()
                                (dynamic-wind
                                  check-cancel-abort!
                                  (lambda ()
                                    (image-eval-region img code
                                                       #:module target-mod
                                                       #:filename filename
                                                       #:line line
                                                       #:col col
                                                       #:capture-output? capture-output?
                                                       #:max-output-bytes max-output-bytes
                                                       #:warnings warnings))
                                  (lambda () #f)))
                              (lambda (_k _reason)
                                (run-cleanup!)
                                (make-interrupted-error started-ns)))))))
                  #:unwind? #t)))
           (finish! res)))))
    handle))

;;; --- File loading, file-region slicing & live module hot-reload ---

(define (read-utf8-source-file who path pool)
  (let ((ospath (cond
                 ((os-path? path) path)
                 ((string? path)
                  (when (string-index path #\nul)
                    (raise-assertion-error who "path string contains NUL character"))
                  (string->os-path path))
                 (else
                  (raise-assertion-error
                   who
                   (format #f "expected os-path or string, got ~s" path))))))
    (when (and pool (not (io-pool? pool)))
      (raise-assertion-error
       who
       (format #f "pool must be #f or an io-pool, got ~s" pool)))
    (let ((bytes-res
           (if pool
               (io-read-file pool ospath)
               (let ((str-res (os-path->string ospath)))
                 (if (err? str-res)
                     (err (make-kernel-error who
                                             GM_EINVAL
                                             "non-UTF-8 path requires #:pool for raw OS read"))
                     (let ((str-path (ok-value str-res)))
                       (catch 'system-error
                         (lambda ()
                           (let ((st (stat str-path)))
                             (cond
                              ((not (eq? (stat:type st) 'regular))
                               (err (make-kernel-error
                                     who GM_EINVAL
                                     (format #f "refusing to read non-regular file (type=~a)"
                                             (stat:type st)))))
                              ((> (stat:size st) %image-max-source-file-bytes)
                               (err (make-kernel-error
                                     who GM_EFBIG
                                     (format #f "source file size ~a exceeds ~a-byte limit"
                                             (stat:size st) %image-max-source-file-bytes))))
                              (else
                               (let ((p (open-file str-path "rb")))
                                 (let ((bv
                                        (with-exception-handler
                                          (lambda (ex)
                                            (false-if-exception (close-port p))
                                            (raise-exception ex))
                                          (lambda ()
                                            (let ((raw (get-bytevector-all p)))
                                              (if (eof-object? raw)
                                                  (make-bytevector 0)
                                                  raw)))
                                          #:unwind? #t)))
                                   (false-if-exception (close-port p))
                                   (ok bv)))))))
                         (lambda args
                           (err (errno->kernel-error who (system-error-errno args)))))))))))
      (result-and-then bytes-res
                       (lambda (bv)
                         (result-map (lambda (text) (cons ospath text))
                                     (utf8->string-strict bv)))))))

(define (slice-file-lines text start-line end-line)
  ;; 1-based inclusive line slice preserving exact newlines.
  (let ((len (string-length text)))
    (if (= len 0)
        (err (make-kernel-error 'image-eval-file-region
                                GM_EINVAL
                                (format #f "start-line ~a exceeds empty file" start-line)))
        (let loop ((pos 0) (line-no 1) (slice-start #f))
          (cond
           ((>= pos len)
            (if slice-start
                (ok (substring text slice-start len))
                (err (make-kernel-error
                      'image-eval-file-region
                      GM_EINVAL
                      (format #f "start-line ~a exceeds file line count ~a"
                              start-line (- line-no 1))))))
           (else
            (let* ((next-nl (string-index text #\newline pos))
                   (line-end (if next-nl (+ next-nl 1) len))
                   (new-start (if (= line-no start-line) pos slice-start)))
              (if (= line-no end-line)
                  (ok (substring text new-start line-end))
                  (loop line-end (+ line-no 1) new-start)))))))))

(define* (image-load-file img path
                          #:key
                          (module #f)
                          (capture-output? #t)
                          (max-output-bytes %image-default-max-output-bytes)
                          (pool #f)
                          (warnings %default-warnings))
  (assert-live-image 'image-load-file img)
  (assert-module-spec 'image-load-file module)
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-load-file
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (unless (exact-pos-int? max-output-bytes)
    (raise-assertion-error
     'image-load-file
     (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
  (assert-warnings-spec 'image-load-file warnings)
  (result-and-then
   (read-utf8-source-file 'image-load-file path pool)
   (lambda (pair)
     (let ((ospath (car pair))
           (text (cdr pair))
           (target (or module (make-fresh-user-module))))
       (image-eval-region img text
                          #:module target
                          #:filename (os-path->display-string ospath)
                          #:line 0
                          #:col 0
                          #:capture-output? capture-output?
                          #:max-output-bytes max-output-bytes
                          #:warnings warnings)))))

(define* (image-eval-file-region img path start-line end-line
                                 #:key
                                 (module #f)
                                 (capture-output? #t)
                                 (max-output-bytes %image-default-max-output-bytes)
                                 (pool #f)
                                 (warnings %default-warnings))
  (assert-live-image 'image-eval-file-region img)
  (unless (exact-pos-int? start-line)
    (raise-assertion-error
     'image-eval-file-region
     (format #f "start-line must be a positive exact integer, got ~s" start-line)))
  (unless (and (exact-pos-int? end-line) (>= end-line start-line))
    (raise-assertion-error
     'image-eval-file-region
     (format #f "end-line must be an exact integer >= start-line (~a), got ~s"
             start-line end-line)))
  (assert-module-spec 'image-eval-file-region module)
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-eval-file-region
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (unless (exact-pos-int? max-output-bytes)
    (raise-assertion-error
     'image-eval-file-region
     (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
  (assert-warnings-spec 'image-eval-file-region warnings)
  (result-and-then
   (read-utf8-source-file 'image-eval-file-region path pool)
   (lambda (pair)
     (let ((ospath (car pair))
           (text (cdr pair)))
       (result-and-then
        (slice-file-lines text start-line end-line)
        (lambda (region-text)
          (image-eval-region img region-text
                             #:module (or module '(guile-user))
                             #:filename (os-path->display-string ospath)
                             #:line (- start-line 1)
                             #:col 0
                             #:capture-output? capture-output?
                             #:max-output-bytes max-output-bytes
                             #:warnings warnings)))))))

(define (module-name->rel-path mod-name)
  (and (pair? mod-name)
       (every image-valid-module-segment? mod-name)
       (let loop ((rest mod-name) (acc ""))
         (if (null? rest)
             (string-append acc ".scm")
             (let ((seg (symbol->string (car rest))))
               (loop (cdr rest)
                     (if (string-null? acc)
                         seg
                         (string-append acc "/" seg))))))))

(define (image-box-push! box item)
  (when box
    (let push ()
      (let ((cur (atomic-box-ref box)))
        (unless (eq? (atomic-box-compare-and-swap! box cur (cons item cur)) cur)
          (push))))))

(define (image-box-remove! box item)
  (when box
    (let pop ()
      (let ((cur (atomic-box-ref box)))
        (when (memq item cur)
          (unless (eq? (atomic-box-compare-and-swap! box cur (delq item cur)) cur)
            (pop)))))))

(define (image-scan-reload-target text expected-mod-name)
  ;; Returns 'ok, 'mismatch, or 'read-error.
  ;; Requires at least one top-level (define-module <expected-mod-name> ...)
  ;; and zero conflicting top-level (define-module <other> ...).
  (let ((p (open-input-string text)))
    (with-exception-handler
      (lambda (_ex)
        (false-if-exception (close-port p))
        'read-error)
      (lambda ()
        (let loop ((matched? #f) (conflict? #f))
          (let ((form (read p)))
            (if (eof-object? form)
                (begin
                  (close-port p)
                  (if (and matched? (not conflict?)) 'ok 'mismatch))
                (if (and (pair? form)
                         (eq? (car form) 'define-module)
                         (pair? (cdr form)))
                    (if (equal? (cadr form) expected-mod-name)
                        (loop #t conflict?)
                        (loop matched? #t))
                    (loop matched? conflict?))))))
      #:unwind? #t)))

(define (module-export-names mod)
  (if (not mod)
      '()
      (let ((iface (module-public-interface mod)))
        (if (not iface)
            '()
            (sort (module-map (lambda (sym _var) sym) iface)
                  (lambda (a b)
                    (string<? (symbol->string a) (symbol->string b))))))))

(define (image-reconcile-staged-interface! mod orig-iface staging prev-exports)
  ;; Sync bindings and replacements from staging into orig-iface while preserving
  ;; eq? identity of both mod and orig-iface.
  (let ((new-pairs (module-map (lambda (s v) (cons s v)) staging)))
    (for-each (lambda (p)
                (module-add! orig-iface (car p) (cdr p)))
              new-pairs)
    (for-each (lambda (sym)
                (unless (assq sym new-pairs)
                  (module-remove! orig-iface sym)))
              prev-exports)
    (let ((dst-rep (module-replacements orig-iface))
          (src-rep (module-replacements staging)))
      (when (and (hash-table? dst-rep) (hash-table? src-rep))
        (hash-clear! dst-rep)
        (hash-for-each (lambda (k v) (hashq-set! dst-rep k v)) src-rep)))
    (set-module-public-interface! mod orig-iface)
    (module-modified orig-iface)))

(define (acquire-module-reload-gate! img mod-name)
  (let ((in-fibers? (and (current-scheduler) #t))
        (tbl (live-image-reload-active img))
        (lock (live-image-lock img))
        (cvar (live-image-reload-cvar img))
        (cbox (%image-eval-cleanup-box)))
    (let loop ()
      (let ((action #f)
            (acquired-entry #f))
        (with-mutex lock
          (let ((entry (hash-ref tbl mod-name #f)))
            (cond
             ((not entry)
              (let ((my-entry (cons (and in-fibers? (make-condition))
                                    (make-atomic-box #f))))
                (hash-set! tbl mod-name my-entry)
                (set! acquired-entry my-entry)
                (set! action 'acquired)))
             (in-fibers?
              (unless (car entry)
                (set-car! entry (make-condition)))
              (set! action (car entry)))
             (else
              (wait-condition-variable cvar lock)
              (set! action 'retry)))))
        (cond
         ((eq? action 'acquired)
          (let ((released-box (cdr acquired-entry)))
            (define (release!)
              (when (not (atomic-box-compare-and-swap! released-box #f #t))
                (let ((fcond #f))
                  (with-mutex lock
                    (let ((cur (hash-ref tbl mod-name #f)))
                      (when (eq? cur acquired-entry)
                        (set! fcond (car cur))
                        (hash-remove! tbl mod-name)))
                    (broadcast-condition-variable cvar))
                  (when fcond
                    (signal-condition! fcond)))
                (image-box-remove! cbox release!)))
            (image-box-push! cbox release!)
            release!))
         ((eq? action 'retry)
          (loop))
         (else
          (perform-operation (wait-operation action))
          (loop)))))))

(define* (image-reload-module! img mod-name
                               #:key
                               (capture-output? #t)
                               (max-output-bytes %image-default-max-output-bytes)
                               (pool #f)
                               (warnings %default-warnings))
  (assert-live-image 'image-reload-module! img)
  (unless (module-name-list? mod-name)
    (raise-assertion-error
     'image-reload-module!
     (format #f "mod-name must be a non-empty list of symbols, got ~s" mod-name)))
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-reload-module!
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (unless (exact-pos-int? max-output-bytes)
    (raise-assertion-error
     'image-reload-module!
     (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
  (assert-warnings-spec 'image-reload-module! warnings)

  (let ((rel (module-name->rel-path mod-name)))
    (if (not rel)
        (err (make-kernel-error 'image-reload-module!
                                GM_EINVAL
                                (format #f "invalid module name segment in ~a"
                                        (safe-value-repr mod-name))))
        (let ((found (search-path %load-path rel)))
          (if (not found)
              (err (make-kernel-error 'image-reload-module!
                                      GM_ENOENT
                                      (format #f "module source not found on %load-path: ~a" rel)))
              (let ((release-gate! (acquire-module-reload-gate! img mod-name)))
                (let ((res
                       (with-exception-handler
                         (lambda (ex)
                           (release-gate!)
                           (raise-exception ex))
                         (lambda ()
                           (let* ((start-ns (monotonic-ns))
                                  (prev-mod (resolve-module mod-name #f #:ensure #f))
                                  (orig-iface (and prev-mod (module-public-interface prev-mod)))
                                  (prev-exports (module-export-names prev-mod))
                                  (ospath (string->os-path found)))
                             (define (build-report outcome cur-mod)
                               (let* ((now-ns (monotonic-ns))
                                      (cur-exports (module-export-names cur-mod))
                                      (added (lset-difference eq? cur-exports prev-exports))
                                      (removed (lset-difference eq? prev-exports cur-exports))
                                      (report (%make-reload-report
                                               mod-name
                                               ospath
                                               (eval-outcome-forms-count outcome)
                                               prev-exports
                                               cur-exports
                                               added
                                               removed
                                               (eval-outcome-warnings outcome)
                                               (max 0 (- now-ns start-ns))
                                               now-ns)))
                                 (with-mutex (live-image-lock img)
                                   (hash-set! (live-image-reloads-table img) mod-name report))
                                 (ok report)))
                             (result-and-then
                              (read-utf8-source-file 'image-reload-module! ospath pool)
                              (lambda (pair)
                                (let* ((text (cdr pair))
                                       (scan (image-scan-reload-target text mod-name)))
                                  (cond
                                   ((eq? scan 'read-error)
                                    ;; Let image-eval-region report the structured read-error.
                                    (image-eval-region img text
                                                       #:module (make-fresh-user-module)
                                                       #:filename (os-path->display-string ospath)
                                                       #:line 0
                                                       #:col 0
                                                       #:capture-output? capture-output?
                                                       #:max-output-bytes max-output-bytes
                                                       #:warnings warnings))
                                   ((eq? scan 'mismatch)
                                    (err (make-kernel-error
                                          'image-reload-module!
                                          GM_EINVAL
                                          (format #f "file ~a does not declare (define-module ~s ...)"
                                                  rel mod-name))))
                                   ((and prev-mod orig-iface)
                                    (let ((staging (make-module))
                                          (cbox (%image-eval-cleanup-box))
                                          (restored? #f))
                                      (define (restore-orig-iface!)
                                        (unless restored?
                                          (set! restored? #t)
                                          (set-module-public-interface! prev-mod orig-iface)
                                          (image-box-remove! cbox restore-orig-iface!)))
                                      (set-module-name! staging (module-name orig-iface))
                                      (set-module-kind! staging 'interface)
                                      (image-box-push! cbox restore-orig-iface!)
                                      (set-module-public-interface! prev-mod staging)
                                      (let ((ev-res
                                             (with-exception-handler
                                               (lambda (ex)
                                                 (restore-orig-iface!)
                                                 (raise-exception ex))
                                               (lambda ()
                                                 (image-eval-region img text
                                                                    #:module (make-fresh-user-module)
                                                                    #:filename (os-path->display-string ospath)
                                                                    #:line 0
                                                                    #:col 0
                                                                    #:capture-output? capture-output?
                                                                    #:max-output-bytes max-output-bytes
                                                                    #:warnings warnings))
                                               #:unwind? #t)))
                                        (if (err? ev-res)
                                            (begin
                                              (restore-orig-iface!)
                                              ev-res)
                                            (let* ((outcome (ok-value ev-res))
                                                   (cur-mod (resolve-module mod-name #f #:ensure #f)))
                                              (if (or (not cur-mod)
                                                      (not (equal? (eval-outcome-module-name outcome) mod-name)))
                                                  (begin
                                                    (restore-orig-iface!)
                                                    (err (make-kernel-error
                                                          'image-reload-module!
                                                          GM_EINVAL
                                                          (format #f "file ~a switched current-module away from ~s"
                                                                  rel mod-name))))
                                                  (begin
                                                    (set! restored? #t)
                                                    (image-box-remove! cbox restore-orig-iface!)
                                                    (image-reconcile-staged-interface!
                                                     prev-mod orig-iface staging prev-exports)
                                                    (build-report outcome cur-mod))))))))
                                   (else
                                    (result-and-then
                                     (image-eval-region img text
                                                        #:module (make-fresh-user-module)
                                                        #:filename (os-path->display-string ospath)
                                                        #:line 0
                                                        #:col 0
                                                        #:capture-output? capture-output?
                                                        #:max-output-bytes max-output-bytes
                                                        #:warnings warnings)
                                     (lambda (outcome)
                                       (let ((cur-mod (resolve-module mod-name #f #:ensure #f)))
                                         (if (or (not cur-mod)
                                                 (not (equal? (eval-outcome-module-name outcome) mod-name)))
                                             (err (make-kernel-error
                                                   'image-reload-module!
                                                   GM_EINVAL
                                                   (format #f "file ~a switched current-module away from ~s"
                                                           rel mod-name)))
                                             (build-report outcome cur-mod))))))))))))
                         #:unwind? #t)))
                  (release-gate!)
                  res)))))))
