;;; guixmacs --- Transport-agnostic live Lisp image, eval/region & hot-reload
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs image)
  #:use-module ((srfi srfi-1) #:select (every lset-difference))
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 control)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module ((ice-9 textual-ports) #:select (make-custom-textual-output-port
                                                put-string))
  #:use-module ((guixmacs kernel raw) #:select (GM_ENOENT GM_EINVAL GM_EFBIG))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:use-module (guixmacs env)
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers scheduler) (current-scheduler)
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:autoload (fibers operations) (choice-operation
                                  wrap-operation
                                  perform-operation)
  #:autoload (guixmacs kernel pool) (io-pool? io-read-file io-stat io-stat-type io-stat-size)
  #:autoload (system base compile) (compile read-and-compile)
  #:autoload (system vm loader) (load-thunk-from-memory)
  #:autoload (system vm frame) (frame-bindings
                                binding-name
                                binding-slot
                                binding-index
                                binding-ref)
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
            object-ref->wire
            image-register-object!
            image-object-ref
            image-object-entry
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
            image-load-file-async
            image-eval-file-region
            image-eval-file-region-async
            image-reload-module!
            image-reload-module-async!))

;;; --- Constants & private sentinels ---

(define %not-found (list 'gm-image-not-found))
(define %max-captured-frames 64)
(define %max-captured-bindings 32)
(define %image-max-error-bindings-total 128)
(define %image-max-error-msg-chars 4096)
(define %image-max-error-irritants 64)
(define %image-max-irritant-chars 256)
(define %image-max-origin-chars 120)
(define %image-default-max-output-bytes 1048576)
(define %image-truncation-notice "\n...[output truncated]")
(define %image-max-source-file-bytes 16777216)
(define %image-max-i32 2147483647)
(define %cancel-preempt-grace-ns 25000000)
(define %default-warnings '(arity-mismatch unbound-variable))
(define %image-default-optimization-level 0)

(define-once %image-cancel-cell (make-parameter #f))
(define %image-eval-cleanup-box %eval-cleanup-box)
(define-once %image-eval-detach-box (make-parameter #f))
(define %image-eval-abort-check %eval-abort-check)
(define-once %image-eval-eof-cancel-check (make-parameter #f))

(define (current-eval-cancel-operation)
  (let ((cell (%image-cancel-cell)))
    (and cell
         (begin
           (atomic-box-set! (cdr cell) #t)
           (car cell)))))

;;; --- Record definitions ---

(define-hot-record-type <live-image>
  (%make-live-image boot-ns lock reload-active next-eval-id next-obj-id object-limit
                    objects order-head order-tail object-count
                    active-evals reloads debugger-hook-box)
  live-image?
  (boot-ns live-image-boot-ns)
  (lock live-image-lock)
  (reload-active live-image-reload-active)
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

(define-hot-record-type <object-ref>
  (%make-object-ref id type repr)
  object-ref?
  (id object-ref-id)
  (type object-ref-type)
  (repr object-ref-repr))

(define-hot-record-type <stack-frame>
  (%make-stack-frame index proc-name filename line col bindings)
  stack-frame?
  (index stack-frame-index)
  (proc-name stack-frame-proc-name)
  (filename stack-frame-filename)
  (line stack-frame-line)
  (col stack-frame-col)
  (bindings stack-frame-bindings))

(define-hot-record-type <eval-outcome>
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

(define-hot-record-type <eval-error>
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

(define-hot-record-type <eval-handle>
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

(define-hot-record-type <reload-report>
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

(define (assert-live-image who img)
  (unless (live-image? img)
    (raise-assertion-error who (format #f "expected live-image, got ~s" img))))

(define (assert-eval-handle who handle)
  (unless (eval-handle? handle)
    (raise-assertion-error who (format #f "expected eval-handle, got ~s" handle))))

(define (assert-module-spec who mod)
  (unless (or (not mod)
              (module? mod)
              (valid-module-name? mod))
    (raise-assertion-error
     who
     (format #f "module must be #f, a module, or a non-empty list of valid module name symbols, got ~a"
             (safe-value-repr mod)))))

(define (assert-warnings-spec who warns)
  (unless (and (list? warns) (every symbol? warns))
    (raise-assertion-error
     who
     (format #f "warnings must be a list of symbols, got ~s" warns))))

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
                    (make-nonblocking-lock)
                    (make-hash-table 16)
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
  (with-nonblocking-lock (live-image-lock img)
    (lambda ()
      (hash-map->list (lambda (k v) (cons k v))
                      (live-image-reloads-table img)))))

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

(define (make-unspecified-ref)
  (%make-object-ref #f 'unspecified "#<unspecified>"))

(define* (object-ref->wire ref #:key (max-repr-bytes #f))
  (unless (object-ref? ref)
    (raise-assertion-error 'object-ref->wire
                           (format #f "expected object-ref, got ~s" ref)))
  (let ((repr (object-ref-repr ref)))
    `((id . ,(object-ref-id ref))
      (type . ,(object-ref-type ref))
      (repr . ,(if max-repr-bytes
                   (bound-wire-string repr max-repr-bytes)
                   repr)))))

(define (image-register-object! img val)
  (assert-live-image 'image-register-object! img)
  (let* ((id (atomic-next-id! (live-image-next-obj-id img)))
         (ref (%make-object-ref id (value-type-tag val) (safe-value-repr val)))
         (limit (live-image-object-limit img)))
    (with-nonblocking-lock (live-image-lock img)
      (lambda ()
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
                    (evict (- c 1))))))))))
    ref))

(define (image-object-ref img id)
  (assert-live-image 'image-object-ref img)
  (unless (exact-pos-int? id)
    (raise-assertion-error
     'image-object-ref
     (format #f "object id must be a positive exact integer, got ~s" id)))
  (let ((hit (with-nonblocking-lock (live-image-lock img)
               (lambda ()
                 (hashv-ref (live-image-objects img) id %not-found)))))
    (if (eq? hit %not-found)
        (err (make-kernel-error 'image-object-ref
                                GM_ENOENT
                                (format #f "object $~a not found or evicted" id)))
        (ok (car hit)))))

(define (image-object-entry img id)
  (assert-live-image 'image-object-entry img)
  (unless (exact-pos-int? id)
    (raise-assertion-error
     'image-object-entry
     (format #f "object id must be a positive exact integer, got ~s" id)))
  (let ((hit (with-nonblocking-lock (live-image-lock img)
               (lambda ()
                 (hashv-ref (live-image-objects img) id %not-found)))))
    (if (eq? hit %not-found)
        (err (make-kernel-error 'image-object-entry
                                GM_ENOENT
                                (format #f "object $~a not found or evicted" id)))
        (ok hit))))

(define* (image-recent-objects img #:optional (limit 20))
  (assert-live-image 'image-recent-objects img)
  (unless (exact-nonneg-int? limit)
    (raise-assertion-error
     'image-recent-objects
     (format #f "limit must be a non-negative exact integer, got ~s" limit)))
  (if (= limit 0)
      '()
      (with-nonblocking-lock (live-image-lock img)
        (lambda ()
          (let ((tbl (live-image-objects img))
                (ordered (append (live-image-order-tail img)
                                 (reverse (live-image-order-head img)))))
            (let loop ((rest ordered) (n 0) (acc '()))
              (if (or (null? rest) (>= n limit))
                  (reverse acc)
                  (let ((entry (hashv-ref tbl (car rest) %not-found)))
                    (if (eq? entry %not-found)
                        (loop (cdr rest) n acc)
                        (loop (cdr rest) (+ n 1) (cons (cdr entry) acc)))))))))))

;;; --- Exception formatting & prompt-narrowed stack capture ---

(define (image-take-at-most xs n)
  (let loop ((rest xs) (k n) (acc '()))
    (if (or (<= k 0) (not (pair? rest)))
        (reverse acc)
        (loop (cdr rest) (- k 1) (cons (car rest) acc)))))

(define (image-sanitize-origin origin)
  (cond
   ((not origin) #f)
   ((symbol? origin) (truncate-string (symbol->string origin) %image-max-origin-chars))
   ((string? origin) (truncate-string origin %image-max-origin-chars))
   (else (truncate-string (safe-value-repr origin) %image-max-origin-chars))))

(define (image-sanitize-irritant val)
  (cond
   ((huge-number-repr val) => identity)
   ((or (number? val) (boolean? val) (null? val) (char? val))
    val)
   ((symbol? val)
    (let ((s (symbol->string val)))
      (if (<= (string-length s) %image-max-irritant-chars)
          val
          (truncate-string s %image-max-irritant-chars))))
   ((string? val)
    (truncate-string val %image-max-irritant-chars))
   (else (safe-value-repr val))))

(define (format-guile-exception ex)
  (let* ((origin (and (exception-with-origin? ex)
                      (image-sanitize-origin (exception-origin ex))))
         (body
          (cond
           ((exception-with-message? ex)
            (let* ((raw-msg (exception-message ex))
                   (safe-msg (if (string? raw-msg)
                                 (truncate-string raw-msg %image-max-error-msg-chars)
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
    (truncate-string full %image-max-error-msg-chars)))

(define (format-eval-error e)
  (unless (eval-error? e)
    (raise-assertion-error 'format-eval-error
                           (format #f "expected eval-error, got ~s" e)))
  (format #f "~a: ~a" (eval-error-kind e) (eval-error-message e)))

(define (image-frame-filename? filename)
  (and (string? filename)
       (string-suffix? "guixmacs/image.scm" filename)))

(define (internal-handler-frame? proc-name filename)
  (or (memq proc-name '(raise-exception with-exception-handler scm-error throw))
      (and (eq? proc-name 'error)
           (string? filename)
           (string-suffix? "ice-9/boot-9.scm" filename))
      (image-frame-filename? filename)
      (and (string? filename)
           (string-suffix? "ice-9/eval.scm" filename))))

(define (synthetic-closure-binding? b bname)
  (and (eq? bname 'closure)
       (eqv? (false-if-exception (binding-slot b)) 0)
       (eqv? (false-if-exception (binding-index b)) 0)))

(define (capture-frame-bindings img fr budget)
  ;; Returns (values bindings-alist remaining-budget).
  (let ((raw-bindings (or (false-if-exception (frame-bindings fr)) '())))
    (let loop ((rest raw-bindings) (n 0) (rem budget) (acc '()))
      (if (or (null? rest) (>= n %max-captured-bindings))
          (values (reverse acc) rem)
          (let* ((b (car rest))
                 (bname (false-if-exception (binding-name b))))
            (if (and (symbol? bname)
                     (not (synthetic-closure-binding? b bname)))
                (let ((val (with-exception-handler
                             (lambda (_ex) %not-found)
                             (lambda () (binding-ref b))
                             #:unwind? #t)))
                  (cond
                   ((eq? val %not-found)
                    (loop (cdr rest) (+ n 1) rem
                          (cons (cons bname (%make-object-ref #f 'unreadable "#<unreadable>")) acc)))
                   ((unspecified? val)
                    (loop (cdr rest) (+ n 1) rem
                          (cons (cons bname (make-unspecified-ref)) acc)))
                   ((> rem 0)
                    (loop (cdr rest) (+ n 1) (- rem 1)
                          (cons (cons bname (image-register-object! img val)) acc)))
                   (else
                    (loop (cdr rest) (+ n 1) 0
                          (cons (cons bname (%make-object-ref #f (value-type-tag val) (safe-value-repr val)))
                                acc)))))
                (loop (cdr rest) n rem acc)))))))

(define (capture-stack-frames img frame-tag)
  (let ((st (or (false-if-exception (make-stack #t raise-exception frame-tag))
                (false-if-exception (make-stack #t 1 frame-tag)))))
    (if (not st)
        '()
        (let ((total (stack-length st))
              (budget (min %image-max-error-bindings-total
                           (max 1 (quotient (live-image-object-limit img) 4)))))
          (let loop ((i 0) (skipping? #t) (idx 0) (rem budget) (acc '()))
            (if (or (>= i total) (>= idx %max-captured-frames))
                (reverse acc)
                (let* ((fr (stack-ref st i))
                       (pname (false-if-exception (frame-procedure-name fr)))
                       (src (false-if-exception (frame-source fr))))
                  (call-with-values (lambda () (extract-guile-source-loc src))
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
        (lock (make-nonblocking-lock))
        (chunks '())
        (used 0)
        (truncated? #f))
    (let ((port
           (make-custom-textual-output-port
            label
            (lambda (str start count)
              (if (atomic-box-ref active-box)
                  (let ((forward?
                         (with-nonblocking-lock lock
                           (lambda ()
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
                                   #f))))))
                    (when forward?
                      (false-if-exception (put-string outer-port str start count))))
                  (false-if-exception (put-string outer-port str start count)))
              count)
            #f #f #f)))
      (setvbuf port 'none)
      (set-port-encoding! port "UTF-8")
      (set-port-conversion-strategy! port 'substitute)
      (define (get-text!)
        (false-if-exception (force-output port))
        (with-nonblocking-lock lock
          (lambda ()
            (let ((base (image-join-rev-chunks chunks)))
              (if truncated?
                  (string-append base %image-truncation-notice)
                  base)))))
      (define (detach!)
        (atomic-box-set! active-box #f)
        (with-nonblocking-lock lock
          (lambda ()
            (set! chunks '())
            (set! used 0))))
      (define (deactivate!)
        (false-if-exception (force-output port))
        (detach!))
      (values port get-text! deactivate! detach!))))

;;; --- Synchronous Fibers-safe eval & live eval region ---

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

(define (resolve-optimization-level who level)
  (cond
   ((not level) %image-default-optimization-level)
   ((and (integer? level) (exact? level) (>= level 0) (<= level 3)) level)
   (else
    (raise-assertion-error
     who
     (format #f "optimization-level must be #f or exact integer in [0, 3], got ~s" level)))))

(define (assert-whole-unit who val)
  (unless (boolean? val)
    (raise-assertion-error
     who
     (format #f "whole-unit? must be boolean, got ~s" val))))

(define (read-error-exception? ex)
  (or (lexical-error? ex)
      (and (exception? ex)
           (eq? (false-if-exception (exception-kind ex)) 'read-error))))

(define (image-count-forms code)
  (false-if-exception
   (call-with-input-string code
     (lambda (p)
       (let loop ((n 0))
         (if (eof-object? (read-syntax p))
             n
             (loop (+ n 1))))))))

(define* (image-eval-region img code
                            #:key
                            (module '(guile-user))
                            (filename "repl")
                            (line 0)
                            (col 0)
                            (capture-output? #t)
                            (max-output-bytes %image-default-max-output-bytes)
                            (warnings %default-warnings)
                            (optimization-level #f)
                            (whole-unit? #f))
  (assert-live-image 'image-eval-region img)
  (unless (string? code)
    (raise-assertion-error
     'image-eval-region
     (format #f "code must be a string, got ~s" code)))
  (assert-module-spec 'image-eval-region module)
  (assert-nul-free-string 'image-eval-region 'filename filename)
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
  (assert-whole-unit 'image-eval-region whole-unit?)
  (let ((opt-level (resolve-optimization-level 'image-eval-region optimization-level)))
    (let* ((start-ns (monotonic-ns))
           (target-mod (resolve-user-module! module))
           (in (open-input-string code))
           (orig-out (current-output-port))
           (orig-err (current-error-port))
           (orig-warn (current-warning-port))
           (escape-tag (make-prompt-tag 'gm-eval-escape))
           (frame-tag (make-prompt-tag 'gm-eval-frame))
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
            (image-box-remove! cbox cleanup-ports!)
            (image-box-remove! dbox detach-ports!)))

        (image-box-push! cbox cleanup-ports!)
        (image-box-push! dbox detach-ports!)

        (define (run-body)
          (call-with-prompt escape-tag
            (lambda ()
              (with-exception-handler
                (lambda (ex)
                  (let* ((elapsed (max 0 (- (monotonic-ns) start-ns)))
                         (kind (if (and (eq? phase 'compile) (read-error-exception? ex))
                                   'read-error
                                   (phase->error-kind phase)))
                         (msg (format-guile-exception ex))
                         (frames (if (eq? phase 'runtime)
                                     (capture-stack-frames img frame-tag)
                                     '()))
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
                  (if whole-unit?
                      (begin
                        (when abort-check (abort-check))
                        (set! phase 'compile)
                        (let* ((bv (read-and-compile in
                                                     #:from 'scheme
                                                     #:to 'bytecode
                                                     #:env (current-module)
                                                     #:optimization-level opt-level
                                                     #:opts (list #:warnings warnings)))
                               (thunk (load-thunk-from-memory bv)))
                          (when abort-check (abort-check))
                          (set! phase 'runtime)
                          (call-with-values
                            (lambda ()
                              (call-with-prompt frame-tag
                                thunk
                                (lambda (_k . vals) (apply values vals))))
                            (lambda vals
                              (when eof-check (eof-check))
                              (let* ((elapsed (max 0 (- (monotonic-ns) start-ns)))
                                     (refs (register-outcome-values! img vals))
                                     (fcount (or (image-count-forms code) 1)))
                                (ok (%make-eval-outcome vals
                                                        refs
                                                        fcount
                                                        (get-out!)
                                                        (get-err!)
                                                        (get-warn!)
                                                        (module-name (current-module))
                                                        elapsed)))))))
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
                                                    #:optimization-level opt-level
                                                    #:opts (list #:warnings warnings)))
                                       (thunk (load-thunk-from-memory bv)))
                                  (when abort-check (abort-check))
                                  (set! phase 'runtime)
                                  (call-with-values
                                    (lambda ()
                                      (call-with-prompt frame-tag
                                        thunk
                                        (lambda (_k . vals) (apply values vals))))
                                    (lambda vals
                                      (loop vals (+ count 1)))))))))))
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
          res)))))

(define* (image-eval-string img code
                            #:key
                            (module '(guile-user))
                            (filename "repl")
                            (line 0)
                            (col 0)
                            (capture-output? #t)
                            (max-output-bytes %image-default-max-output-bytes)
                            (warnings %default-warnings)
                            (optimization-level #f)
                            (whole-unit? #f))
  (image-eval-region img code
                     #:module module
                     #:filename filename
                     #:line line
                     #:col col
                     #:capture-output? capture-output?
                     #:max-output-bytes max-output-bytes
                     #:warnings warnings
                     #:optimization-level optimization-level
                     #:whole-unit? whole-unit?))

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
    (with-nonblocking-lock (live-image-lock img)
      (lambda ()
        (hashv-remove! (live-image-active-evals-table img) id)))))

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
  (with-nonblocking-lock (live-image-lock img)
    (lambda ()
      (hash-map->list (lambda (_k v) v)
                      (live-image-active-evals-table img)))))

(define (image-lookup-eval img id)
  (assert-live-image 'image-lookup-eval img)
  (unless (exact-pos-int? id)
    (raise-assertion-error
     'image-lookup-eval
     (format #f "eval id must be a positive exact integer, got ~s" id)))
  (with-nonblocking-lock (live-image-lock img)
    (lambda ()
      (hashv-ref (live-image-active-evals-table img) id #f))))

(define (image-spawn-cancellable-eval! img mod-name filename line thunk)
  (let* ((id (atomic-next-id! (live-image-next-eval-id img)))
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
    (with-nonblocking-lock (live-image-lock img)
      (lambda ()
        (hashv-set! (live-image-active-evals-table img) id handle)))
    (spawn-fiber
     (lambda ()
       (let ((cleanup-box (make-atomic-box '()))
             (defer-box (make-atomic-box 0)))
         (define (run-cleanup!)
           (let ((fns (atomic-box-swap! cleanup-box '())))
             (for-each (lambda (fn) (false-if-exception (fn))) fns)))
         (define (finish! res)
           (run-cleanup!)
           (atomic-box-set! detach-box '())
           (with-nonblocking-lock (live-image-lock img)
             (lambda ()
               (hashv-remove! (live-image-active-evals-table img) id)))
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
                            (when (= (atomic-box-ref defer-box) 0)
                              (let ((cns (atomic-box-ref cancel-box)))
                                (when (and cns
                                           (or (not (atomic-box-ref coop-used-box))
                                               (>= (- (monotonic-ns) cns)
                                                   %cancel-preempt-grace-ns)))
                                  (abort-to-prompt cancel-tag 'interrupted)))))
                          (define (check-eof-cancel!)
                            (when (and (= (atomic-box-ref defer-box) 0)
                                       (atomic-box-ref cancel-box))
                              (abort-to-prompt cancel-tag 'interrupted)))
                          (call-with-prompt cancel-tag
                            (lambda ()
                              (parameterize ((%image-cancel-cell
                                              (cons (wait-operation cancel-cond) coop-used-box))
                                             (%image-eval-cleanup-box cleanup-box)
                                             (%eval-cancel-defer-box defer-box)
                                             (%image-eval-detach-box detach-box)
                                             (%image-eval-abort-check check-cancel-abort!)
                                             (%image-eval-eof-cancel-check check-eof-cancel!))
                                (dynamic-wind
                                  check-cancel-abort!
                                  thunk
                                  (lambda () #f))))
                            (lambda (_k _reason)
                              (run-cleanup!)
                              (make-interrupted-error started-ns))))))
                  #:unwind? #t)))
           (finish! res)))))
    handle))

(define* (image-eval-async img code
                           #:key
                           (module '(guile-user))
                           (filename "repl")
                           (line 0)
                           (col 0)
                           (capture-output? #t)
                           (max-output-bytes %image-default-max-output-bytes)
                           (warnings %default-warnings)
                           (optimization-level #f)
                           (whole-unit? #f))
  (assert-live-image 'image-eval-async img)
  (unless (string? code)
    (raise-assertion-error
     'image-eval-async
     (format #f "code must be a string, got ~s" code)))
  (assert-module-spec 'image-eval-async module)
  (assert-nul-free-string 'image-eval-async 'filename filename)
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
  (assert-whole-unit 'image-eval-async whole-unit?)
  (let ((opt-level (resolve-optimization-level 'image-eval-async optimization-level)))
    (require-fibers-scheduler 'image-eval-async)

    (let* ((target-mod (resolve-user-module! module))
           (mod-name (module-name target-mod)))
      (image-spawn-cancellable-eval!
       img mod-name filename line
       (lambda ()
         (image-eval-region img code
                            #:module target-mod
                            #:filename filename
                            #:line line
                            #:col col
                            #:capture-output? capture-output?
                            #:max-output-bytes max-output-bytes
                            #:warnings warnings
                            #:optimization-level opt-level
                            #:whole-unit? whole-unit?))))))

;;; --- File loading, file-region slicing & live module hot-reload ---

(define (assert-max-file-bytes who val)
  (unless (and (exact-pos-int? val) (<= val %image-max-i32))
    (raise-assertion-error
     who
     (format #f "max-file-bytes must be an exact integer in [1, ~a], got ~s"
             %image-max-i32 val))))

(define (read-utf8-source-file who path pool max-bytes)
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
               (result-and-then
                (io-stat pool ospath)
                (lambda (st)
                  (cond
                   ((not (eq? (io-stat-type st) 'regular))
                    (err (make-kernel-error
                          who GM_EINVAL
                          (format #f "refusing to read non-regular file (type=~a)"
                                  (io-stat-type st)))))
                   ((> (io-stat-size st) max-bytes)
                    (err (make-kernel-error
                          who GM_EFBIG
                          (format #f "source file size ~a exceeds ~a-byte limit"
                                  (io-stat-size st) max-bytes))))
                   (else
                    (io-read-file pool ospath #:max-bytes max-bytes)))))
               (let ((str-res (os-path->string ospath)))
                 (if (err? str-res)
                     (err (make-kernel-error who
                                             GM_EINVAL
                                             "non-UTF-8 path requires #:pool for raw OS read"))
                     (read-regular-file-bounded who (ok-value str-res) max-bytes))))))
      (result-and-then bytes-res
                       (lambda (bv)
                         (result-map (lambda (text) (cons ospath text))
                                     (utf8->string-strict bv)))))))

(define (slice-file-lines text start-line end-line)
  ;; 1-based inclusive line slice preserving exact newlines.
  ;; Rejects both start-line and end-line past the file's line count with GM_EINVAL.
  (let ((len (string-length text)))
    (if (= len 0)
        (err (make-kernel-error 'image-eval-file-region
                                GM_EINVAL
                                (format #f "start-line ~a exceeds empty file" start-line)))
        (let loop ((pos 0) (line-no 1) (slice-start #f))
          (cond
           ((>= pos len)
            (let ((total-lines (- line-no 1)))
              (err (make-kernel-error
                    'image-eval-file-region
                    GM_EINVAL
                    (if slice-start
                        (format #f "end-line ~a exceeds file line count ~a"
                                end-line total-lines)
                        (format #f "start-line ~a exceeds file line count ~a"
                                start-line total-lines))))))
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
                          (max-file-bytes %image-max-source-file-bytes)
                          (pool #f)
                          (warnings %default-warnings)
                          (optimization-level #f)
                          (whole-unit? #t))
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
  (assert-max-file-bytes 'image-load-file max-file-bytes)
  (assert-warnings-spec 'image-load-file warnings)
  (assert-whole-unit 'image-load-file whole-unit?)
  (let ((opt-level (resolve-optimization-level 'image-load-file optimization-level)))
    (result-and-then
     (read-utf8-source-file 'image-load-file path pool max-file-bytes)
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
                            #:warnings warnings
                            #:optimization-level opt-level
                            #:whole-unit? whole-unit?))))))

(define (assert-image-source-path who path)
  (cond
   ((os-path? path) (os-path->display-string path))
   ((string? path)
    (when (string-index path #\nul)
      (raise-assertion-error who "path string contains NUL character"))
    path)
   (else
    (raise-assertion-error
     who
     (format #f "expected os-path or string, got ~s" path)))))

(define* (image-load-file-async img path
                                #:key
                                (module #f)
                                (capture-output? #t)
                                (max-output-bytes %image-default-max-output-bytes)
                                (max-file-bytes %image-max-source-file-bytes)
                                (pool #f)
                                (warnings %default-warnings)
                                (optimization-level #f)
                                (whole-unit? #t))
  (assert-live-image 'image-load-file-async img)
  (let ((display-path (assert-image-source-path 'image-load-file-async path)))
    (assert-module-spec 'image-load-file-async module)
    (unless (boolean? capture-output?)
      (raise-assertion-error
       'image-load-file-async
       (format #f "capture-output? must be boolean, got ~s" capture-output?)))
    (unless (exact-pos-int? max-output-bytes)
      (raise-assertion-error
       'image-load-file-async
       (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
    (assert-max-file-bytes 'image-load-file-async max-file-bytes)
    (when (and pool (not (io-pool? pool)))
      (raise-assertion-error
       'image-load-file-async
       (format #f "pool must be #f or an io-pool, got ~s" pool)))
    (assert-warnings-spec 'image-load-file-async warnings)
    (assert-whole-unit 'image-load-file-async whole-unit?)
    (let ((opt-level (resolve-optimization-level 'image-load-file-async optimization-level)))
      (require-fibers-scheduler 'image-load-file-async)
      (let ((mod-name (cond
                       ((module? module) (module-name module))
                       (module module)
                       (else '(guile-user)))))
        (image-spawn-cancellable-eval!
         img mod-name display-path 0
         (lambda ()
           (image-load-file img path
                            #:module module
                            #:capture-output? capture-output?
                            #:max-output-bytes max-output-bytes
                            #:max-file-bytes max-file-bytes
                            #:pool pool
                            #:warnings warnings
                            #:optimization-level opt-level
                            #:whole-unit? whole-unit?)))))))

(define* (image-eval-file-region img path start-line end-line
                                 #:key
                                 (module #f)
                                 (capture-output? #t)
                                 (max-output-bytes %image-default-max-output-bytes)
                                 (max-file-bytes %image-max-source-file-bytes)
                                 (pool #f)
                                 (warnings %default-warnings)
                                 (optimization-level #f)
                                 (whole-unit? #f))
  (assert-live-image 'image-eval-file-region img)
  (unless (and (exact-pos-int? start-line) (<= start-line %image-max-i32))
    (raise-assertion-error
     'image-eval-file-region
     (format #f "start-line must be an exact integer in [1, ~a], got ~s"
             %image-max-i32 start-line)))
  (unless (and (exact-pos-int? end-line) (>= end-line start-line) (<= end-line %image-max-i32))
    (raise-assertion-error
     'image-eval-file-region
     (format #f "end-line must be an exact integer in [~a, ~a], got ~s"
             start-line %image-max-i32 end-line)))
  (assert-module-spec 'image-eval-file-region module)
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-eval-file-region
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (unless (exact-pos-int? max-output-bytes)
    (raise-assertion-error
     'image-eval-file-region
     (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
  (assert-max-file-bytes 'image-eval-file-region max-file-bytes)
  (assert-warnings-spec 'image-eval-file-region warnings)
  (assert-whole-unit 'image-eval-file-region whole-unit?)
  (let ((opt-level (resolve-optimization-level 'image-eval-file-region optimization-level)))
    (result-and-then
     (read-utf8-source-file 'image-eval-file-region path pool max-file-bytes)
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
                               #:warnings warnings
                               #:optimization-level opt-level
                               #:whole-unit? whole-unit?))))))))

(define* (image-eval-file-region-async img path start-line end-line
                                       #:key
                                       (module #f)
                                       (capture-output? #t)
                                       (max-output-bytes %image-default-max-output-bytes)
                                       (max-file-bytes %image-max-source-file-bytes)
                                       (pool #f)
                                       (warnings %default-warnings)
                                       (optimization-level #f)
                                       (whole-unit? #f))
  (assert-live-image 'image-eval-file-region-async img)
  (let ((display-path (assert-image-source-path 'image-eval-file-region-async path)))
    (unless (and (exact-pos-int? start-line) (<= start-line %image-max-i32))
      (raise-assertion-error
       'image-eval-file-region-async
       (format #f "start-line must be an exact integer in [1, ~a], got ~s"
               %image-max-i32 start-line)))
    (unless (and (exact-pos-int? end-line) (>= end-line start-line) (<= end-line %image-max-i32))
      (raise-assertion-error
       'image-eval-file-region-async
       (format #f "end-line must be an exact integer in [~a, ~a], got ~s"
               start-line %image-max-i32 end-line)))
    (assert-module-spec 'image-eval-file-region-async module)
    (unless (boolean? capture-output?)
      (raise-assertion-error
       'image-eval-file-region-async
       (format #f "capture-output? must be boolean, got ~s" capture-output?)))
    (unless (exact-pos-int? max-output-bytes)
      (raise-assertion-error
       'image-eval-file-region-async
       (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
    (assert-max-file-bytes 'image-eval-file-region-async max-file-bytes)
    (when (and pool (not (io-pool? pool)))
      (raise-assertion-error
       'image-eval-file-region-async
       (format #f "pool must be #f or an io-pool, got ~s" pool)))
    (assert-warnings-spec 'image-eval-file-region-async warnings)
    (assert-whole-unit 'image-eval-file-region-async whole-unit?)
    (let ((opt-level (resolve-optimization-level 'image-eval-file-region-async optimization-level)))
      (require-fibers-scheduler 'image-eval-file-region-async)
      (let ((mod-name (cond
                       ((module? module) (module-name module))
                       (module module)
                       (else '(guile-user)))))
        (image-spawn-cancellable-eval!
         img mod-name display-path (- start-line 1)
         (lambda ()
           (image-eval-file-region img path start-line end-line
                                   #:module module
                                   #:capture-output? capture-output?
                                   #:max-output-bytes max-output-bytes
                                   #:max-file-bytes max-file-bytes
                                   #:pool pool
                                   #:warnings warnings
                                   #:optimization-level opt-level
                                   #:whole-unit? whole-unit?)))))))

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
        (cbox (%image-eval-cleanup-box)))
    (let loop ()
      (let ((action #f)
            (acquired-entry #f))
        (with-nonblocking-lock lock
          (lambda ()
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
                (set! action 'wait-os))))))
        (cond
         ((eq? action 'acquired)
          (let ((released-box (cdr acquired-entry)))
            (define (release!)
              (when (not (atomic-box-compare-and-swap! released-box #f #t))
                (let ((fcond #f))
                  (with-nonblocking-lock lock
                    (lambda ()
                      (let ((cur (hash-ref tbl mod-name #f)))
                        (when (eq? cur acquired-entry)
                          (set! fcond (car cur))
                          (hash-remove! tbl mod-name)))))
                  (when fcond
                    (signal-condition! fcond)))
                (image-box-remove! cbox release!)))
            (image-box-push! cbox release!)
            release!))
         ((eq? action 'wait-os)
          (usleep 200)
          (loop))
         (else
          (let ((cancel-cell (%image-cancel-cell)))
            (if cancel-cell
                (let ((ev (perform-operation
                           (choice-operation
                            (wrap-operation (wait-operation action) (lambda () 'ready))
                            (wrap-operation (car cancel-cell) (lambda () 'cancelled))))))
                  (if (eq? ev 'cancelled)
                      (let ((eof-check (%image-eval-eof-cancel-check)))
                        (if eof-check
                            (eof-check)
                            (loop)))
                      (loop)))
                (begin
                  (perform-operation (wait-operation action))
                  (loop))))))))))

(define* (image-reload-module! img mod-name
                               #:key
                               (capture-output? #t)
                               (max-output-bytes %image-default-max-output-bytes)
                               (max-file-bytes %image-max-source-file-bytes)
                               (pool #f)
                               (warnings %default-warnings)
                               (optimization-level #f)
                               (whole-unit? #t))
  (assert-live-image 'image-reload-module! img)
  (unless (symbol-list-nonempty? mod-name)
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
  (assert-max-file-bytes 'image-reload-module! max-file-bytes)
  (assert-warnings-spec 'image-reload-module! warnings)
  (assert-whole-unit 'image-reload-module! whole-unit?)
  (let ((opt-level (resolve-optimization-level 'image-reload-module! optimization-level)))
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
                                   (with-nonblocking-lock (live-image-lock img)
                                     (lambda ()
                                       (hash-set! (live-image-reloads-table img) mod-name report)))
                                   (ok report)))
                               (result-and-then
                                (read-utf8-source-file 'image-reload-module! ospath pool max-file-bytes)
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
                                                         #:warnings warnings
                                                         #:optimization-level opt-level
                                                         #:whole-unit? whole-unit?))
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
                                                                      #:warnings warnings
                                                                      #:optimization-level opt-level
                                                                      #:whole-unit? whole-unit?))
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
                                                          #:warnings warnings
                                                          #:optimization-level opt-level
                                                          #:whole-unit? whole-unit?)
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
                    res))))))))

(define* (image-reload-module-async! img mod-name
                                     #:key
                                     (capture-output? #t)
                                     (max-output-bytes %image-default-max-output-bytes)
                                     (max-file-bytes %image-max-source-file-bytes)
                                     (pool #f)
                                     (warnings %default-warnings)
                                     (optimization-level #f)
                                     (whole-unit? #t))
  (assert-live-image 'image-reload-module-async! img)
  (unless (symbol-list-nonempty? mod-name)
    (raise-assertion-error
     'image-reload-module-async!
     (format #f "mod-name must be a non-empty list of symbols, got ~s" mod-name)))
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-reload-module-async!
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (unless (exact-pos-int? max-output-bytes)
    (raise-assertion-error
     'image-reload-module-async!
     (format #f "max-output-bytes must be a positive exact integer, got ~s" max-output-bytes)))
  (assert-max-file-bytes 'image-reload-module-async! max-file-bytes)
  (when (and pool (not (io-pool? pool)))
    (raise-assertion-error
     'image-reload-module-async!
     (format #f "pool must be #f or an io-pool, got ~s" pool)))
  (assert-warnings-spec 'image-reload-module-async! warnings)
  (assert-whole-unit 'image-reload-module-async! whole-unit?)
  (let ((opt-level (resolve-optimization-level 'image-reload-module-async! optimization-level)))
    (require-fibers-scheduler 'image-reload-module-async!)
    (image-spawn-cancellable-eval!
     img mod-name (or (module-name->rel-path mod-name) "reload") 0
     (lambda ()
       (image-reload-module! img mod-name
                             #:capture-output? capture-output?
                             #:max-output-bytes max-output-bytes
                             #:max-file-bytes max-file-bytes
                             #:pool pool
                             #:warnings warnings
                             #:optimization-level opt-level
                             #:whole-unit? whole-unit?)))))
