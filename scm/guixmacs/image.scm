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
  #:use-module (ice-9 threads)
  #:use-module ((guixmacs kernel raw) #:select (GM_ENOENT GM_EINVAL))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs env)
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers scheduler) (current-scheduler)
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:autoload (fibers operations) (choice-operation
                                  wrap-operation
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
(define %cancel-preempt-grace-ns 25000000)
(define %default-warnings '(arity-mismatch unbound-variable))

(define current-eval-cancel-operation
  (make-parameter #f))

;;; --- Record definitions ---

(define-record-type <live-image>
  (%make-live-image boot-ns lock next-eval-id next-obj-id object-limit
                    objects order-head order-tail object-count
                    active-evals reloads debugger-hook-box)
  live-image?
  (boot-ns live-image-boot-ns)
  (lock live-image-lock)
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
  (%make-eval-handle id module-name filename line started-ns
                     cancel-box cancel-cond done-box done-cond)
  eval-handle?
  (id eval-handle-id)
  (module-name eval-handle-module-name)
  (filename eval-handle-filename)
  (line eval-handle-line)
  (started-ns eval-handle-started-ns)
  (cancel-box eval-handle-cancel-box)
  (cancel-cond eval-handle-cancel-cond)
  (done-box eval-handle-done-box)
  (done-cond eval-handle-done-cond))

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
  (unless (or (not mod) (module? mod) (module-name-list? mod))
    (raise-assertion-error
     who
     (format #f "module must be #f, a module, or a non-empty list of symbols, got ~s" mod))))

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

(define (safe-value-repr val)
  (with-exception-handler
    (lambda (_ex) "#<unprintable>")
    (lambda ()
      (let ((p (open-output-string)))
        (truncated-print val p #:width %max-repr-width)
        (let ((s (get-output-string p)))
          (close-port p)
          s)))
    #:unwind? #t))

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

(define (format-guile-exception ex)
  (let* ((origin (and (exception-with-origin? ex) (exception-origin ex)))
         (body
          (cond
           ((exception-with-message? ex)
            (let ((msg (exception-message ex)))
              (if (exception-with-irritants? ex)
                  (let ((irrs (exception-irritants ex)))
                    (if (and (string? msg) (list? irrs))
                        (or (false-if-exception (apply format #f msg irrs))
                            msg)
                        (if (string? msg) msg (safe-value-repr msg))))
                  (if (string? msg) msg (safe-value-repr msg)))))
           (else (safe-value-repr ex)))))
    (if origin
        (format #f "In procedure ~a: ~a" origin body)
        body)))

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

(define (internal-handler-frame? proc-name filename)
  (or (memq proc-name '(raise-exception with-exception-handler scm-error throw))
      (and (string? filename)
           (string-suffix? "guixmacs/image.scm" filename))))

(define (capture-frame-bindings img fr)
  (let ((raw-bindings (or (false-if-exception (frame-bindings fr)) '())))
    (let loop ((rest raw-bindings) (n 0) (acc '()))
      (if (or (null? rest) (>= n %max-captured-bindings))
          (reverse acc)
          (let* ((b (car rest))
                 (bname (false-if-exception (binding-name b))))
            (if (symbol? bname)
                (let* ((val (with-exception-handler
                              (lambda (_ex) %not-found)
                              (lambda () (binding-ref b))
                              #:unwind? #t))
                       (ref (if (eq? val %not-found)
                                (%make-object-ref #f 'unreadable "#<unreadable>")
                                (image-register-object! img val))))
                  (loop (cdr rest) (+ n 1) (cons (cons bname ref) acc)))
                (loop (cdr rest) n acc)))))))

(define (capture-stack-frames img escape-tag)
  (let ((st (or (false-if-exception (make-stack #t 1 escape-tag))
                (false-if-exception (make-stack #t 1)))))
    (if (not st)
        '()
        (let ((total (stack-length st)))
          (let loop ((i 0) (skipping? #t) (idx 0) (acc '()))
            (if (or (>= i total) (>= idx %max-captured-frames))
                (reverse acc)
                (let* ((fr (stack-ref st i))
                       (pname (false-if-exception (frame-procedure-name fr)))
                       (src (false-if-exception (frame-source fr))))
                  (call-with-values (lambda () (extract-source-loc src))
                    (lambda (file line col)
                      (if (and skipping? (internal-handler-frame? pname file))
                          (loop (+ i 1) #t idx acc)
                          (let ((bindings (capture-frame-bindings img fr)))
                            (loop (+ i 1)
                                  #f
                                  (+ idx 1)
                                  (cons (%make-stack-frame idx pname file line col bindings)
                                        acc)))))))))))))

;;; --- Synchronous Fibers-safe eval & live eval region ---

(define (resolve-target-module mod)
  (cond
   ((not mod) (resolve-module '(guile-user)))
   ((module? mod) mod)
   (else (resolve-module mod))))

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
                            (warnings %default-warnings))
  (assert-live-image 'image-eval-region img)
  (unless (string? code)
    (raise-assertion-error
     'image-eval-region
     (format #f "code must be a string, got ~s" code)))
  (assert-module-spec 'image-eval-region module)
  (assert-image-nul-free-string 'image-eval-region 'filename filename)
  (unless (exact-nonneg-int? line)
    (raise-assertion-error
     'image-eval-region
     (format #f "line must be a non-negative exact integer, got ~s" line)))
  (unless (exact-nonneg-int? col)
    (raise-assertion-error
     'image-eval-region
     (format #f "col must be a non-negative exact integer, got ~s" col)))
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-eval-region
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (assert-warnings-spec 'image-eval-region warnings)

  (let* ((start-ns (monotonic-ns))
         (target-mod (resolve-target-module module))
         (in (open-input-string code))
         (out-port (and capture-output? (open-output-string)))
         (err-port (and capture-output? (open-output-string)))
         (warn-port (and capture-output? (open-output-string)))
         (escape-tag (make-prompt-tag 'gm-eval-escape))
         (phase 'read)
         (orig-mod (current-module)))
    (set-port-filename! in filename)
    (set-port-line! in line)
    (set-port-column! in col)

    (define (read-captured p)
      (if p (get-output-string p) ""))

    (define (close-ports!)
      (false-if-exception (close-port in))
      (when out-port (false-if-exception (close-port out-port)))
      (when err-port (false-if-exception (close-port err-port)))
      (when warn-port (false-if-exception (close-port warn-port))))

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
                  (false-if-exception (hook img ex frames)))
                (abort-to-prompt
                 escape-tag
                 (err (%make-eval-error kind
                                        ex
                                        msg
                                        frames
                                        (read-captured out-port)
                                        (read-captured err-port)
                                        (read-captured warn-port)
                                        elapsed)))))
            (lambda ()
              (let loop ((last-vals (list *unspecified*)) (count 0))
                (set! phase 'read)
                (let ((stx (read-syntax in)))
                  (if (eof-object? stx)
                      (let* ((elapsed (max 0 (- (monotonic-ns) start-ns)))
                             (refs (register-outcome-values! img last-vals)))
                        (ok (%make-eval-outcome last-vals
                                                refs
                                                count
                                                (read-captured out-port)
                                                (read-captured err-port)
                                                (read-captured warn-port)
                                                (module-name (current-module))
                                                elapsed)))
                      (begin
                        (set! phase 'compile)
                        (let* ((bv (compile stx
                                            #:from 'scheme
                                            #:to 'bytecode
                                            #:env (current-module)
                                            #:opts (list #:warnings warnings)))
                               (thunk (load-thunk-from-memory bv)))
                          (set! phase 'runtime)
                          (call-with-values thunk
                            (lambda vals
                              (loop vals (+ count 1))))))))))
            #:unwind? #f))
        (lambda (_k err-res) err-res)))

    (set-current-module target-mod)
    (let ((res
           (with-exception-handler
             (lambda (ex)
               (set-current-module orig-mod)
               (close-ports!)
               (raise-exception ex))
             (lambda ()
               (if capture-output?
                   (parameterize ((current-output-port out-port)
                                  (current-error-port err-port)
                                  (current-warning-port warn-port))
                     (run-body))
                   (run-body)))
             #:unwind? #t)))
      (set-current-module orig-mod)
      (close-ports!)
      res)))

(define* (image-eval-string img code
                            #:key
                            (module '(guile-user))
                            (filename "repl")
                            (line 0)
                            (col 0)
                            (capture-output? #t)
                            (warnings %default-warnings))
  (image-eval-region img code
                     #:module module
                     #:filename filename
                     #:line line
                     #:col col
                     #:capture-output? capture-output?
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

(define (eval-handle-done? handle)
  (assert-eval-handle 'eval-handle-done? handle)
  (not (eq? (atomic-box-ref (eval-handle-done-box handle)) #f)))

(define (eval-handle-interrupted? handle)
  (assert-eval-handle 'eval-handle-interrupted? handle)
  (and (atomic-box-ref (eval-handle-cancel-box handle)) #t))

(define (eval-handle-interrupt! handle)
  (assert-eval-handle 'eval-handle-interrupt! handle)
  (atomic-box-compare-and-swap! (eval-handle-cancel-box handle) #f (monotonic-ns))
  (signal-condition! (eval-handle-cancel-cond handle))
  #t)

(define (eval-handle-operation handle)
  (assert-eval-handle 'eval-handle-operation handle)
  (let ((done-box (eval-handle-done-box handle))
        (done-cond (eval-handle-done-cond handle))
        (cancel-cond (eval-handle-cancel-cond handle))
        (started-ns (eval-handle-started-ns handle)))
    (choice-operation
     (wrap-operation (wait-operation done-cond)
                     (lambda () (atomic-box-ref done-box)))
     (wrap-operation (wait-operation cancel-cond)
                     (lambda ()
                       (or (atomic-box-ref done-box)
                           (make-interrupted-error started-ns)))))))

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
                           (warnings %default-warnings))
  (assert-live-image 'image-eval-async img)
  (unless (string? code)
    (raise-assertion-error
     'image-eval-async
     (format #f "code must be a string, got ~s" code)))
  (assert-module-spec 'image-eval-async module)
  (assert-image-nul-free-string 'image-eval-async 'filename filename)
  (unless (exact-nonneg-int? line)
    (raise-assertion-error
     'image-eval-async
     (format #f "line must be a non-negative exact integer, got ~s" line)))
  (unless (exact-nonneg-int? col)
    (raise-assertion-error
     'image-eval-async
     (format #f "col must be a non-negative exact integer, got ~s" col)))
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-eval-async
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
  (assert-warnings-spec 'image-eval-async warnings)
  (require-fibers-scheduler 'image-eval-async)

  (let* ((id (atomic-next-id! (live-image-next-eval-id img)))
         (target-mod (resolve-target-module module))
         (mod-name (module-name target-mod))
         (started-ns (monotonic-ns))
         (cancel-box (make-atomic-box #f))
         (cancel-cond (make-condition))
         (done-box (make-atomic-box #f))
         (done-cond (make-condition))
         (handle (%make-eval-handle id mod-name filename line started-ns
                                    cancel-box cancel-cond done-box done-cond)))
    (with-mutex (live-image-lock img)
      (hashv-set! (live-image-active-evals-table img) id handle))
    (spawn-fiber
     (lambda ()
       (define (finish! res)
         (with-mutex (live-image-lock img)
           (hashv-remove! (live-image-active-evals-table img) id))
         (atomic-box-compare-and-swap! done-box #f res)
         (signal-condition! done-cond))
       (let ((res
              (with-exception-handler
                (lambda (ex)
                  (let ((err-res
                         (err (%make-eval-error 'runtime-error
                                                ex
                                                (format-guile-exception ex)
                                                '()
                                                ""
                                                ""
                                                ""
                                                (max 0 (- (monotonic-ns) started-ns))))))
                    (finish! err-res)
                    err-res))
                (lambda ()
                  (if (atomic-box-ref cancel-box)
                      (make-interrupted-error started-ns)
                      (let ((cancel-tag (make-prompt-tag 'gm-eval-cancel)))
                        (parameterize ((current-eval-cancel-operation
                                        (wait-operation cancel-cond)))
                          (call-with-prompt cancel-tag
                            (lambda ()
                              (dynamic-wind
                                (lambda ()
                                  (let ((cns (atomic-box-ref cancel-box)))
                                    (when (and cns
                                               (>= (- (monotonic-ns) cns)
                                                   %cancel-preempt-grace-ns))
                                      (abort-to-prompt cancel-tag 'interrupted))))
                                (lambda ()
                                  (image-eval-region img code
                                                     #:module target-mod
                                                     #:filename filename
                                                     #:line line
                                                     #:col col
                                                     #:capture-output? capture-output?
                                                     #:warnings warnings))
                                (lambda () #f)))
                            (lambda (_k _reason)
                              (make-interrupted-error started-ns)))))))
                #:unwind? #t)))
         (finish! res))))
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
                               (ok bv))))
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
                          (pool #f)
                          (warnings %default-warnings))
  (assert-live-image 'image-load-file img)
  (assert-module-spec 'image-load-file module)
  (unless (boolean? capture-output?)
    (raise-assertion-error
     'image-load-file
     (format #f "capture-output? must be boolean, got ~s" capture-output?)))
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
                          #:warnings warnings)))))

(define* (image-eval-file-region img path start-line end-line
                                 #:key
                                 (module #f)
                                 (capture-output? #t)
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
                             #:warnings warnings)))))))

(define (module-name->rel-path mod-name)
  (let loop ((rest mod-name) (acc ""))
    (if (null? rest)
        (string-append acc ".scm")
        (let ((seg (symbol->string (car rest))))
          (loop (cdr rest)
                (if (string-null? acc)
                    seg
                    (string-append acc "/" seg)))))))

(define (module-export-names mod)
  (if (not mod)
      '()
      (let ((iface (module-public-interface mod)))
        (if (not iface)
            '()
            (sort (module-map (lambda (sym _var) sym) iface)
                  (lambda (a b)
                    (string<? (symbol->string a) (symbol->string b))))))))

(define* (image-reload-module! img mod-name
                               #:key
                               (capture-output? #t)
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
  (assert-warnings-spec 'image-reload-module! warnings)

  (let* ((start-ns (monotonic-ns))
         (rel (module-name->rel-path mod-name))
         (found (search-path %load-path rel)))
    (if (not found)
        (err (make-kernel-error 'image-reload-module!
                                GM_ENOENT
                                (format #f "module source not found on %load-path: ~a" rel)))
        (let* ((prev-mod (resolve-module mod-name #f #:ensure #f))
               (prev-exports (module-export-names prev-mod))
               (ospath (string->os-path found)))
          (result-and-then
           (image-load-file img ospath
                            #:capture-output? capture-output?
                            #:pool pool
                            #:warnings warnings)
           (lambda (outcome)
             (let* ((now-ns (monotonic-ns))
                    (cur-mod (resolve-module mod-name #f #:ensure #f))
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
               (ok report))))))))
