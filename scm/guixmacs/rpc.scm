;;; guixmacs --- Extensible, lock-free RPC method & notification registry
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs rpc)
  #:use-module ((srfi srfi-1) #:select (every filter))
  #:use-module (srfi srfi-9)
  #:use-module (ice-9 atomic)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs wire)
  #:export (;; Structured RPC error
            <rpc-error>
            make-rpc-error
            rpc-error?
            rpc-error-code
            rpc-error-message
            rpc-error-data
            format-rpc-error
            ;; Request / notification execution context
            <rpc-context>
            make-rpc-context
            rpc-context?
            rpc-context-server
            rpc-context-image
            rpc-context-id
            rpc-context-method
            rpc-context-module
            rpc-context-set-module!
            rpc-context-closed?
            rpc-context-closed-operation
            rpc-context-cancelled?
            rpc-context-cancel-operation
            rpc-context-notify!
            ;; Registry entry records
            <rpc-method-entry>
            rpc-method-entry?
            rpc-method-entry-name
            rpc-method-entry-handler
            rpc-method-entry-mode
            rpc-method-entry-doc
            rpc-method-entry-params
            rpc-method-entry-enabled?
            <rpc-notification-entry>
            rpc-notification-entry?
            rpc-notification-entry-name
            rpc-notification-entry-handler
            rpc-notification-entry-mode
            rpc-notification-entry-doc
            rpc-notification-entry-params
            rpc-notification-entry-enabled?
            ;; Lock-free extensible RPC registry
            <rpc-registry>
            make-rpc-registry
            rpc-registry?
            default-rpc-registry
            copy-rpc-registry
            register-rpc-method!
            %register-raw-rpc-method!
            unregister-rpc-method!
            lookup-rpc-method
            registered-rpc-methods
            register-rpc-notification!
            %register-raw-rpc-notification!
            unregister-rpc-notification!
            lookup-rpc-notification
            registered-rpc-notifications
            rpc-registry-capabilities
            rpc-registry-describe))

;;; --- Constants ---

(define %rpc-max-describe-doc-bytes 2048)
(define %rpc-max-describe-param-doc-bytes 512)

;;; --- Structured <rpc-error> ---

(define-hot-record-type <rpc-error>
  (%make-rpc-error code message data)
  rpc-error?
  (code rpc-error-code)
  (message rpc-error-message)
  (data rpc-error-data))

(define* (make-rpc-error code message #:key (data #f))
  (unless (and (integer? code) (exact? code))
    (raise-assertion-error 'make-rpc-error
                           (format #f "code must be exact integer, got ~s" code)))
  (unless (string? message)
    (raise-assertion-error 'make-rpc-error
                           (format #f "message must be string, got ~s" message)))
  (%make-rpc-error code message data))

(define (format-rpc-error e)
  (unless (rpc-error? e)
    (raise-assertion-error 'format-rpc-error
                           (format #f "expected rpc-error, got ~s" e)))
  (format #f "RPC error ~a: ~a" (rpc-error-code e) (rpc-error-message e)))

;;; --- Validation & wire-bounding helpers ---

(define (rpc-valid-param-spec-entry? entry)
  (and (list? entry)
       (= (length entry) 3)
       (symbol? (car entry))
       (boolean? (cadr entry))
       (or (not (caddr entry))
           (nul-free-string? (caddr entry)))))

(define (rpc-valid-params-spec? spec)
  (or (not spec)
      (and (list? spec)
           (every rpc-valid-param-spec-entry? spec))))

(define (rpc-bound-wire-string s max-bytes)
  (bound-wire-string s max-bytes
                     #:non-string-fallback #f
                     #:reserve-suffix? #t))

(define (rpc-default-doc handler doc)
  (if doc
      doc
      (let ((d (false-if-exception (procedure-documentation handler))))
        (and (nul-free-string? d) d))))

;;; --- <rpc-context> ---

(define-record-type <rpc-context>
  (%make-rpc-context server image id method get-module-fn set-module!-fn
                     closed?-fn closed-op cancelled?-fn cancel-op notify!-fn)
  rpc-context?
  (server %rpc-ctx-server)
  (image %rpc-ctx-image)
  (id %rpc-ctx-id)
  (method %rpc-ctx-method)
  (get-module-fn %rpc-ctx-get-module-fn)
  (set-module!-fn %rpc-ctx-set-module!-fn)
  (closed?-fn %rpc-ctx-closed?-fn)
  (closed-op %rpc-ctx-closed-op)
  (cancelled?-fn %rpc-ctx-cancelled?-fn)
  (cancel-op %rpc-ctx-cancel-op)
  (notify!-fn %rpc-ctx-notify!-fn))

(define (rpc-assert-context who ctx)
  (unless (rpc-context? ctx)
    (raise-assertion-error who (format #f "expected rpc-context, got ~s" ctx))))

(define* (make-rpc-context #:key
                           (server #f)
                           (image #f)
                           (id #f)
                           (method #f)
                           (get-module (lambda () '(guile-user)))
                           (set-module! (lambda (_m) #f))
                           (closed? (lambda () #f))
                           (closed-operation #f)
                           (cancelled? (lambda () #f))
                           (cancel-operation #f)
                           (notify! (lambda (_m _p) 'closed)))
  (when (and method (not (valid-rpc-method? method)))
    (raise-assertion-error 'make-rpc-context
                           (format #f "invalid RPC method symbol: ~s" method)))
  (unless (procedure? get-module)
    (raise-assertion-error 'make-rpc-context
                           (format #f "get-module must be a procedure, got ~s" get-module)))
  (unless (procedure? set-module!)
    (raise-assertion-error 'make-rpc-context
                           (format #f "set-module! must be a procedure, got ~s" set-module!)))
  (unless (procedure? closed?)
    (raise-assertion-error 'make-rpc-context
                           (format #f "closed? must be a procedure, got ~s" closed?)))
  (unless (procedure? cancelled?)
    (raise-assertion-error 'make-rpc-context
                           (format #f "cancelled? must be a procedure, got ~s" cancelled?)))
  (unless (procedure? notify!)
    (raise-assertion-error 'make-rpc-context
                           (format #f "notify! must be a procedure, got ~s" notify!)))
  (%make-rpc-context server image id method get-module set-module!
                     closed? closed-operation cancelled? cancel-operation notify!))

(define (rpc-context-server ctx)
  (rpc-assert-context 'rpc-context-server ctx)
  (%rpc-ctx-server ctx))

(define (rpc-context-image ctx)
  (rpc-assert-context 'rpc-context-image ctx)
  (%rpc-ctx-image ctx))

(define (rpc-context-id ctx)
  (rpc-assert-context 'rpc-context-id ctx)
  (%rpc-ctx-id ctx))

(define (rpc-context-method ctx)
  (rpc-assert-context 'rpc-context-method ctx)
  (%rpc-ctx-method ctx))

(define (rpc-context-module ctx)
  (rpc-assert-context 'rpc-context-module ctx)
  ((%rpc-ctx-get-module-fn ctx)))

(define (rpc-context-set-module! ctx mod-name)
  (rpc-assert-context 'rpc-context-set-module! ctx)
  (unless (valid-module-name? mod-name)
    (raise-assertion-error
     'rpc-context-set-module!
     (format #f "mod-name must be a non-empty valid module symbol list, got ~s" mod-name)))
  ((%rpc-ctx-set-module!-fn ctx) mod-name))

(define (rpc-context-closed? ctx)
  (rpc-assert-context 'rpc-context-closed? ctx)
  (and ((%rpc-ctx-closed?-fn ctx)) #t))

(define (rpc-context-closed-operation ctx)
  (rpc-assert-context 'rpc-context-closed-operation ctx)
  (%rpc-ctx-closed-op ctx))

(define (rpc-context-cancelled? ctx)
  (rpc-assert-context 'rpc-context-cancelled? ctx)
  (and ((%rpc-ctx-cancelled?-fn ctx)) #t))

(define (rpc-context-cancel-operation ctx)
  (rpc-assert-context 'rpc-context-cancel-operation ctx)
  (%rpc-ctx-cancel-op ctx))

(define* (rpc-context-notify! ctx method #:optional (params '()))
  (rpc-assert-context 'rpc-context-notify! ctx)
  (unless (valid-rpc-method? method)
    (raise-assertion-error 'rpc-context-notify!
                           (format #f "invalid slash-namespaced RPC method: ~s" method)))
  (unless (symbol-alist? params)
    (raise-assertion-error 'rpc-context-notify!
                           (format #f "params must be a symbol alist, got ~s" params)))
  ((%rpc-ctx-notify!-fn ctx) method params))

;;; --- Registry Entry Records ---

(define-record-type <rpc-method-entry>
  (%make-rpc-method-entry name handler mode doc params enabled?)
  rpc-method-entry?
  (name rpc-method-entry-name)
  (handler rpc-method-entry-handler)
  (mode rpc-method-entry-mode)
  (doc rpc-method-entry-doc)
  (params rpc-method-entry-params)
  (enabled? rpc-method-entry-enabled?))

(define-record-type <rpc-notification-entry>
  (%make-rpc-notification-entry name handler mode doc params enabled?)
  rpc-notification-entry?
  (name rpc-notification-entry-name)
  (handler rpc-notification-entry-handler)
  (mode rpc-notification-entry-mode)
  (doc rpc-notification-entry-doc)
  (params rpc-notification-entry-params)
  (enabled? rpc-notification-entry-enabled?))

;;; --- Lock-Free <rpc-registry> ---

(define-hot-record-type <rpc-registry>
  (%make-rpc-registry state-box)
  rpc-registry?
  (state-box %rpc-registry-state-box))

(define (rpc-assert-registry who reg)
  (unless (rpc-registry? reg)
    (raise-assertion-error who (format #f "expected rpc-registry, got ~s" reg))))

(define (make-rpc-registry)
  (%make-rpc-registry (make-atomic-box (cons '() '()))))

(define-once %default-rpc-registry (make-rpc-registry))

(define (default-rpc-registry)
  %default-rpc-registry)

(define* (copy-rpc-registry #:optional (reg (default-rpc-registry)))
  (rpc-assert-registry 'copy-rpc-registry reg)
  (%make-rpc-registry (make-atomic-box (atomic-box-ref (%rpc-registry-state-box reg)))))

(define (rpc-alist-upsert-sorted alist key val)
  ;; Insert or replace (key . val) in an alist sorted lexicographically by symbol name.
  (let ((kstr (symbol->string key)))
    (let loop ((rest alist) (acc '()))
      (cond
       ((null? rest)
        (reverse (cons (cons key val) acc)))
       ((eq? (caar rest) key)
        (append (reverse acc) (cons (cons key val) (cdr rest))))
       ((string<? kstr (symbol->string (caar rest)))
        (append (reverse acc) (cons (cons key val) rest)))
       (else
        (loop (cdr rest) (cons (car rest) acc)))))))

(define (rpc-alist-remove alist key)
  (if (not (assq key alist))
      (values alist #f)
      (values (filter (lambda (p) (not (eq? (car p) key))) alist) #t)))

(define (rpc-validate-entry-common who registry method handler arity doc params enabled?)
  (rpc-assert-registry who registry)
  (unless (valid-rpc-method? method)
    (raise-assertion-error who
                           (format #f "invalid slash-namespaced RPC method: ~s" method)))
  (unless (procedure? handler)
    (raise-assertion-error who
                           (format #f "handler must be a procedure, got ~s" handler)))
  (unless (procedure-accepts-arity? handler arity)
    (raise-assertion-error
     who
     (format #f "handler for ~a must accept ~a arguments" method arity)))
  (when (and doc (not (nul-free-string? doc)))
    (raise-assertion-error who
                           (format #f "doc must be #f or a NUL-free string, got ~s" doc)))
  (unless (rpc-valid-params-spec? params)
    (raise-assertion-error
     who
     (format #f "params must be #f or list of (symbol boolean string-or-#f), got ~s" params)))
  (when enabled?
    (unless (and (procedure? enabled?) (procedure-accepts-arity? enabled? 1))
      (raise-assertion-error
       who
       (format #f "enabled? must be #f or a 1-argument procedure, got ~s" enabled?)))))

(define (rpc-registry-put-method! reg method entry)
  (let ((box (%rpc-registry-state-box reg)))
    (let loop ()
      (let* ((cur (atomic-box-ref box))
             (next (cons (rpc-alist-upsert-sorted (car cur) method entry)
                         (cdr cur))))
        (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
            method
            (loop))))))

(define (rpc-registry-put-notification! reg method entry)
  (let ((box (%rpc-registry-state-box reg)))
    (let loop ()
      (let* ((cur (atomic-box-ref box))
             (next (cons (car cur)
                         (rpc-alist-upsert-sorted (cdr cur) method entry))))
        (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
            method
            (loop))))))

(define* (register-rpc-method! method handler
                               #:key
                               (registry (default-rpc-registry))
                               (mode 'async)
                               (doc #f)
                               (params #f)
                               (enabled? #f))
  (unless (memq mode '(async sync))
    (raise-assertion-error 'register-rpc-method!
                           (format #f "mode must be 'async or 'sync, got ~s" mode)))
  (rpc-validate-entry-common 'register-rpc-method! registry method handler 2 doc params enabled?)
  (let ((entry (%make-rpc-method-entry method
                                       handler
                                       mode
                                       (rpc-default-doc handler doc)
                                       params
                                       enabled?)))
    (rpc-registry-put-method! registry method entry)))

(define* (%register-raw-rpc-method! registry method handler
                                    #:key
                                    (doc #f)
                                    (params #f)
                                    (enabled? #f))
  (rpc-validate-entry-common '%register-raw-rpc-method! registry method handler 3 doc params enabled?)
  (let ((entry (%make-rpc-method-entry method
                                       handler
                                       'raw
                                       (rpc-default-doc handler doc)
                                       params
                                       enabled?)))
    (rpc-registry-put-method! registry method entry)))

(define* (unregister-rpc-method! method #:key (registry (default-rpc-registry)))
  (rpc-assert-registry 'unregister-rpc-method! registry)
  (unless (valid-rpc-method? method)
    (raise-assertion-error 'unregister-rpc-method!
                           (format #f "invalid slash-namespaced RPC method: ~s" method)))
  (let ((box (%rpc-registry-state-box registry)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (call-with-values (lambda () (rpc-alist-remove (car cur) method))
          (lambda (new-methods removed?)
            (if (not removed?)
                #f
                (let ((next (cons new-methods (cdr cur))))
                  (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                      #t
                      (loop))))))))))

(define* (lookup-rpc-method method #:key (registry (default-rpc-registry)))
  (rpc-assert-registry 'lookup-rpc-method registry)
  (unless (symbol? method)
    (raise-assertion-error 'lookup-rpc-method
                           (format #f "method must be a symbol, got ~s" method)))
  (let* ((st (atomic-box-ref (%rpc-registry-state-box registry)))
         (hit (assq method (car st))))
    (and hit (cdr hit))))

(define* (register-rpc-notification! method handler
                                     #:key
                                     (registry (default-rpc-registry))
                                     (mode 'sync)
                                     (doc #f)
                                     (params #f)
                                     (enabled? #f))
  (unless (memq mode '(async sync))
    (raise-assertion-error 'register-rpc-notification!
                           (format #f "mode must be 'async or 'sync, got ~s" mode)))
  (rpc-validate-entry-common 'register-rpc-notification! registry method handler 2 doc params enabled?)
  (let ((entry (%make-rpc-notification-entry method
                                             handler
                                             mode
                                             (rpc-default-doc handler doc)
                                             params
                                             enabled?)))
    (rpc-registry-put-notification! registry method entry)))

(define* (%register-raw-rpc-notification! registry method handler
                                          #:key
                                          (doc #f)
                                          (params #f)
                                          (enabled? #f))
  (rpc-validate-entry-common '%register-raw-rpc-notification! registry method handler 3 doc params enabled?)
  (let ((entry (%make-rpc-notification-entry method
                                             handler
                                             'raw
                                             (rpc-default-doc handler doc)
                                             params
                                             enabled?)))
    (rpc-registry-put-notification! registry method entry)))

(define* (unregister-rpc-notification! method #:key (registry (default-rpc-registry)))
  (rpc-assert-registry 'unregister-rpc-notification! registry)
  (unless (valid-rpc-method? method)
    (raise-assertion-error 'unregister-rpc-notification!
                           (format #f "invalid slash-namespaced RPC method: ~s" method)))
  (let ((box (%rpc-registry-state-box registry)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (call-with-values (lambda () (rpc-alist-remove (cdr cur) method))
          (lambda (new-notifs removed?)
            (if (not removed?)
                #f
                (let ((next (cons (car cur) new-notifs)))
                  (if (eq? (atomic-box-compare-and-swap! box cur next) cur)
                      #t
                      (loop))))))))))

(define* (lookup-rpc-notification method #:key (registry (default-rpc-registry)))
  (rpc-assert-registry 'lookup-rpc-notification registry)
  (unless (symbol? method)
    (raise-assertion-error 'lookup-rpc-notification
                           (format #f "method must be a symbol, got ~s" method)))
  (let* ((st (atomic-box-ref (%rpc-registry-state-box registry)))
         (hit (assq method (cdr st))))
    (and hit (cdr hit))))

;;; --- Registry Introspection ---

(define (rpc-entry-enabled-for? enabled? server)
  (or (not enabled?)
      (not server)
      (and (false-if-exception (enabled? server)) #t)))

(define (rpc-active-method-entries registry server)
  (let ((methods (car (atomic-box-ref (%rpc-registry-state-box registry)))))
    (filter (lambda (p)
              (rpc-entry-enabled-for? (rpc-method-entry-enabled? (cdr p)) server))
            methods)))

(define (rpc-active-notification-entries registry server)
  (let ((notifs (cdr (atomic-box-ref (%rpc-registry-state-box registry)))))
    (filter (lambda (p)
              (rpc-entry-enabled-for? (rpc-notification-entry-enabled? (cdr p)) server))
            notifs)))

(define* (registered-rpc-methods #:key (registry (default-rpc-registry)) (server #f))
  (rpc-assert-registry 'registered-rpc-methods registry)
  (map car (rpc-active-method-entries registry server)))

(define* (registered-rpc-notifications #:key (registry (default-rpc-registry)) (server #f))
  (rpc-assert-registry 'registered-rpc-notifications registry)
  (map car (rpc-active-notification-entries registry server)))

(define (rpc-merge-sorted-symbols xs ys)
  (let loop ((a xs) (b ys) (acc '()))
    (cond
     ((null? a) (append (reverse acc) b))
     ((null? b) (append (reverse acc) a))
     ((eq? (car a) (car b))
      (loop (cdr a) (cdr b) (cons (car a) acc)))
     ((string<? (symbol->string (car a)) (symbol->string (car b)))
      (loop (cdr a) b (cons (car a) acc)))
     (else
      (loop a (cdr b) (cons (car b) acc))))))

(define* (rpc-registry-capabilities #:key (registry (default-rpc-registry)) (server #f))
  (rpc-assert-registry 'rpc-registry-capabilities registry)
  (rpc-merge-sorted-symbols
   (map car (rpc-active-method-entries registry server))
   (map car (rpc-active-notification-entries registry server))))

(define (rpc-params->wire params-spec)
  (if (not params-spec)
      '()
      (map (lambda (entry)
             `((name . ,(car entry))
               (required? . ,(cadr entry))
               (doc . ,(and (caddr entry)
                            (rpc-bound-wire-string (caddr entry)
                                                   %rpc-max-describe-param-doc-bytes)))))
           params-spec)))

(define* (rpc-registry-describe #:key (registry (default-rpc-registry)) (server #f))
  (rpc-assert-registry 'rpc-registry-describe registry)
  `((methods . ,(map (lambda (p)
                       (let* ((e (cdr p))
                              (m (rpc-method-entry-mode e)))
                         `((name . ,(rpc-method-entry-name e))
                           (mode . ,(if (eq? m 'raw) 'async m))
                           (doc . ,(and (rpc-method-entry-doc e)
                                        (rpc-bound-wire-string
                                         (rpc-method-entry-doc e)
                                         %rpc-max-describe-doc-bytes)))
                           (params . ,(rpc-params->wire (rpc-method-entry-params e))))))
                     (rpc-active-method-entries registry server)))
    (notifications . ,(map (lambda (p)
                             (let* ((e (cdr p))
                                    (m (rpc-notification-entry-mode e)))
                               `((name . ,(rpc-notification-entry-name e))
                                 (mode . ,(if (eq? m 'raw) 'sync m))
                                 (doc . ,(and (rpc-notification-entry-doc e)
                                              (rpc-bound-wire-string
                                               (rpc-notification-entry-doc e)
                                               %rpc-max-describe-doc-bytes)))
                                 (params . ,(rpc-params->wire
                                             (rpc-notification-entry-params e))))))
                           (rpc-active-notification-entries registry server)))))
