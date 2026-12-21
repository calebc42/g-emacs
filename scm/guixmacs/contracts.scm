;;; guixmacs --- Compile-time interface contracts & tolerant wire schemas
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs contracts)
  #:use-module ((srfi srfi-1) #:select (lset-difference))
  #:use-module (srfi srfi-9)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:export (<gm-contract>
            contract?
            contract-name
            contract-specs
            contract-operations
            contract-missing-ops
            <gm-implementation>
            implementation?
            implementation-name
            implementation-contract
            implements?
            contract-ref
            contract-invoke
            make-implementation
            register-contract-specs!
            lookup-contract-specs
            define-contract
            define-implementation
            <wire-schema>
            wire-schema?
            wire-schema-name
            wire-schema-version
            wire-schema-tags
            <wire-unknown>
            make-wire-unknown
            wire-unknown?
            wire-unknown-tag
            wire-unknown-payload
            define-wire-schema
            wire-encode
            wire-decode))

;;; --- Phase-invariant compile-time contract specs registry ---

(eval-when (expand load eval)
  (define %contract-specs-registry (make-hash-table 31))

  (define (register-contract-specs! name specs)
    (hashq-set! %contract-specs-registry name specs)
    specs)

  (define (lookup-contract-specs name)
    (hashq-ref %contract-specs-registry name))

  (define (formals->arity-spec formals)
    (let loop ((f formals) (n 0))
      (cond
       ((null? f) (cons n n))
       ((pair? f)
        (if (symbol? (car f))
            (loop (cdr f) (+ n 1))
            #f))
       ((symbol? f) (cons n #f))
       (else #f))))

  (define (find-duplicate-symbols syms)
    (let loop ((rest syms) (seen '()))
      (cond
       ((null? rest) #f)
       ((memq (car rest) seen) (car rest))
       (else (loop (cdr rest) (cons (car rest) seen))))))

  (define (arity-spec->string spec)
    (let ((lo (car spec))
          (hi (cdr spec)))
      (if hi
          (format #f "~a" lo)
          (format #f "~a+" lo)))))

;;; --- Runtime contract & implementation records ---

(define-record-type <gm-contract>
  (%make-contract name specs)
  contract?
  (name contract-name)
  (specs contract-specs))

(define-record-type <gm-implementation>
  (%make-implementation name contract vtable)
  implementation?
  (name implementation-name)
  (contract implementation-contract)
  (vtable implementation-vtable))

(define (contract-operations contract)
  (map car (contract-specs contract)))

(define (contract-missing-ops contract vtable-alist)
  (lset-difference eq?
                   (contract-operations contract)
                   (map car vtable-alist)))

(define (implements? impl contract)
  (and (implementation? impl)
       (contract? contract)
       (eq? (contract-name (implementation-contract impl))
            (contract-name contract))
       (null? (contract-missing-ops contract (implementation-vtable impl)))))

(define (proc-satisfies-arity? proc spec)
  (let ((arity (procedure-minimum-arity proc)))
    (if (not arity)
        #t
        (let ((req (car arity))
              (opt (cadr arity))
              (rest? (caddr arity))
              (lo (car spec))
              (hi (cdr spec)))
          (if hi
              (and (= req lo) (= opt 0) (not rest?))
              (and (= req lo) (= opt 0) rest?))))))

(define (make-implementation name contract vtable)
  (unless (contract? contract)
    (raise-exception
     (make-exception-with-message
      (format #f "make-implementation: expected contract, got ~s" contract))))
  (let* ((specs (contract-specs contract))
         (dup (find-duplicate-symbols (map car vtable))))
    (when dup
      (raise-exception
       (make-exception-with-message
        (format #f "implementation ~a: duplicate operation ~a" name dup))))
    (let ((missing (contract-missing-ops contract vtable)))
      (unless (null? missing)
        (raise-exception
         (make-exception-with-message
          (format #f "implementation ~a missing operations for ~a: ~s"
                  name (contract-name contract) missing)))))
    (for-each
     (lambda (entry)
       (let* ((op (car entry))
              (proc (cdr entry))
              (spec-entry (assq op specs)))
         (unless spec-entry
           (raise-exception
            (make-exception-with-message
             (format #f "implementation ~a defines unknown operation ~a for contract ~a"
                     name op (contract-name contract)))))
         (unless (procedure? proc)
           (raise-exception
            (make-exception-with-message
             (format #f "implementation ~a: operation ~a must be a procedure"
                     name op))))
         (unless (proc-satisfies-arity? proc (cdr spec-entry))
           (raise-exception
            (make-exception-with-message
             (format #f "implementation ~a: operation ~a arity does not match contract ~a (expected ~a)"
                     name op (contract-name contract)
                     (arity-spec->string (cdr spec-entry))))))))
     vtable)
    (%make-implementation name contract vtable)))

(define (contract-ref impl op)
  (unless (implementation? impl)
    (raise-exception
     (make-exception-with-message
      (format #f "contract-ref: expected implementation, got ~s" impl))))
  (let ((entry (assq op (implementation-vtable impl))))
    (if entry
        (cdr entry)
        (raise-exception
         (make-exception-with-message
          (format #f "contract-ref: operation ~a not found in ~a"
                  op (implementation-name impl)))))))

(define (contract-invoke impl op . args)
  (apply (contract-ref impl op) args))

;;; --- Compile-time expect/actual macros ---

(define-syntax define-contract
  (lambda (stx)
    (syntax-case stx ()
      ((_ name (op . formals) ...)
       (let* ((cname (syntax->datum #'name))
              (ops (syntax->datum #'(op ...)))
              (fms (syntax->datum #'(formals ...)))
              (dup (find-duplicate-symbols ops)))
         (unless (symbol? cname)
           (syntax-violation 'define-contract "contract name must be an identifier" stx #'name))
         (when dup
           (syntax-violation 'define-contract
                             (format #f "duplicate operation ~a in contract ~a" dup cname)
                             stx))
         (let ((specs
                (map (lambda (o f)
                       (let ((aspec (formals->arity-spec f)))
                         (unless aspec
                           (syntax-violation 'define-contract
                                             (format #f "invalid formals for operation ~a" o)
                                             stx))
                         (cons o aspec)))
                     ops fms)))
           (with-syntax ((specs-datum (datum->syntax stx specs)))
             #'(begin
                 (eval-when (expand load eval)
                   (register-contract-specs! 'name 'specs-datum))
                 (define name (%make-contract 'name 'specs-datum))))))))))

(define-syntax define-implementation
  (lambda (stx)
    (syntax-case stx ()
      ((_ impl-name contract-name ((op . formals) body1 body ...) ...)
       (let* ((iname (syntax->datum #'impl-name))
              (cname (syntax->datum #'contract-name))
              (ops (syntax->datum #'(op ...)))
              (fms (syntax->datum #'(formals ...)))
              (dup (find-duplicate-symbols ops))
              (specs (lookup-contract-specs cname)))
         (unless (symbol? iname)
           (syntax-violation 'define-implementation
                             "implementation name must be an identifier"
                             stx #'impl-name))
         (when dup
           (syntax-violation 'define-implementation
                             (format #f "duplicate operation ~a in implementation ~a" dup iname)
                             stx))
         (when specs
           (let ((missing (lset-difference eq? (map car specs) ops)))
             (unless (null? missing)
               (syntax-violation 'define-implementation
                                 (format #f "implementation ~a missing required operations for ~a: ~s"
                                         iname cname missing)
                                 stx)))
           (for-each
            (lambda (o f)
              (let ((spec-entry (assq o specs))
                    (actual (formals->arity-spec f)))
                (unless spec-entry
                  (syntax-violation 'define-implementation
                                    (format #f "unknown operation ~a for contract ~a" o cname)
                                    stx))
                (unless actual
                  (syntax-violation 'define-implementation
                                    (format #f "invalid formals for operation ~a" o)
                                    stx))
                (unless (equal? actual (cdr spec-entry))
                  (syntax-violation 'define-implementation
                                    (format #f "arity mismatch for ~a in ~a: expected ~a, got ~a"
                                            o iname
                                            (arity-spec->string (cdr spec-entry))
                                            (arity-spec->string actual))
                                    stx))))
            ops fms))
         #'(define impl-name
             (make-implementation
              'impl-name
              contract-name
              (list (cons 'op (lambda formals body1 body ...)) ...))))))))

;;; --- Forward-compatible tolerant wire schemas ---

(define-record-type <wire-schema>
  (%make-wire-schema name version tags)
  wire-schema?
  (name wire-schema-name)
  (version wire-schema-version)
  (tags wire-schema-tags))

(define-record-type <wire-unknown>
  (make-wire-unknown tag payload)
  wire-unknown?
  (tag wire-unknown-tag)
  (payload wire-unknown-payload))

(define-syntax define-wire-schema
  (lambda (stx)
    (syntax-case stx ()
      ((_ schema-name version (tag (field req? default) ...) ...)
       (let ((ver (syntax->datum #'version)))
         (unless (and (integer? ver) (exact? ver) (>= ver 0))
           (syntax-violation 'define-wire-schema
                             "schema version must be a non-negative exact integer"
                             stx #'version))
         #'(define schema-name
             (%make-wire-schema
              'schema-name
              version
              (list (cons 'tag (list (list 'field req? default) ...)) ...))))))))

(define (valid-field-alist? xs)
  (and (list? xs)
       (let loop ((rest xs))
         (or (null? rest)
             (and (pair? (car rest))
                  (symbol? (caar rest))
                  (loop (cdr rest)))))))

(define (normalize-fields op field-specs fields)
  (let loop ((specs field-specs) (acc '()))
    (if (null? specs)
        (ok (reverse acc))
        (let* ((spec (car specs))
               (fname (car spec))
               (required? (cadr spec))
               (default (caddr spec))
               (found (assq fname fields)))
          (cond
           (found
            (loop (cdr specs) (cons (cons fname (cdr found)) acc)))
           (required?
            (err (make-kernel-error op 22
                                    (format #f "missing required field ~a" fname))))
           (else
            (loop (cdr specs) (cons (cons fname default) acc))))))))

(define (wire-encode schema tag fields)
  (cond
   ((not (wire-schema? schema))
    (err (make-kernel-error 'wire-encode 22 "invalid wire schema")))
   ((not (symbol? tag))
    (err (make-kernel-error 'wire-encode 22 "wire tag must be a symbol")))
   ((not (valid-field-alist? fields))
    (err (make-kernel-error 'wire-encode 22 "wire fields must be a symbol alist")))
   (else
    (let ((tag-entry (assq tag (wire-schema-tags schema))))
      (if (not tag-entry)
          (err (make-kernel-error 'wire-encode 22
                                  (format #f "unknown wire tag ~a" tag)))
          (result-map
           (lambda (normalized)
             (list tag (wire-schema-version schema) normalized))
           (normalize-fields 'wire-encode (cdr tag-entry) fields)))))))

(define (wire-decode schema datum)
  (cond
   ((not (wire-schema? schema))
    (err (make-kernel-error 'wire-decode 22 "invalid wire schema")))
   ((not (and (list? datum)
              (= (length datum) 3)
              (symbol? (car datum))
              (integer? (cadr datum))
              (exact? (cadr datum))
              (valid-field-alist? (caddr datum))))
    (err (make-kernel-error 'wire-decode 22 "malformed wire frame")))
   (else
    (let* ((tag (car datum))
           (fields (caddr datum))
           (tag-entry (assq tag (wire-schema-tags schema))))
      (if (not tag-entry)
          (ok (make-wire-unknown tag fields))
          (result-map
           (lambda (normalized)
             (cons tag normalized))
           (normalize-fields 'wire-decode (cdr tag-entry) fields)))))))
