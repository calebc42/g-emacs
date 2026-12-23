;;; guixmacs --- Compile-time interface contracts & tolerant wire schemas
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs contracts)
  #:use-module ((srfi srfi-1) #:select (every any lset-difference))
  #:use-module (srfi srfi-9)
  #:use-module (system syntax)
  #:use-module ((guixmacs kernel raw) #:select (GM_EINVAL))
  #:use-module (guixmacs result)
  #:autoload (system vm program) (program? program-code program-free-variables)
  #:autoload (system vm debug) (find-program-arities
                                arity-nreq
                                arity-nopt
                                arity-has-rest?)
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
            procedure-accepts-arity?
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
            wire-unknown-version
            define-wire-schema
            wire-encode
            wire-decode))

;;; --- Phase-invariant compile-time contract records & helpers ---

(eval-when (expand load eval)
  (define-record-type <gm-contract>
    (%make-contract name specs)
    contract?
    (name contract-name)
    (specs contract-specs))

  (define %contract-specs-registry (make-hash-table 31))

  (define (register-contract-specs! key specs)
    (hash-set! %contract-specs-registry key specs)
    specs)

  (define (lookup-contract-specs key)
    (cond
     ((contract? key) (contract-specs key))
     ((hash-ref %contract-specs-registry key) => identity)
     ((symbol? key)
      (let ((var (module-variable (current-module) key)))
        (and var
             (variable-bound? var)
             (let ((val (variable-ref var)))
               (and (contract? val) (contract-specs val))))))
     (else #f)))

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
          (format #f "~a+" lo))))

  ;; Contravariant arity check for compile-time lambda formals:
  ;; ACTUAL satisfies EXPECTED if ACTUAL accepts every argument count
  ;; permitted by EXPECTED.
  (define (arity-spec-satisfies? actual expected)
    (let ((a-lo (car actual))
          (a-hi (cdr actual))
          (e-lo (car expected))
          (e-hi (cdr expected)))
      (if e-hi
          (and (<= a-lo e-lo)
               (or (not a-hi) (<= e-lo a-hi)))
          (and (not a-hi)
               (<= a-lo e-lo)))))

  (define (resolve-syntax-module m)
    (cond
     ((not m) (current-module))
     ((and (pair? m) (eq? (car m) 'public))
      (resolve-interface (cdr m)))
     ((and (pair? m) (eq? (car m) 'private))
      (resolve-module (cdr m)))
     ((pair? m)
      (resolve-module m))
     (else (current-module))))

  (define (resolve-contract-at-expand-time id)
    (let ((binding-type
           (call-with-values (lambda () (syntax-local-binding id))
             (lambda (type _val) type))))
      (if (eq? binding-type 'lexical)
          (values 'lexical #f)
          (let* ((sym (syntax->datum id))
                 (mod (resolve-syntax-module (syntax-module id)))
                 (var (and mod (module-variable mod sym))))
            (if (and var (variable-bound? var))
                (let ((val (variable-ref var)))
                  (if (contract? val)
                      (values 'contract (contract-specs val))
                      (values 'not-contract val)))
                (let ((reg (and (symbol? sym) (hash-ref %contract-specs-registry sym))))
                  (if reg
                      (values 'contract reg)
                      (values 'unknown #f)))))))))

;;; --- Runtime implementation records & multi-arity checking ---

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

(define (clause-accepts-n? cl n)
  (let ((req (car cl))
        (opt (cadr cl))
        (rest? (caddr cl)))
    (and (<= req n)
         (or rest? (<= n (+ req opt))))))

(define (clauses-cover-from? clauses lo)
  (let loop ((k lo))
    (let ((matching (filter (lambda (cl) (clause-accepts-n? cl k)) clauses)))
      (cond
       ((null? matching) #f)
       ((any caddr matching) #t)
       (else
        (let ((next-k (+ 1 (apply max (map (lambda (cl) (+ (car cl) (cadr cl)))
                                           matching)))))
          (if (<= next-k k)
              #f
              (loop next-k))))))))

;; Safely extract clauses from interpreted (ice-9 eval) lambda*/case-lambda
;; closures whose VM wrapper reports generic ((0 0 #t)) while carrying the
;; real clause metadata and alt chain in free variables.
(define (eval-closure-arities proc min-arity)
  (or (false-if-exception
       (let loop ((cur proc) (acc '()) (depth 0))
         (cond
          ((or (not cur) (> depth 64))
           (if (null? acc) #f (reverse acc)))
          ((not (program? cur))
           (let ((ma (procedure-minimum-arity cur)))
             (reverse (if ma (cons ma acc) acc))))
          (else
           (let* ((raw (find-program-arities (program-code cur)))
                  (mapped (and raw
                               (map (lambda (a)
                                      (list (arity-nreq a)
                                            (arity-nopt a)
                                            (arity-has-rest? a)))
                                    raw)))
                  (cur-min (procedure-minimum-arity cur)))
             (if (and mapped
                      (not (null? mapped))
                      (not (and (= (length mapped) 1)
                                (equal? (car mapped) '(0 0 #t))
                                cur-min
                                (not (equal? cur-min '(0 0 #t))))))
                 (reverse (append (reverse mapped) acc))
                 (let ((fvs (program-free-variables cur)))
                   (if (and (>= (length fvs) 8)
                            (integer? (list-ref fvs 0))
                            (integer? (list-ref fvs 3)))
                       (let* ((nreq (list-ref fvs 0))
                              (rest? (and (list-ref fvs 2) #t))
                              (nopt (list-ref fvs 3))
                              (alt (list-ref fvs 7))
                              (next-acc (cons (list nreq nopt rest?) acc)))
                         (if (procedure? alt)
                             (loop alt next-acc (+ depth 1))
                             (reverse next-acc)))
                       (if cur-min
                           (reverse (cons cur-min acc))
                           (if (null? acc) #f (reverse acc)))))))))))
      (list min-arity)))

(define (procedure-arity-clauses proc)
  (let ((min-a (procedure-minimum-arity proc)))
    (if (program? proc)
        (let* ((raw (find-program-arities (program-code proc)))
               (mapped (and raw
                            (map (lambda (a)
                                   (list (arity-nreq a)
                                         (arity-nopt a)
                                         (arity-has-rest? a)))
                                 raw))))
          (cond
           ((and mapped (not (null? mapped)))
            (if (and (= (length mapped) 1)
                     (equal? (car mapped) '(0 0 #t))
                     min-a
                     (not (equal? min-a '(0 0 #t))))
                (eval-closure-arities proc min-a)
                mapped))
           (min-a (list min-a))
           (else #f)))
        (and min-a (list min-a)))))

(define (proc-satisfies-arity? proc spec)
  (let ((clauses (procedure-arity-clauses proc)))
    (if (not clauses)
        #t
        (let ((lo (car spec))
              (hi (cdr spec)))
          (if hi
              (any (lambda (cl) (clause-accepts-n? cl lo)) clauses)
              (clauses-cover-from? clauses lo))))))

(define (procedure-accepts-arity? proc n)
  (unless (procedure? proc)
    (raise-assertion-error 'procedure-accepts-arity?
                           (format #f "expected procedure, got ~s" proc)))
  (unless (and (integer? n) (exact? n) (>= n 0))
    (raise-assertion-error 'procedure-accepts-arity?
                           (format #f "expected non-negative exact integer, got ~s" n)))
  (proc-satisfies-arity? proc (cons n n)))

(define (implements? impl contract)
  (and (implementation? impl)
       (contract? contract)
       (eq? (implementation-contract impl) contract)
       (let ((vtable (implementation-vtable impl))
             (specs (contract-specs contract)))
         (and (null? (contract-missing-ops contract vtable))
              (every (lambda (spec-entry)
                       (let ((entry (assq (car spec-entry) vtable)))
                         (and entry
                              (procedure? (cdr entry))
                              (proc-satisfies-arity? (cdr entry) (cdr spec-entry)))))
                     specs)))))

(define (make-implementation name contract vtable)
  (unless (contract? contract)
    (raise-assertion-error
     'make-implementation
     (format #f "expected contract, got ~s" contract)))
  (let* ((specs (contract-specs contract))
         (dup (find-duplicate-symbols (map car vtable))))
    (when dup
      (raise-assertion-error
       'make-implementation
       (format #f "implementation ~a: duplicate operation ~a" name dup)))
    (let ((missing (contract-missing-ops contract vtable)))
      (unless (null? missing)
        (raise-assertion-error
         'make-implementation
         (format #f "implementation ~a missing operations for ~a: ~s"
                 name (contract-name contract) missing))))
    (for-each
     (lambda (entry)
       (let* ((op (car entry))
              (proc (cdr entry))
              (spec-entry (assq op specs)))
         (unless spec-entry
           (raise-assertion-error
            'make-implementation
            (format #f "implementation ~a defines unknown operation ~a for contract ~a"
                    name op (contract-name contract))))
         (unless (procedure? proc)
           (raise-assertion-error
            'make-implementation
            (format #f "implementation ~a: operation ~a must be a procedure"
                    name op)))
         (unless (proc-satisfies-arity? proc (cdr spec-entry))
           (raise-assertion-error
            'make-implementation
            (format #f "implementation ~a: operation ~a arity does not match contract ~a (expected ~a)"
                    name op (contract-name contract)
                    (arity-spec->string (cdr spec-entry)))))))
     vtable)
    (%make-implementation name contract vtable)))

(define (contract-ref impl op)
  (unless (implementation? impl)
    (raise-assertion-error
     'contract-ref
     (format #f "expected implementation, got ~s" impl)))
  (let ((entry (assq op (implementation-vtable impl))))
    (if entry
        (cdr entry)
        (raise-assertion-error
         'contract-ref
         (format #f "operation ~a not found in ~a"
                 op (implementation-name impl))))))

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
             #'(eval-when (expand load eval)
                 (define name (%make-contract 'name 'specs-datum))))))))))

(define-syntax define-implementation
  (lambda (stx)
    (syntax-case stx ()
      ((_ impl-name contract-name ((op . formals) body1 body ...) ...)
       (let* ((iname (syntax->datum #'impl-name))
              (cname (syntax->datum #'contract-name))
              (ops (syntax->datum #'(op ...)))
              (fms (syntax->datum #'(formals ...)))
              (dup (find-duplicate-symbols ops)))
         (unless (symbol? iname)
           (syntax-violation 'define-implementation
                             "implementation name must be an identifier"
                             stx #'impl-name))
         (unless (symbol? cname)
           (syntax-violation 'define-implementation
                             "contract name must be an identifier"
                             stx #'contract-name))
         (when dup
           (syntax-violation 'define-implementation
                             (format #f "duplicate operation ~a in implementation ~a" dup iname)
                             stx))
         (call-with-values (lambda () (resolve-contract-at-expand-time #'contract-name))
           (lambda (status payload)
             (case status
               ((not-contract)
                (syntax-violation 'define-implementation
                                  (format #f "~a is not a contract (bound to ~s)" cname payload)
                                  stx #'contract-name))
               ((contract)
                (let ((missing (lset-difference eq? (map car payload) ops)))
                  (unless (null? missing)
                    (syntax-violation 'define-implementation
                                      (format #f "implementation ~a missing required operations for ~a: ~s"
                                              iname cname missing)
                                      stx)))
                (for-each
                 (lambda (o f)
                   (let ((spec-entry (assq o payload))
                         (actual (formals->arity-spec f)))
                     (unless spec-entry
                       (syntax-violation 'define-implementation
                                         (format #f "unknown operation ~a for contract ~a" o cname)
                                         stx))
                     (unless actual
                       (syntax-violation 'define-implementation
                                         (format #f "invalid formals for operation ~a" o)
                                         stx))
                     (unless (arity-spec-satisfies? actual (cdr spec-entry))
                       (syntax-violation 'define-implementation
                                         (format #f "arity mismatch for ~a in ~a: expected ~a, got ~a"
                                                 o iname
                                                 (arity-spec->string (cdr spec-entry))
                                                 (arity-spec->string actual))
                                         stx))))
                 ops fms)))))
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
  (%make-wire-unknown tag payload version)
  wire-unknown?
  (tag wire-unknown-tag)
  (payload wire-unknown-payload)
  (version wire-unknown-version))

(define* (make-wire-unknown tag payload #:optional (version #f))
  (%make-wire-unknown tag payload version))

(define-syntax define-wire-schema
  (lambda (stx)
    (syntax-case stx ()
      ((_ schema-name version (tag (field req? default) ...) ...)
       (let* ((sname (syntax->datum #'schema-name))
              (ver (syntax->datum #'version))
              (tags (syntax->datum #'(tag ...)))
              (field-lists (syntax->datum #'((field ...) ...)))
              (req-lists (syntax->datum #'((req? ...) ...))))
         (unless (symbol? sname)
           (syntax-violation 'define-wire-schema
                             "schema name must be an identifier"
                             stx #'schema-name))
         (unless (and (integer? ver) (exact? ver) (>= ver 0))
           (syntax-violation 'define-wire-schema
                             "schema version must be a non-negative exact integer"
                             stx #'version))
         (for-each
          (lambda (t)
            (unless (symbol? t)
              (syntax-violation 'define-wire-schema
                                (format #f "wire tag must be an identifier, got ~s" t)
                                stx)))
          tags)
         (let ((dup-tag (find-duplicate-symbols tags)))
           (when dup-tag
             (syntax-violation 'define-wire-schema
                               (format #f "duplicate wire tag ~a in schema ~a" dup-tag sname)
                               stx)))
         (for-each
          (lambda (t fields reqs)
            (for-each
             (lambda (f)
               (unless (symbol? f)
                 (syntax-violation 'define-wire-schema
                                   (format #f "wire field must be an identifier in tag ~a, got ~s" t f)
                                   stx)))
             fields)
            (let ((dup-field (find-duplicate-symbols fields)))
              (when dup-field
                (syntax-violation 'define-wire-schema
                                  (format #f "duplicate wire field ~a in tag ~a" dup-field t)
                                  stx)))
            (for-each
             (lambda (f r)
               (unless (boolean? r)
                 (syntax-violation 'define-wire-schema
                                   (format #f "required? flag for field ~a in tag ~a must be boolean, got ~s" f t r)
                                   stx)))
             fields reqs))
          tags field-lists req-lists)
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
            (err (make-kernel-error op GM_EINVAL
                                    (format #f "missing required field ~a" fname))))
           (else
            (loop (cdr specs) (cons (cons fname default) acc))))))))

(define (wire-encode schema tag fields)
  (cond
   ((not (wire-schema? schema))
    (err (make-kernel-error 'wire-encode GM_EINVAL "invalid wire schema")))
   ((not (symbol? tag))
    (err (make-kernel-error 'wire-encode GM_EINVAL "wire tag must be a symbol")))
   ((not (valid-field-alist? fields))
    (err (make-kernel-error 'wire-encode GM_EINVAL "wire fields must be a symbol alist")))
   (else
    (let ((tag-entry (assq tag (wire-schema-tags schema))))
      (if (not tag-entry)
          (err (make-kernel-error 'wire-encode GM_EINVAL
                                  (format #f "unknown wire tag ~a" tag)))
          (let* ((field-specs (cdr tag-entry))
                 (dup (find-duplicate-symbols (map car fields)))
                 (unknown (any (lambda (pair)
                                 (and (not (assq (car pair) field-specs))
                                      (car pair)))
                               fields)))
            (cond
             (dup
              (err (make-kernel-error 'wire-encode GM_EINVAL
                                      (format #f "duplicate wire field ~a for tag ~a"
                                              dup tag))))
             (unknown
              (err (make-kernel-error 'wire-encode GM_EINVAL
                                      (format #f "unknown wire field ~a for tag ~a"
                                              unknown tag))))
             (else
              (result-map
               (lambda (normalized)
                 (list tag (wire-schema-version schema) normalized))
               (normalize-fields 'wire-encode field-specs fields))))))))))

(define* (wire-decode schema datum
                      #:key (strict-version? #f) (min-version 0) (max-version #f))
  (unless (and (integer? min-version) (exact? min-version) (>= min-version 0))
    (raise-assertion-error
     'wire-decode
     (format #f "min-version must be a non-negative exact integer, got ~s"
             min-version)))
  (when max-version
    (unless (and (integer? max-version) (exact? max-version) (>= max-version min-version))
      (raise-assertion-error
       'wire-decode
       (format #f "max-version must be an exact integer >= min-version (~a), got ~s"
               min-version max-version))))
  (cond
   ((not (wire-schema? schema))
    (err (make-kernel-error 'wire-decode GM_EINVAL "invalid wire schema")))
   ((not (and (list? datum)
              (= (length datum) 3)
              (symbol? (car datum))
              (integer? (cadr datum))
              (exact? (cadr datum))
              (>= (cadr datum) 0)
              (valid-field-alist? (caddr datum))))
    (err (make-kernel-error 'wire-decode GM_EINVAL "malformed wire frame")))
   (else
    (let* ((tag (car datum))
           (ver (cadr datum))
           (fields (caddr datum))
           (expected-ver (wire-schema-version schema)))
      (cond
       ((and strict-version? (not (= ver expected-ver)))
        (err (make-kernel-error 'wire-decode GM_EINVAL
                                (format #f "wire version mismatch: expected ~a, got ~a"
                                        expected-ver ver))))
       ((or (< ver min-version) (and max-version (> ver max-version)))
        (err (make-kernel-error 'wire-decode GM_EINVAL
                                (format #f "wire version ~a out of accepted range" ver))))
       (else
        (let ((tag-entry (assq tag (wire-schema-tags schema))))
          (if (not tag-entry)
              (ok (make-wire-unknown tag fields ver))
              (result-map
               (lambda (normalized)
                 (cons tag normalized))
               (normalize-fields 'wire-decode (cdr tag-entry) fields))))))))))
