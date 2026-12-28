;;; guixmacs --- define-composable Macro Compiler & Seam-2 31-Bit Group Keys (M2B)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements the compile-time Compose macro layer:
;;;   - Seam 2: Hot-reload-safe deterministic 31-bit outer & inner group keys
;;;             (SplitMix64 over UTF-8, independent of Guile's internal symbol-hash)
;;;   - Dual-Guile 3.0.11 & 4.0 Whippet compatibility (syntax-source alist vs vector,
;;;     identifier-guarded syntax-module, shared-closure syntax-parameterize ordinal)
;;;   - First-class 2-clause case-lambda define-composable with 61-bit fixnum $changed
;;;     preamble (0..30 params) + >30 param fallback + 0-alloc skip fast path (INV-CMP4)
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers

(define-module (guixmacs compose macros)
  #:use-module ((srfi srfi-1) #:select (every iota))
  #:use-module (system syntax)
  #:use-module (rnrs bytevectors)
  #:use-module (guixmacs util)
  #:use-module (guixmacs compose snapshot)
  #:use-module (guixmacs compose slot-table)
  #:use-module (guixmacs compose changelist)
  #:use-module (guixmacs compose runtime)
  #:export (;; Seam-2 compile-time hashing & dual-Guile syntax helpers
            compute-outer-group-key
            compute-inner-group-key
            syntax-source-line+col
            canonical-composable-module-name
            ;; Syntax parameter & composable compiler macros
            %current-composer
            define-composable
            call-composable
            ;; Inner Compose macro hooks
            remember
            disposable-effect
            launched-effect
            side-effect
            with-key
            with-replace-group
            composable-if
            emit-node
            with-composition-locals
            current-composition-local)
  #:re-export (composable-procedure-key))

;;; ============================================================================
;;; 1. Seam-2 Deterministic 31-Bit SplitMix64 Hashing (Expand + Load + Eval)
;;; ============================================================================

(eval-when (expand load eval)
  (define (syntax->list stx)
    (syntax-case stx ()
      (() '())
      ((x . rest) (cons #'x (syntax->list #'rest)))))

  (define %u64-mask #xffffffffffffffff)

  (define (splitmix64 x)
    (let* ((z (logand (+ x #x9e3779b97f4a7c15) %u64-mask))
           (z (logand (* (logxor z (ash z -30)) #xbf58476d1ce4e5b9) %u64-mask))
           (z (logand (* (logxor z (ash z -27)) #x94d049bb133111eb) %u64-mask)))
      (logand (logxor z (ash z -31)) %u64-mask)))

  (define (mix-utf8-string h str)
    (let* ((bv (string->utf8 str))
           (len (bytevector-length bv)))
      (let loop ((i 0) (acc (splitmix64 (logxor h len))))
        (if (>= i len)
            acc
            (loop (+ i 1)
                  (splitmix64 (logxor acc (+ (* i 131) (bytevector-u8-ref bv i)))))))))

  (define (fold-hash31 h64)
    (let ((h31 (logand (logxor (ash h64 -32) h64) #x7fffffff)))
      (if (= h31 0) 1 h31)))

  (define (syntax-source-line+col stx)
    (let ((src (false-if-exception (syntax-source stx))))
      (cond
       ((not src) (cons 0 0))
       ((vector? src)
        ;; Guile 4.0 Whippet: #(filename line column)
        (cons (or (and (>= (vector-length src) 2) (vector-ref src 1)) 0)
              (or (and (>= (vector-length src) 3) (vector-ref src 2)) 0)))
       ((pair? src)
        ;; Guile 3.0.11: ((filename . ...) (line . L) (column . C))
        (cons (or (assq-ref src 'line) 0)
              (or (assq-ref src 'column) 0)))
       (else (cons 0 0)))))

  (define (canonical-composable-module-name name-id)
    (let* ((raw (if (identifier? name-id)
                    (false-if-exception (syntax-module name-id))
                    #f))
           (unwrapped
            (cond
             ((not raw) #f)
             ((module? raw) (module-name raw))
             ((and (pair? raw)
                   (memq (car raw) '(public private hygiene primitive))
                   (pair? (cdr raw))
                   (every symbol? (cdr raw)))
              (cdr raw))
             ((and (pair? raw) (every symbol? raw))
              raw)
             (else #f))))
      (or unwrapped
          (let ((cm (current-module)))
            (if cm (module-name cm) '(guile-user))))))

  (define (compute-outer-group-key mod-name sym)
    (let* ((h0 #x6a09e667f3bcc908)
           (h1 (let loop ((ms (if (pair? mod-name) mod-name (list mod-name))) (acc h0))
                 (if (null? ms)
                     acc
                     (loop (cdr ms)
                           (mix-utf8-string (splitmix64 (logxor acc #x2f))
                                            (symbol->string (car ms)))))))
           (h2 (mix-utf8-string (splitmix64 (logxor h1 #x3a3a))
                                (symbol->string sym))))
      (fold-hash31 h2)))

  (define (compute-inner-group-key outer-key head-sym ordinal)
    (let* ((h0 (splitmix64 (logxor #xbb67ae8584caa73b outer-key)))
           (h1 (mix-utf8-string h0 (symbol->string head-sym)))
           (h2 (splitmix64 (logxor h1 (+ ordinal 1)))))
      (fold-hash31 h2)))

  (define %sourceless-site-counter (vector 0))

  (define (next-sourceless-site-ordinal!)
    (let ((n (+ (vector-ref %sourceless-site-counter 0) 1)))
      (vector-set! %sourceless-site-counter 0 n)
      n)))

;;; ============================================================================
;;; 2. Syntax Parameters (%current-composer & %next-inner-site-key)
;;; ============================================================================

(define-syntax-parameter %current-composer
  (lambda (stx)
    (syntax-case stx ()
      ((_) #'(current-composer))
      (_   #'(current-composer)))))

(define-syntax-parameter %next-inner-site-key
  (lambda (stx)
    (syntax-case stx ()
      ((_ head-sym)
       ;; Outside define-composable, syntax-rules templates in macros.scm carry
       ;; macros.scm's own source line/col rather than the call site's, so assign
       ;; a distinct monotonic expand-time ordinal for each expansion (F-13).
       (datum->syntax stx
         (compute-inner-group-key 0 (syntax->datum #'head-sym)
                                  (next-sourceless-site-ordinal!)))))))

;;; ============================================================================
;;; 3. define-composable & call-composable (61-bit $changed + 0-alloc Skip)
;;; ============================================================================

(define-syntax define-composable
  (lambda (stx)
    (define (build-fast-body name-stx params-list body-stxs outer-key def-line c-id chg-id)
      (let* ((n (length params-list))
             (body-runner
              (with-syntax ((c c-id)
                            (okey (datum->syntax stx outer-key))
                            (dline (datum->syntax stx def-line))
                            ((b ...) body-stxs))
                #'(syntax-parameterize
                      ((%current-composer
                        (lambda (s)
                          (syntax-case s ()
                            ((_) (syntax c))
                            (_   (syntax c)))))
                       (%next-inner-site-key
                        (let ((box (vector okey dline 0)))
                          (lambda (s)
                            (syntax-case s ()
                              ((_ head-sym)
                               (let ((ord (vector-ref box 2)))
                                 (vector-set! box 2 (+ ord 1))
                                 (datum->syntax
                                  s
                                  (compute-inner-group-key
                                   (vector-ref box 0)
                                   (syntax->datum (syntax head-sym))
                                   ord)))))))))
                    b ...))))
        (if (<= n 30)
            ;; 61-bit unboxed fixnum $changed path (0..30 parameters, zero set! locals!).
            (let* ((indices (iota n))
                   (d-ids (map (lambda (i)
                                 (datum->syntax stx (string->symbol (format #f "$d~a" i))))
                               (iota (+ n 1))))
                   (d0-id (car d-ids))
                   (dfinal-id (car (reverse d-ids)))
                   (dirty-mask
                    (let lp ((is indices) (m 1))
                      (if (null? is)
                          m
                          (lp (cdr is) (logior m (ash 2 (+ 1 (* (car is) 2))))))))
                   (same-mask
                    (let lp ((is indices) (m 1))
                      (if (null? is)
                          m
                          (lp (cdr is) (logior m (ash 1 (+ 1 (* (car is) 2))))))))
                   (param-bindings
                    (map (lambda (i p prev-d next-d)
                           (let* ((shift (+ 1 (* i 2)))
                                  (unch-bit (ash 1 shift))
                                  (diff-bit (ash 2 shift)))
                             (with-syntax ((c c-id)
                                           (chg chg-id)
                                           (pv p)
                                           (pd prev-d)
                                           (nd next-d)
                                           (neg-shift (datum->syntax stx (- shift)))
                                           (ub (datum->syntax stx unch-bit))
                                           (db (datum->syntax stx diff-bit)))
                               #'(nd (if $ins?
                                         (begin
                                           (composer-init-param-slot! c pv)
                                           (logior pd db))
                                         (let (($st (logand (ash chg neg-shift) 3))
                                               ($old (composer-read-next-slot! c)))
                                           (cond
                                            ((= $st 1) (logior pd ub))
                                            ((= $st 2) (logior pd db))
                                            ((equal? pv $old) (logior pd ub))
                                            (else (logior pd db)))))))))
                         indices params-list (list-head d-ids n) (cdr d-ids)))
                   (sync-stmts
                    (map (lambda (i p)
                           (let ((diff-bit (ash 2 (+ 1 (* i 2)))))
                             (with-syntax ((c c-id)
                                           (df dfinal-id)
                                           (pv p)
                                           (idx (datum->syntax stx i))
                                           (db (datum->syntax stx diff-bit)))
                               #'(when (not (= (logand df db) 0))
                                   (composer-update-current-param-slot! c idx pv)))))
                         indices params-list)))
              (with-syntax ((name name-stx)
                            (c c-id)
                            (chg chg-id)
                            (okey (datum->syntax stx outer-key))
                            (n-lit (datum->syntax stx n))
                            (d0 d0-id)
                            (df dfinal-id)
                            (dmask (datum->syntax stx dirty-mask))
                            (smask (datum->syntax stx same-mask))
                            ((p ...) params-list)
                            ((pbind ...) param-bindings)
                            ((sync ...) sync-stmts)
                            (body body-runner))
                #'(begin
                    (composer-start-restart-group! c okey n-lit)
                    (let* (($ins? (composer-inserting? c))
                           (d0 (logand chg 1))
                           pbind ...)
                      (if (and (not $ins?)
                               (= (logand df dmask) 0)
                               (composer-can-skip-restart-group? c))
                          (composer-skip-current-group! c)
                          (begin
                            (unless $ins?
                              sync ...
                              #t)
                            (call-with-values
                              (lambda ()
                                (composer-run-observed-scope! c (lambda () body)))
                              (lambda ($res $start-ni $scope)
                                (composer-end-restart-group!
                                 c $start-ni $scope
                                 (lambda ($rc)
                                   (if (eqv? (procedure-property name 'guixmacs-composable-arity) n-lit)
                                       (name $rc p ... smask)
                                       (composer-escalate-arity-mismatch! $rc $scope))))
                                $res))))))))
            ;; > 30 parameters fallback (sequential slot comparison, zero bignum shifts).
            (with-syntax ((name name-stx)
                          (c c-id)
                          (chg chg-id)
                          (okey (datum->syntax stx outer-key))
                          (n-lit (datum->syntax stx n))
                          ((p ...) params-list)
                          (body body-runner))
              #'(begin
                  (composer-start-restart-group! c okey n-lit)
                  (let* (($ins? (composer-inserting? c))
                         ($changed? (composer-check-params-gt30!
                                     c (not (= (logand chg 1) 0)) (vector p ...))))
                    (if (and (not $ins?)
                             (not $changed?)
                             (composer-can-skip-restart-group? c))
                        (composer-skip-current-group! c)
                        (call-with-values
                          (lambda ()
                            (composer-run-observed-scope! c (lambda () body)))
                          (lambda ($res $start-ni $scope)
                            (composer-end-restart-group!
                             c $start-ni $scope
                             (lambda ($rc)
                               (if (eqv? (procedure-property name 'guixmacs-composable-arity) n-lit)
                                   (name $rc p ... 1)
                                   (composer-escalate-arity-mismatch! $rc $scope))))
                            $res)))))))))
    (syntax-case stx ()
      ((_ (name p ...) doc body1 body2 ...)
       (and (identifier? #'name) (string? (syntax->datum #'doc)))
       (let* ((mod-name (canonical-composable-module-name #'name))
              (sym (syntax->datum #'name))
              (outer-key (compute-outer-group-key mod-name sym))
              (def-line (car (syntax-source-line+col #'name)))
              (params (syntax->list #'(p ...)))
              (n (length params))
              (c-id #'$composer)
              (chg-id #'$changed)
              (fast-body (build-fast-body #'name params (syntax->list #'(body1 body2 ...))
                                          outer-key def-line c-id chg-id)))
         (with-syntax ((c c-id) (chg chg-id) (fbody fast-body)
                       (n-lit (datum->syntax stx n))
                       (okey-lit (datum->syntax stx outer-key)))
           #'(define name
               (let (($proc
                      (case-lambda
                        ((p ...)
                         (name (current-composer) p ... 0))
                        ((c p ... chg)
                         fbody))))
                 (set-procedure-property! $proc 'documentation doc)
                 (set-procedure-property! $proc 'guixmacs-composable-arity n-lit)
                 (set-procedure-property! $proc 'guixmacs-composable-key okey-lit)
                 $proc)))))
      ((_ (name p ...) body1 body2 ...)
       (identifier? #'name)
       (let* ((mod-name (canonical-composable-module-name #'name))
              (sym (syntax->datum #'name))
              (outer-key (compute-outer-group-key mod-name sym))
              (def-line (car (syntax-source-line+col #'name)))
              (params (syntax->list #'(p ...)))
              (n (length params))
              (c-id #'$composer)
              (chg-id #'$changed)
              (fast-body (build-fast-body #'name params (syntax->list #'(body1 body2 ...))
                                          outer-key def-line c-id chg-id)))
         (with-syntax ((c c-id) (chg chg-id) (fbody fast-body)
                       (n-lit (datum->syntax stx n))
                       (okey-lit (datum->syntax stx outer-key)))
           #'(define name
               (let (($proc
                      (case-lambda
                        ((p ...)
                         (name (current-composer) p ... 0))
                        ((c p ... chg)
                         fbody))))
                 (set-procedure-property! $proc 'guixmacs-composable-arity n-lit)
                 (set-procedure-property! $proc 'guixmacs-composable-key okey-lit)
                 $proc))))))))

(define-syntax call-composable
  (syntax-rules ()
    ((_ fn arg ...)
     (fn (%current-composer) arg ... 0))))

;;; ============================================================================
;;; 4. Inner Compose Macro Hooks
;;; ============================================================================

(define-syntax remember
  (syntax-rules ()
    ((_ #:keys (k ...) body1 body2 ...)
     (composer-remember! (%current-composer)
                         (%next-inner-site-key remember)
                         (list k ...)
                         (lambda () body1 body2 ...)))
    ((_ #:key k body1 body2 ...)
     (composer-remember! (%current-composer)
                         (%next-inner-site-key remember)
                         (list k)
                         (lambda () body1 body2 ...)))
    ((_ expr)
     (composer-remember! (%current-composer)
                         (%next-inner-site-key remember)
                         'no-keys
                         (lambda () expr)))
    ((_ (k ...) body1 body2 ...)
     (composer-remember! (%current-composer)
                         (%next-inner-site-key remember)
                         (list k ...)
                         (lambda () body1 body2 ...)))))

(define-syntax disposable-effect
  (syntax-rules ()
    ((_ (k ...) body1 body2 ...)
     (disposable-effect! (%current-composer)
                         (%next-inner-site-key disposable-effect)
                         (list k ...)
                         (lambda () body1 body2 ...)))))

(define-syntax launched-effect
  (syntax-rules ()
    ((_ (k ...) proc-expr)
     (launched-effect! (%current-composer)
                       (%next-inner-site-key launched-effect)
                       (list k ...)
                       proc-expr))))

(define-syntax side-effect
  (syntax-rules ()
    ((_ body1 body2 ...)
     (side-effect! (%current-composer)
                   (lambda () body1 body2 ...)))))

(define-syntax with-key
  (syntax-rules ()
    ((_ key-expr body1 body2 ...)
     (composer-with-movable-group! (%current-composer)
                                   (%next-inner-site-key with-key)
                                   key-expr
                                   (lambda () body1 body2 ...)))))

(define-syntax with-replace-group
  (syntax-rules ()
    ((_ body1 body2 ...)
     (let* (($c (%current-composer))
            ($ni (composer-start-replace-group! $c (%next-inner-site-key with-replace-group)))
            ($res (begin body1 body2 ...)))
       (composer-end-replace-group! $c $ni)
       $res))))

(define-syntax composable-if
  (syntax-rules ()
    ((_ test-expr then-expr)
     (let (($c (%current-composer)))
       (if test-expr
           (let* (($ni (composer-start-replace-group! $c (%next-inner-site-key composable-if-then)))
                  ($res then-expr))
             (composer-end-replace-group! $c $ni)
             $res)
           (let (($ni (composer-start-replace-group! $c (%next-inner-site-key composable-if-else))))
             (composer-end-replace-group! $c $ni)
             #f))))
    ((_ test-expr then-expr else-expr)
     (let (($c (%current-composer)))
       (if test-expr
           (let* (($ni (composer-start-replace-group! $c (%next-inner-site-key composable-if-then)))
                  ($res then-expr))
             (composer-end-replace-group! $c $ni)
             $res)
           (let* (($ni (composer-start-replace-group! $c (%next-inner-site-key composable-if-else)))
                  ($res else-expr))
             (composer-end-replace-group! $c $ni)
             $res))))))

(define-syntax emit-node
  (lambda (stx)
    (syntax-case stx ()
      ((_ factory-thunk ((updater val-expr) ...))
       (let* ((pcount (length (syntax->list #'(val-expr ...))))
              (sig (string->symbol (format #f "emit-node:~a:~s"
                                           pcount (syntax->datum #'factory-thunk)))))
         (with-syntax ((tag (datum->syntax stx sig)))
           #'(composer-emit-node! (%current-composer)
                                  (%next-inner-site-key tag)
                                  factory-thunk
                                  (list (cons updater val-expr) ...)
                                  #f))))
      ((_ factory-thunk ((updater val-expr) ...) child1 child2 ...)
       (let* ((pcount (length (syntax->list #'(val-expr ...))))
              (sig (string->symbol (format #f "emit-node:~a:~s"
                                           pcount (syntax->datum #'factory-thunk)))))
         (with-syntax ((tag (datum->syntax stx sig)))
           #'(composer-emit-node! (%current-composer)
                                  (%next-inner-site-key tag)
                                  factory-thunk
                                  (list (cons updater val-expr) ...)
                                  (lambda () child1 child2 ...))))))))

(define-syntax with-composition-locals
  (syntax-rules ()
    ((_ ((loc-expr val-expr) ...) body1 body2 ...)
     (composer-provide-locals! (%current-composer)
                               (%next-inner-site-key with-composition-locals)
                               (list (cons loc-expr val-expr) ...)
                               (lambda () body1 body2 ...)))))

(define-syntax current-composition-local
  (syntax-rules ()
    ((_ loc-expr)
     (composer-current-local (%current-composer) loc-expr))))
