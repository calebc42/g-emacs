;;; guixmacs --- Explicit Result ADT and structured kernel errors
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs result)
  #:use-module (srfi srfi-9)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
  #:export (<gm-ok>
            ok
            ok?
            ok-value
            <gm-err>
            err
            err?
            err-error
            result?
            <kernel-error>
            make-kernel-error
            kernel-error?
            kernel-error-op
            kernel-error-errno
            kernel-error-message
            errno->kernel-error
            format-kernel-error
            &guixmacs-kernel-error
            guixmacs-kernel-error?
            guixmacs-kernel-error-detail
            raise-kernel-error
            raise-assertion-error
            result-map
            result-map-err
            result-and-then
            result-or-else
            result-unwrap-or
            result-unwrap!
            result-match))

(define-record-type <gm-ok>
  (ok value)
  ok?
  (value ok-value))

(define-record-type <gm-err>
  (err error)
  err?
  (error err-error))

(define (result? x)
  (or (ok? x) (err? x)))

(define-record-type <kernel-error>
  (make-kernel-error op errno message)
  kernel-error?
  (op kernel-error-op)
  (errno kernel-error-errno)
  (message kernel-error-message))

(define (errno->kernel-error op errno)
  (let ((code (if (< errno 0) (- errno) errno)))
    (make-kernel-error op code (gm-errno->string code))))

(define (format-kernel-error e)
  (format #f "~a failed (errno ~a): ~a"
          (kernel-error-op e)
          (kernel-error-errno e)
          (kernel-error-message e)))

(define &guixmacs-kernel-error
  (make-exception-type '&guixmacs-kernel-error &error '(kernel-error)))

(define %make-guixmacs-kernel-error
  (record-constructor &guixmacs-kernel-error))

(define guixmacs-kernel-error?
  (exception-predicate &guixmacs-kernel-error))

(define guixmacs-kernel-error-detail
  (exception-accessor &guixmacs-kernel-error
                      (record-accessor &guixmacs-kernel-error 'kernel-error)))

(define (raise-kernel-error detail)
  (let ((msg (if (kernel-error? detail)
                 (format-kernel-error detail)
                 (format #f "guixmacs error: ~s" detail))))
    (raise-exception
     (make-exception (%make-guixmacs-kernel-error detail)
                     (make-exception-with-message msg)))))

(define (raise-assertion-error who msg)
  (raise-exception
   (make-exception
    (make-assertion-failure)
    (make-exception-with-message
     (format #f "~a: ~a" who msg)))))

(define (assert-result who x)
  (unless (result? x)
    (raise-assertion-error who (format #f "expected result, got ~s" x))))

(define (result-map proc res)
  (assert-result 'result-map res)
  (if (ok? res)
      (ok (proc (ok-value res)))
      res))

(define (result-map-err proc res)
  (assert-result 'result-map-err res)
  (if (err? res)
      (err (proc (err-error res)))
      res))

(define (result-and-then res proc)
  (assert-result 'result-and-then res)
  (if (ok? res)
      (let ((next (proc (ok-value res))))
        (assert-result 'result-and-then next)
        next)
      res))

(define (result-or-else res proc)
  (assert-result 'result-or-else res)
  (if (err? res)
      (let ((next (proc (err-error res))))
        (assert-result 'result-or-else next)
        next)
      res))

(define (result-unwrap-or res default)
  (assert-result 'result-unwrap-or res)
  (if (ok? res)
      (ok-value res)
      default))

(define (result-unwrap! res)
  (assert-result 'result-unwrap! res)
  (if (ok? res)
      (ok-value res)
      (raise-kernel-error (err-error res))))

(define-syntax result-match
  (lambda (stx)
    (syntax-case stx ()
      ((_ expr ((tag1 var1) body1 body1* ...) ((tag2 var2) body2 body2* ...))
       (let ((t1 (syntax->datum #'tag1))
             (t2 (syntax->datum #'tag2)))
         (unless (identifier? #'var1)
           (syntax-violation 'result-match
                             "clause binding must be an identifier"
                             stx #'var1))
         (unless (identifier? #'var2)
           (syntax-violation 'result-match
                             "clause binding must be an identifier"
                             stx #'var2))
         (cond
          ((and (eq? t1 'ok) (eq? t2 'err))
           #'(let ((res expr))
               (cond
                ((ok? res)
                 (let ((var1 (ok-value res)))
                   body1 body1* ...))
                ((err? res)
                 (let ((var2 (err-error res)))
                   body2 body2* ...))
                (else
                 (raise-assertion-error
                  'result-match
                  (format #f "expected result, got ~s" res))))))
          ((and (eq? t1 'err) (eq? t2 'ok))
           #'(let ((res expr))
               (cond
                ((ok? res)
                 (let ((var2 (ok-value res)))
                   body2 body2* ...))
                ((err? res)
                 (let ((var1 (err-error res)))
                   body1 body1* ...))
                (else
                 (raise-assertion-error
                  'result-match
                  (format #f "expected result, got ~s" res))))))
          (else
           (syntax-violation 'result-match
                             "expected one (ok var) clause and one (err var) clause"
                             stx)))))
      (_
       (syntax-violation 'result-match
                         "expected (result-match expr ((ok var) body ...) ((err var) body ...)) with non-empty clause bodies"
                         stx)))))
