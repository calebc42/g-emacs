;;; guixmacs --- Shared SRFI-64 test runner & filesystem/assertion helpers
;;; SPDX-License-Identifier: GPL-3.0-or-later

;;; --- Clean SRFI-64 runner (no *.log files in CWD, explicit exit status) ---

(define (make-clean-runner)
  (let ((r (test-runner-null)))
    (test-runner-on-group-begin!
     r
     (lambda (_runner suite-name _count)
       (format #t "[GROUP] ~a~%" suite-name)))
    (test-runner-on-test-end!
     r
     (lambda (runner)
       (let ((kind (test-result-kind runner)))
         (when (memq kind '(fail xpass))
           (format (current-error-port)
                   "[~a] ~a: ~s~%"
                   (string-upcase (symbol->string kind))
                   (test-runner-test-name runner)
                   (test-result-alist runner))))))
    (test-runner-on-final!
     r
     (lambda (runner)
       (format #t "SRFI-64 summary: ~a passed, ~a failed, ~a xpass, ~a skipped~%"
               (test-runner-pass-count runner)
               (test-runner-fail-count runner)
               (test-runner-xpass-count runner)
               (test-runner-skip-count runner))))
    r))

(test-runner-factory make-clean-runner)

(define (finish-test-suite! suite-name)
  (let* ((runner (test-runner-current))
         (fails (+ (test-runner-fail-count runner)
                   (test-runner-xpass-count runner))))
    (test-end suite-name)
    (exit (if (= fails 0) 0 1))))

;;; --- Common exception, filesystem & bytevector test helpers ---

(define (raises-assertion? thunk)
  (with-exception-handler
    (lambda (ex)
      (and (error? ex)
           (assertion-failure? ex)
           (exception-with-message? ex)))
    (lambda ()
      (thunk)
      #f)
    #:unwind? #t))

(define (raises-any? thunk)
  (with-exception-handler
    (lambda (_ex) #t)
    (lambda ()
      (thunk)
      #f)
    #:unwind? #t))

(define (make-temp-dir prefix)
  (let ((dir (format #f "/tmp/~a-~a-~a" prefix (getpid) (monotonic-ns))))
    (mkdir dir #o700)
    dir))

(define (rm-rf-temp! path)
  (let ((st (false-if-exception (lstat path))))
    (when st
      (if (eq? (stat:type st) 'directory)
          (let ((d (opendir path)))
            (let loop ()
              (let ((entry (readdir d)))
                (unless (eof-object? entry)
                  (unless (or (string=? entry ".") (string=? entry ".."))
                    (rm-rf-temp! (string-append path "/" entry)))
                  (loop))))
            (closedir d)
            (false-if-exception (rmdir path)))
          (false-if-exception (delete-file path))))))

(define (call-with-temp-dir prefix proc)
  (let ((dir (make-temp-dir prefix)))
    (let ((res (with-exception-handler
                 (lambda (ex)
                   (rm-rf-temp! dir)
                   (raise-exception ex))
                 (lambda () (proc dir))
                 #:unwind? #t)))
      (rm-rf-temp! dir)
      res)))

(define (write-text-file path content)
  (call-with-output-file path
    (lambda (p)
      (set-port-encoding! p "UTF-8")
      (display content p))))

(define (bv-concat . bvs)
  (let* ((total (apply + (map bytevector-length bvs)))
         (out (make-bytevector total 0)))
    (let loop ((rest bvs) (off 0))
      (unless (null? rest)
        (let* ((b (car rest))
               (n (bytevector-length b)))
          (when (> n 0)
            (bytevector-copy! b 0 out off n))
          (loop (cdr rest) (+ off n)))))
    out))
