;;; guixmacs --- Audited pure-Guile UTF-8 codecs, streaming decoder & <os-path>
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs utf8)
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:export (raise-assertion-error
            ;; Structured UTF-8 error
            <utf8-error>
            make-utf8-error
            utf8-error?
            utf8-error-op
            utf8-error-offset
            utf8-error-message
            format-utf8-error
            ;; Bytevector codecs (preserve embedded 0x00, relative-to-start offsets)
            utf8-valid?
            utf8-scan-prefix
            utf8->string-lossy
            utf8->string-strict
            ;; Streaming UTF-8 decoder (uniform <result> return contract)
            <utf8-decoder>
            make-utf8-decoder
            utf8-decoder?
            utf8-decoder-mode
            utf8-decoder-pending-count
            utf8-decoder-feed!
            utf8-decoder-finish!
            ;; Strictly immutable lossless POSIX <os-path>
            <os-path>
            os-path?
            string->os-path
            bytevector->os-path
            %bytevector->os-path/owned
            ->os-path
            os-path-bytes
            %os-path-bytes
            os-path-byte-length
            os-path-utf8?
            os-path->string
            os-path->display-string
            os-path=?
            os-path-join
            os-path-dirname
            os-path-basename
            ;; Raw process argv & environment bytes
            raw-command-line-paths
            getenv-os-path))

;;; --- Standardized caller-side assertion failure ---

(define (raise-assertion-error who msg)
  (raise-exception
   (make-exception
    (make-assertion-failure)
    (make-exception-with-message
     (format #f "~a: ~a" who msg)))))

;;; --- Slice validation helpers ---

(define (exact-nonneg-integer? x)
  (and (integer? x) (exact? x) (>= x 0)))

(define (validate-bv-slice who bv start count)
  (unless (bytevector? bv)
    (raise-assertion-error who (format #f "expected bytevector, got ~s" bv)))
  (let ((blen (bytevector-length bv)))
    (unless (and (exact-nonneg-integer? start) (<= start blen))
      (raise-assertion-error
       who
       (format #f "start out of range [0, ~a]: ~s" blen start)))
    (let ((avail (- blen start)))
      (cond
       ((not count) avail)
       ((and (exact-nonneg-integer? count) (<= count avail)) count)
       (else
        (raise-assertion-error
         who
         (format #f "count out of range [0, ~a]: ~s" avail count)))))))

(define (bv-contains-nul? bv)
  (let ((blen (bytevector-length bv)))
    (let loop ((i 0))
      (cond
       ((>= i blen) #f)
       ((= (bytevector-u8-ref bv i) 0) #t)
       (else (loop (+ i 1)))))))

;;; --- Structured <utf8-error> ---

(define-record-type <utf8-error>
  (make-utf8-error op offset message)
  utf8-error?
  (op utf8-error-op)
  (offset utf8-error-offset)
  (message utf8-error-message))

(define (format-utf8-error e)
  (unless (utf8-error? e)
    (raise-assertion-error 'format-utf8-error
                           (format #f "expected utf8-error, got ~s" e)))
  (format #f "~a failed at byte offset ~a: ~a"
          (utf8-error-op e)
          (utf8-error-offset e)
          (utf8-error-message e)))

;;; --- Bytevector UTF-8 codecs (0x00 preserved; offsets relative to start) ---

(define* (utf8-valid? bv #:optional (start 0) (count #f))
  (let ((len (validate-bv-slice 'utf8-valid? bv start count)))
    (gm-utf8-valid? bv start len)))

(define* (utf8-scan-prefix bv #:optional (start 0) (count #f))
  (let ((len (validate-bv-slice 'utf8-scan-prefix bv start count)))
    (gm-utf8-scan-prefix bv start len)))

(define* (utf8->string-lossy bv #:optional (start 0) (count #f))
  (let ((len (validate-bv-slice 'utf8->string-lossy bv start count)))
    (gm-utf8-decode-lossy bv start len)))

(define* (utf8->string-strict bv #:optional (start 0) (count #f))
  (let ((len (validate-bv-slice 'utf8->string-strict bv start count)))
    (call-with-values (lambda () (gm-utf8-decode-strict bv start len))
      (lambda (str bad-offset)
        (if str
            (ok str)
            (err (make-utf8-error 'utf8->string-strict
                                  bad-offset
                                  "invalid UTF-8 byte sequence")))))))

;;; --- Streaming <utf8-decoder> ---

(define %replacement-str "\ufffd")

(define-record-type <utf8-decoder>
  (%make-utf8-decoder mode carry pending stream-offset finished? failed?)
  utf8-decoder?
  (mode utf8-decoder-mode)
  (carry utf8-decoder-carry)
  (pending utf8-decoder-pending set-utf8-decoder-pending!)
  (stream-offset utf8-decoder-stream-offset set-utf8-decoder-stream-offset!)
  (finished? utf8-decoder-finished? set-utf8-decoder-finished!)
  (failed? utf8-decoder-failed? set-utf8-decoder-failed!))

(define* (make-utf8-decoder #:key (mode 'lossy))
  (unless (or (eq? mode 'lossy) (eq? mode 'strict))
    (raise-assertion-error
     'make-utf8-decoder
     (format #f "mode must be 'lossy or 'strict, got ~s" mode)))
  (%make-utf8-decoder mode (make-bytevector 3 0) 0 0 #f #f))

(define (utf8-decoder-pending-count dec)
  (unless (utf8-decoder? dec)
    (raise-assertion-error 'utf8-decoder-pending-count
                           (format #f "expected utf8-decoder, got ~s" dec)))
  (utf8-decoder-pending dec))

(define (join-prefix-and-body rev-parts body)
  (cond
   ((null? rev-parts) body)
   ((string-null? body)
    (if (null? (cdr rev-parts))
        (car rev-parts)
        (apply string-append (reverse rev-parts))))
   (else
    (apply string-append (reverse (cons body rev-parts))))))

(define* (utf8-decoder-feed! dec bv #:optional (start 0) (count #f))
  (unless (utf8-decoder? dec)
    (raise-assertion-error 'utf8-decoder-feed!
                           (format #f "expected utf8-decoder, got ~s" dec)))
  (let ((len (validate-bv-slice 'utf8-decoder-feed! bv start count)))
    (when (utf8-decoder-finished? dec)
      (raise-assertion-error 'utf8-decoder-feed!
                             "cannot feed a finished utf8-decoder"))
    (when (utf8-decoder-failed? dec)
      (raise-assertion-error 'utf8-decoder-feed!
                             "cannot feed a strict utf8-decoder after error"))
    (if (= len 0)
        (ok "")
        (let ((mode (utf8-decoder-mode dec))
              (carry (utf8-decoder-carry dec))
              (base-offset (utf8-decoder-stream-offset dec))
              (end (+ start len))
              (scratch (make-bytevector 4 0)))
          ;; Phase 1: resolve any 1..3 pending carry bytes using 4-byte scratch.
          (let carry-loop ((cur start) (rev-parts '()))
            (let ((p (utf8-decoder-pending dec))
                  (rem (- end cur)))
              (if (and (> p 0) (> rem 0))
                  (let* ((take (min (- 4 p) rem))
                         (slen (+ p take)))
                    (bytevector-copy! carry 0 scratch 0 p)
                    (bytevector-copy! bv cur scratch p take)
                    (call-with-values
                        (lambda () (gm-utf8-scan-prefix scratch 0 slen))
                      (lambda (vlen status step-len)
                        (cond
                         ((> vlen 0)
                          (let ((s (gm-utf8-decode-lossy scratch 0 vlen))
                                (used (- vlen p)))
                            (set-utf8-decoder-pending! dec 0)
                            (carry-loop (+ cur used) (cons s rev-parts))))
                         ((eq? status 'incomplete)
                          ;; Entire scratch (<= 3 bytes) is still incomplete.
                          (bytevector-copy! scratch 0 carry 0 slen)
                          (set-utf8-decoder-pending! dec slen)
                          (carry-loop (+ cur take) rev-parts))
                         (else
                          ;; Invalid sequence starting at carry[0].
                          (let ((err-off (+ base-offset (- cur start) (- p))))
                            (if (eq? mode 'strict)
                                (begin
                                  (set-utf8-decoder-pending! dec 0)
                                  (set-utf8-decoder-failed! dec #t)
                                  (err (make-utf8-error
                                        'utf8-decoder-feed!
                                        err-off
                                        "invalid UTF-8 byte sequence")))
                                (begin
                                  (if (< step-len p)
                                      (let ((left (- p step-len)))
                                        (bytevector-copy! carry step-len carry 0 left)
                                        (set-utf8-decoder-pending! dec left)
                                        (carry-loop cur (cons %replacement-str rev-parts)))
                                      (begin
                                        (set-utf8-decoder-pending! dec 0)
                                        (carry-loop (+ cur (- step-len p))
                                                    (cons %replacement-str rev-parts))))))))))))
                  ;; Phase 2: pending == 0 or cur == end.
                  (let ((rem2 (- end cur)))
                    (cond
                     ((= rem2 0)
                      (set-utf8-decoder-stream-offset! dec (+ base-offset len))
                      (ok (join-prefix-and-body rev-parts "")))
                     ((eq? mode 'lossy)
                      (let* ((tail (gm-utf8-trailing-incomplete bv cur rem2))
                             (body-len (- rem2 tail)))
                        (when (> tail 0)
                          (bytevector-copy! bv (+ cur body-len) carry 0 tail)
                          (set-utf8-decoder-pending! dec tail))
                        (let ((body (if (> body-len 0)
                                        (gm-utf8-decode-lossy bv cur body-len)
                                        "")))
                          (set-utf8-decoder-stream-offset! dec (+ base-offset len))
                          (ok (join-prefix-and-body rev-parts body)))))
                     (else
                      ;; Strict mode remaining chunk.
                      (call-with-values
                          (lambda () (gm-utf8-scan-prefix bv cur rem2))
                        (lambda (vlen status step-len)
                          (cond
                           ((eq? status 'complete)
                            (call-with-values
                                (lambda () (gm-utf8-decode-strict bv cur rem2))
                              (lambda (body bad-off)
                                (if body
                                    (begin
                                      (set-utf8-decoder-stream-offset! dec (+ base-offset len))
                                      (ok (join-prefix-and-body rev-parts body)))
                                    (begin
                                      (set-utf8-decoder-failed! dec #t)
                                      (err (make-utf8-error
                                            'utf8-decoder-feed!
                                            (+ base-offset (- cur start) bad-off)
                                            "invalid UTF-8 byte sequence")))))))
                           ((eq? status 'incomplete)
                            (let ((body-res
                                   (if (> vlen 0)
                                       (call-with-values
                                           (lambda () (gm-utf8-decode-strict bv cur vlen))
                                         (lambda (s bad-off)
                                           (if s
                                               (ok s)
                                               (err (+ base-offset (- cur start) bad-off)))))
                                       (ok ""))))
                              (if (ok? body-res)
                                  (begin
                                    (bytevector-copy! bv (+ cur vlen) carry 0 step-len)
                                    (set-utf8-decoder-pending! dec step-len)
                                    (set-utf8-decoder-stream-offset! dec (+ base-offset len))
                                    (ok (join-prefix-and-body rev-parts (ok-value body-res))))
                                  (begin
                                    (set-utf8-decoder-failed! dec #t)
                                    (err (make-utf8-error
                                          'utf8-decoder-feed!
                                          (err-error body-res)
                                          "invalid UTF-8 byte sequence"))))))
                           (else
                            (set-utf8-decoder-failed! dec #t)
                            (err (make-utf8-error
                                  'utf8-decoder-feed!
                                  (+ base-offset (- cur start) vlen)
                                  "invalid UTF-8 byte sequence"))))))))))))))))

(define (utf8-decoder-finish! dec)
  (unless (utf8-decoder? dec)
    (raise-assertion-error 'utf8-decoder-finish!
                           (format #f "expected utf8-decoder, got ~s" dec)))
  (if (utf8-decoder-finished? dec)
      (ok "")
      (let ((p (utf8-decoder-pending dec)))
        (set-utf8-decoder-finished! dec #t)
        (set-utf8-decoder-pending! dec 0)
        (cond
         ((= p 0) (ok ""))
         ((eq? (utf8-decoder-mode dec) 'lossy)
          (ok %replacement-str))
         (else
          (set-utf8-decoder-failed! dec #t)
          (err (make-utf8-error
                'utf8-decoder-finish!
                (- (utf8-decoder-stream-offset dec) p)
                "truncated UTF-8 sequence at end of stream")))))))

;;; --- Strictly immutable lossless POSIX <os-path> ---
;;; Fields (bytes utf8-str) have zero setters so equal?, hash, and
;;; multi-threaded Fibers access are guaranteed consistent and race-free.

(define-record-type <os-path>
  (%make-os-path bytes utf8-str)
  os-path?
  (bytes %os-path-raw-bytes)
  (utf8-str %os-path-utf8-str))

(define (%bytevector->os-path/owned bv)
  (unless (bytevector? bv)
    (raise-assertion-error '%bytevector->os-path/owned
                           (format #f "expected bytevector, got ~s" bv)))
  (when (bv-contains-nul? bv)
    (raise-assertion-error '%bytevector->os-path/owned
                           "path bytevector contains NUL byte"))
  (call-with-values (lambda () (gm-utf8-decode-strict bv 0 (bytevector-length bv)))
    (lambda (str _bad)
      (%make-os-path bv str))))

(define (bytevector->os-path bv)
  (unless (bytevector? bv)
    (raise-assertion-error 'bytevector->os-path
                           (format #f "expected bytevector, got ~s" bv)))
  (when (bv-contains-nul? bv)
    (raise-assertion-error 'bytevector->os-path
                           "path bytevector contains NUL byte"))
  (let ((copy (bytevector-copy bv)))
    (call-with-values (lambda () (gm-utf8-decode-strict copy 0 (bytevector-length copy)))
      (lambda (str _bad)
        (%make-os-path copy str)))))

(define (string->os-path str)
  (unless (string? str)
    (raise-assertion-error 'string->os-path
                           (format #f "expected string, got ~s" str)))
  (when (string-index str #\nul)
    (raise-assertion-error 'string->os-path
                           "path string contains NUL character"))
  (%make-os-path (string->utf8 str) str))

(define (->os-path x)
  (cond
   ((os-path? x) x)
   ((string? x) (string->os-path x))
   (else
    (raise-assertion-error '->os-path
                           (format #f "expected os-path or string, got ~s" x)))))

(define (assert-os-path who x)
  (unless (os-path? x)
    (raise-assertion-error who (format #f "expected os-path, got ~s" x))))

(define (os-path-bytes p)
  (assert-os-path 'os-path-bytes p)
  (bytevector-copy (%os-path-raw-bytes p)))

(define (%os-path-bytes p)
  (assert-os-path '%os-path-bytes p)
  (%os-path-raw-bytes p))

(define (os-path-byte-length p)
  (assert-os-path 'os-path-byte-length p)
  (bytevector-length (%os-path-raw-bytes p)))

(define (os-path-utf8? p)
  (assert-os-path 'os-path-utf8? p)
  (if (%os-path-utf8-str p) #t #f))

(define (os-path->string p)
  (assert-os-path 'os-path->string p)
  (let ((s (%os-path-utf8-str p)))
    (if s
        (ok s)
        (let ((bv (%os-path-raw-bytes p)))
          (call-with-values (lambda () (gm-utf8-scan-prefix bv 0 (bytevector-length bv)))
            (lambda (vlen _st _step)
              (err (make-utf8-error 'os-path->string
                                    vlen
                                    "os-path contains invalid UTF-8 bytes"))))))))

(define (os-path->display-string p)
  (assert-os-path 'os-path->display-string p)
  (let ((s (%os-path-utf8-str p)))
    (if s
        s
        (let ((bv (%os-path-raw-bytes p)))
          (gm-utf8-decode-lossy bv 0 (bytevector-length bv))))))

(define (os-path=? a b)
  (assert-os-path 'os-path=? a)
  (assert-os-path 'os-path=? b)
  (bytevector=? (%os-path-raw-bytes a) (%os-path-raw-bytes b)))

;;; --- POSIX byte-level path operations (0x2F '/' never splits UTF-8) ---

(define %slash-byte 47)
(define %dot-path (string->os-path "."))
(define %root-path (string->os-path "/"))
(define %empty-path (string->os-path ""))

(define (bv-slice-copy bv start end)
  (let* ((n (- end start))
         (out (make-bytevector n 0)))
    (when (> n 0)
      (bytevector-copy! bv start out 0 n))
    out))

(define (os-path-join-2 a b)
  (let* ((ab (%os-path-raw-bytes a))
         (al (bytevector-length ab))
         (bb (%os-path-raw-bytes b))
         (bl (bytevector-length bb)))
    (cond
     ((and (> bl 0) (= (bytevector-u8-ref bb 0) %slash-byte)) b)
     ((= al 0) b)
     ((= bl 0) a)
     (else
      (let* ((has-sep? (= (bytevector-u8-ref ab (- al 1)) %slash-byte))
             (total (+ al (if has-sep? 0 1) bl))
             (out (make-bytevector total 0)))
        (bytevector-copy! ab 0 out 0 al)
        (if has-sep?
            (bytevector-copy! bb 0 out al bl)
            (begin
              (bytevector-u8-set! out al %slash-byte)
              (bytevector-copy! bb 0 out (+ al 1) bl)))
        (let ((as (%os-path-utf8-str a))
              (bs (%os-path-utf8-str b)))
          (if (and as bs)
              (%make-os-path out (if has-sep?
                                     (string-append as bs)
                                     (string-append as "/" bs)))
              (%make-os-path out #f))))))))

(define (os-path-join base . parts)
  (let loop ((acc (->os-path base)) (rest parts))
    (if (null? rest)
        acc
        (loop (os-path-join-2 acc (->os-path (car rest))) (cdr rest)))))

(define (strip-trailing-slashes bv len)
  (let loop ((end len))
    (if (and (> end 0) (= (bytevector-u8-ref bv (- end 1)) %slash-byte))
        (loop (- end 1))
        end)))

(define (find-last-slash bv end)
  (let loop ((i (- end 1)))
    (cond
     ((< i 0) #f)
     ((= (bytevector-u8-ref bv i) %slash-byte) i)
     (else (loop (- i 1))))))

(define (os-path-dirname path)
  (let* ((p (->os-path path))
         (bv (%os-path-raw-bytes p))
         (len (bytevector-length bv)))
    (if (= len 0)
        %dot-path
        (let ((end (strip-trailing-slashes bv len)))
          (if (= end 0)
              %root-path
              (let ((slash (find-last-slash bv end)))
                (if (not slash)
                    %dot-path
                    (let ((dir-end (strip-trailing-slashes bv slash)))
                      (if (= dir-end 0)
                          %root-path
                          (%bytevector->os-path/owned
                           (bv-slice-copy bv 0 dir-end)))))))))))

(define (os-path-basename path)
  (let* ((p (->os-path path))
         (bv (%os-path-raw-bytes p))
         (len (bytevector-length bv)))
    (if (= len 0)
        %empty-path
        (let ((end (strip-trailing-slashes bv len)))
          (if (= end 0)
              %root-path
              (let* ((slash (find-last-slash bv end))
                     (start (if slash (+ slash 1) 0)))
                (%bytevector->os-path/owned
                 (bv-slice-copy bv start end))))))))

;;; --- Raw process argv & environment bytes ---

(define (raw-command-line-paths)
  (let ((raw (gm-raw-argv)))
    (if raw
        (map %bytevector->os-path/owned raw)
        (map ->os-path (command-line)))))

(define (getenv-os-path name)
  (let ((arg (cond
              ((os-path? name) (%os-path-raw-bytes name))
              ((string? name)
               (when (string-index name #\nul)
                 (raise-assertion-error 'getenv-os-path
                                        "environment variable name contains NUL character"))
               name)
              (else
               (raise-assertion-error
                'getenv-os-path
                (format #f "expected string or os-path, got ~s" name))))))
    (let ((val (gm-getenv-bytes arg)))
      (and val (%bytevector->os-path/owned val)))))
