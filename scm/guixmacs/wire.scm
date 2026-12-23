;;; guixmacs --- Pure Content-Length framing & S-expression RPC wire codec
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs wire)
  #:use-module ((srfi srfi-1) #:select (every))
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:use-module (guixmacs contracts)
  #:export (;; Protocol version & hard wire limits (EBP SPEC §6.1 / §6.2)
            %wire-protocol-version
            %wire-max-header-bytes
            %wire-max-body-bytes
            %wire-max-sexp-depth
            %wire-max-rpc-id-length
            ;; EBP §8 + guixmacs REPL domain error codes
            RPC_ERR_PARSE
            RPC_ERR_INVALID_REQUEST
            RPC_ERR_METHOD_NOT_FOUND
            RPC_ERR_INVALID_PARAMS
            RPC_ERR_INTERNAL
            RPC_ERR_CANCELLED
            RPC_ERR_FRAME_TOO_LARGE
            RPC_ERR_OVERLOADED
            RPC_ERR_EVAL_READ
            RPC_ERR_EVAL_COMPILE
            RPC_ERR_EVAL_RUNTIME
            RPC_ERR_NOT_FOUND
            RPC_ERR_RELOAD_FAILED
            ;; Structured wire error
            <wire-error>
            make-wire-error
            wire-error?
            wire-error-kind
            wire-error-code
            wire-error-message
            format-wire-error
            ;; Content-Length bytevector framing
            <frame-decoder>
            make-frame-decoder
            frame-decoder?
            frame-decoder-pending-bytes
            frame-decoder-failed?
            frame-decoder-feed!
            frame-decoder-next!
            frame-decoder-finish!
            encode-frame
            ;; Depth-guarded S-expression body codec
            sexp-exceeds-depth?
            decode-sexp-body
            encode-sexp-body
            ;; Tolerant versioned RPC envelope schema & helpers
            %rpc-envelope-schema
            valid-rpc-id?
            valid-rpc-method?
            make-rpc-request
            make-rpc-notification
            make-rpc-response-ok
            make-rpc-response-err
            make-rpc-log-error
            encode-rpc-frame
            decode-rpc-message))

;;; --- Constants ---

(define %wire-protocol-version 1)
(define %wire-max-header-bytes 8192)
(define %wire-max-body-bytes 4194304)
(define %wire-max-sexp-depth 128)
(define %wire-max-rpc-id-length 256)

;; JSON-RPC / EBP §8 standard codes
(define RPC_ERR_PARSE            -32700)
(define RPC_ERR_INVALID_REQUEST  -32600)
(define RPC_ERR_METHOD_NOT_FOUND -32601)
(define RPC_ERR_INVALID_PARAMS   -32602)
(define RPC_ERR_INTERNAL         -32603)
(define RPC_ERR_CANCELLED          1301)
(define RPC_ERR_FRAME_TOO_LARGE    1400)
(define RPC_ERR_OVERLOADED         1401)

;; guixmacs REPL domain codes
(define RPC_ERR_EVAL_READ          2001)
(define RPC_ERR_EVAL_COMPILE       2002)
(define RPC_ERR_EVAL_RUNTIME       2003)
(define RPC_ERR_NOT_FOUND          2004)
(define RPC_ERR_RELOAD_FAILED      2005)

(define %wire-cr 13)
(define %wire-lf 10)
(define %wire-sp 32)
(define %wire-htab 9)
(define %wire-colon 58)
(define %wire-content-length-lower (string->utf8 "content-length"))

;;; --- Structured <wire-error> ---

(define-record-type <wire-error>
  (%make-wire-error kind code message)
  wire-error?
  (kind wire-error-kind)
  (code wire-error-code)
  (message wire-error-message))

(define (make-wire-error kind code message)
  (unless (symbol? kind)
    (raise-assertion-error 'make-wire-error
                           (format #f "kind must be a symbol, got ~s" kind)))
  (unless (and (integer? code) (exact? code))
    (raise-assertion-error 'make-wire-error
                           (format #f "code must be an exact integer, got ~s" code)))
  (unless (string? message)
    (raise-assertion-error 'make-wire-error
                           (format #f "message must be a string, got ~s" message)))
  (%make-wire-error kind code message))

(define (format-wire-error e)
  (unless (wire-error? e)
    (raise-assertion-error 'format-wire-error
                           (format #f "expected wire-error, got ~s" e)))
  (format #f "wire ~a (~a): ~a"
          (wire-error-kind e)
          (wire-error-code e)
          (wire-error-message e)))

;;; --- EBP §6.1 / §6.2 Content-Length framing ---

(define-record-type <frame-decoder>
  (%make-frame-decoder max-header-bytes max-body-bytes buf start len parsed-header failed-err)
  frame-decoder?
  (max-header-bytes wire-dec-max-header)
  (max-body-bytes wire-dec-max-body)
  (buf wire-dec-buf wire-dec-set-buf!)
  (start wire-dec-start wire-dec-set-start!)
  (len wire-dec-len wire-dec-set-len!)
  ;; #f or (header-total-bytes . body-length)
  (parsed-header wire-dec-parsed-header wire-dec-set-parsed-header!)
  ;; #f or terminal <wire-error>
  (failed-err wire-dec-failed-err wire-dec-set-failed-err!))

(define* (make-frame-decoder #:key
                             (max-header-bytes %wire-max-header-bytes)
                             (max-body-bytes %wire-max-body-bytes))
  (unless (exact-pos-int? max-header-bytes)
    (raise-assertion-error
     'make-frame-decoder
     (format #f "max-header-bytes must be a positive exact integer, got ~s"
             max-header-bytes)))
  (unless (exact-pos-int? max-body-bytes)
    (raise-assertion-error
     'make-frame-decoder
     (format #f "max-body-bytes must be a positive exact integer, got ~s"
             max-body-bytes)))
  (%make-frame-decoder max-header-bytes max-body-bytes
                       (make-bytevector 1024 0) 0 0 #f #f))

(define (wire-assert-decoder who dec)
  (unless (frame-decoder? dec)
    (raise-assertion-error who (format #f "expected frame-decoder, got ~s" dec))))

(define (frame-decoder-pending-bytes dec)
  (wire-assert-decoder 'frame-decoder-pending-bytes dec)
  (wire-dec-len dec))

(define (frame-decoder-failed? dec)
  (wire-assert-decoder 'frame-decoder-failed? dec)
  (and (wire-dec-failed-err dec) #t))

(define (wire-dec-fail! dec we)
  (wire-dec-set-failed-err! dec we)
  (wire-dec-set-parsed-header! dec #f)
  (wire-dec-set-start! dec 0)
  (wire-dec-set-len! dec 0)
  (wire-dec-set-buf! dec (make-bytevector 0))
  (err we))

(define (wire-dec-compact! dec)
  (let ((st (wire-dec-start dec))
        (ln (wire-dec-len dec))
        (buf (wire-dec-buf dec)))
    (when (> st 0)
      (when (> ln 0)
        (bytevector-copy! buf st buf 0 ln))
      (wire-dec-set-start! dec 0))))

(define (wire-dec-ensure-space! dec extra)
  (let* ((buf (wire-dec-buf dec))
         (cap (bytevector-length buf))
         (st (wire-dec-start dec))
         (ln (wire-dec-len dec))
         (need (+ ln extra)))
    (cond
     ((<= (+ st need) cap) #t)
     ((<= need cap)
      (wire-dec-compact! dec))
     (else
      (let* ((new-cap (let lp ((c (max 1024 cap)))
                        (if (>= c need) c (lp (* c 2)))))
             (nbuf (make-bytevector new-cap 0)))
        (when (> ln 0)
          (bytevector-copy! buf st nbuf 0 ln))
        (wire-dec-set-buf! dec nbuf)
        (wire-dec-set-start! dec 0))))))

(define* (frame-decoder-feed! dec bv #:optional (start 0) (count #f))
  (wire-assert-decoder 'frame-decoder-feed! dec)
  (let ((n (validate-bv-slice 'frame-decoder-feed! bv start count)))
    (if (wire-dec-failed-err dec)
        0
        (begin
          (when (> n 0)
            (wire-dec-ensure-space! dec n)
            (let ((buf (wire-dec-buf dec))
                  (dest (+ (wire-dec-start dec) (wire-dec-len dec))))
              (bytevector-copy! bv start buf dest n)
              (wire-dec-set-len! dec (+ (wire-dec-len dec) n))))
          (wire-dec-len dec)))))

(define (wire-find-header-end buf base len)
  ;; Return offset relative to base of the first \r\n\r\n, or #f.
  (let ((limit (- len 3)))
    (let loop ((i 0))
      (cond
       ((>= i limit) #f)
       ((and (= (bytevector-u8-ref buf (+ base i)) %wire-cr)
             (= (bytevector-u8-ref buf (+ base i 1)) %wire-lf)
             (= (bytevector-u8-ref buf (+ base i 2)) %wire-cr)
             (= (bytevector-u8-ref buf (+ base i 3)) %wire-lf))
        i)
       (else (loop (+ i 1)))))))

(define (wire-find-crlf buf pos end)
  ;; Return absolute index of next \r\n within [pos, end), or #f.
  (let ((limit (- end 1)))
    (let loop ((i pos))
      (cond
       ((>= i limit) #f)
       ((and (= (bytevector-u8-ref buf i) %wire-cr)
             (= (bytevector-u8-ref buf (+ i 1)) %wire-lf))
        i)
       (else (loop (+ i 1)))))))

(define (wire-find-colon buf pos end)
  (let loop ((i pos))
    (cond
     ((>= i end) #f)
     ((= (bytevector-u8-ref buf i) %wire-colon) i)
     (else (loop (+ i 1))))))

(define (wire-valid-header-name? buf start end)
  (and (> end start)
       (let loop ((i start))
         (if (>= i end)
             #t
             (let ((b (bytevector-u8-ref buf i)))
               (and (>= b #x21)
                    (<= b #x7e)
                    (not (= b %wire-colon))
                    (loop (+ i 1))))))))

(define (wire-valid-header-value? buf start end)
  (let loop ((i start))
    (if (>= i end)
        #t
        (let ((b (bytevector-u8-ref buf i)))
          (and (or (= b %wire-htab)
                   (and (>= b #x20) (<= b #x7e)))
               (loop (+ i 1)))))))

(define (wire-ascii-tolower b)
  (if (and (>= b 65) (<= b 90))
      (+ b 32)
      b))

(define (wire-name-is-content-length? buf start end)
  (let ((target %wire-content-length-lower)
        (tlen (bytevector-length %wire-content-length-lower)))
    (and (= (- end start) tlen)
         (let loop ((i 0))
           (or (>= i tlen)
               (and (= (wire-ascii-tolower (bytevector-u8-ref buf (+ start i)))
                       (bytevector-u8-ref target i))
                    (loop (+ i 1))))))))

(define (wire-trim-ows-bounds buf start end)
  (let* ((s (let lp ((i start))
              (if (and (< i end)
                       (let ((b (bytevector-u8-ref buf i)))
                         (or (= b %wire-sp) (= b %wire-htab))))
                  (lp (+ i 1))
                  i)))
         (e (let lp ((i end))
              (if (and (> i s)
                       (let ((b (bytevector-u8-ref buf (- i 1))))
                         (or (= b %wire-sp) (= b %wire-htab))))
                  (lp (- i 1))
                  i))))
    (cons s e)))

(define (wire-parse-content-length-value buf start end max-body)
  (let* ((bounds (wire-trim-ows-bounds buf start end))
         (s (car bounds))
         (e (cdr bounds))
         (n (- e s)))
    (cond
     ((= n 0)
      (err (make-wire-error 'frame-close RPC_ERR_PARSE
                            "empty Content-Length header value")))
     ((and (> n 1) (= (bytevector-u8-ref buf s) 48))
      (err (make-wire-error 'frame-close RPC_ERR_PARSE
                            "leading zero in Content-Length header value")))
     (else
      ;; Validate all bytes are ASCII digits before checking > max-body so
      ;; trailing garbage like "99999999abc" returns frame-close (-32700),
      ;; never frame-too-large (1400).
      (let check ((i s))
        (if (< i e)
            (let ((b (bytevector-u8-ref buf i)))
              (if (and (>= b 48) (<= b 57))
                  (check (+ i 1))
                  (err (make-wire-error
                        'frame-close
                        RPC_ERR_PARSE
                        "non-decimal byte in Content-Length header value"))))
            (let accum ((i s) (acc 0))
              (if (>= i e)
                  (ok acc)
                  (let ((next (+ (* acc 10) (- (bytevector-u8-ref buf i) 48))))
                    (if (> next max-body)
                        (err (make-wire-error
                              'frame-too-large
                              RPC_ERR_FRAME_TOO_LARGE
                              (format #f "Content-Length exceeds maximum body size (~a bytes)"
                                      max-body)))
                        (accum (+ i 1) next)))))))))))

(define (wire-parse-header-block buf base header-end max-body)
  ;; Parse lines inside [base, base + header-end), separated strictly by \r\n.
  (let ((end (+ base header-end)))
    (if (= header-end 0)
        (err (make-wire-error 'frame-close RPC_ERR_PARSE
                              "empty header block without Content-Length"))
        (let loop ((pos base) (clen #f))
          (if (>= pos end)
              (if clen
                  (ok clen)
                  (err (make-wire-error 'frame-close RPC_ERR_PARSE
                                        "missing Content-Length header")))
              (let* ((sep (wire-find-crlf buf pos end))
                     (line-end (or sep end))
                     (next-pos (if sep (+ sep 2) end))
                     (colon (wire-find-colon buf pos line-end)))
                (cond
                 ((not colon)
                  (err (make-wire-error 'frame-close RPC_ERR_PARSE
                                        "malformed header line: missing colon")))
                 ((not (wire-valid-header-name? buf pos colon))
                  (err (make-wire-error 'frame-close RPC_ERR_PARSE
                                        "malformed header name")))
                 ((not (wire-valid-header-value? buf (+ colon 1) line-end))
                  (err (make-wire-error 'frame-close RPC_ERR_PARSE
                                        "malformed header value")))
                 ((wire-name-is-content-length? buf pos colon)
                  (if clen
                      (err (make-wire-error 'frame-close RPC_ERR_PARSE
                                            "duplicate Content-Length header"))
                      (let ((parsed (wire-parse-content-length-value
                                     buf (+ colon 1) line-end max-body)))
                        (if (err? parsed)
                            parsed
                            (loop next-pos (ok-value parsed))))))
                 (else
                  (loop next-pos clen)))))))))

(define (wire-dec-consume-body! dec header-total body-len)
  (let* ((buf (wire-dec-buf dec))
         (st (wire-dec-start dec))
         (ln (wire-dec-len dec))
         (total (+ header-total body-len))
         (out (make-bytevector body-len 0)))
    (when (> body-len 0)
      (bytevector-copy! buf (+ st header-total) out 0 body-len))
    (let ((rem (- ln total)))
      (wire-dec-set-parsed-header! dec #f)
      (if (= rem 0)
          (begin
            (wire-dec-set-start! dec 0)
            (wire-dec-set-len! dec 0)
            ;; Shrink oversized scratch buffer back down once drained.
            (when (> (bytevector-length buf) 65536)
              (wire-dec-set-buf! dec (make-bytevector 4096 0))))
          (begin
            (wire-dec-set-start! dec (+ st total))
            (wire-dec-set-len! dec rem))))
    (ok out)))

(define (frame-decoder-next! dec)
  (wire-assert-decoder 'frame-decoder-next! dec)
  (let ((failed (wire-dec-failed-err dec)))
    (if failed
        (err failed)
        (let ((parsed (wire-dec-parsed-header dec))
              (ln (wire-dec-len dec)))
          (if parsed
              (let ((header-total (car parsed))
                    (body-len (cdr parsed)))
                (if (< ln (+ header-total body-len))
                    (ok #f)
                    (wire-dec-consume-body! dec header-total body-len)))
              (if (= ln 0)
                  (ok #f)
                  (let* ((buf (wire-dec-buf dec))
                         (st (wire-dec-start dec))
                         (max-hdr (wire-dec-max-header dec))
                         (max-body (wire-dec-max-body dec))
                         (hend (wire-find-header-end buf st ln)))
                    (cond
                     ((not hend)
                      (if (> ln max-hdr)
                          (wire-dec-fail!
                           dec
                           (make-wire-error
                            'frame-too-large
                            RPC_ERR_FRAME_TOO_LARGE
                            (format #f "frame header exceeds ~a bytes" max-hdr)))
                          (ok #f)))
                     ((> (+ hend 4) max-hdr)
                      (wire-dec-fail!
                       dec
                       (make-wire-error
                        'frame-too-large
                        RPC_ERR_FRAME_TOO_LARGE
                        (format #f "frame header exceeds ~a bytes" max-hdr))))
                     (else
                      (let ((hdr-res (wire-parse-header-block buf st hend max-body)))
                        (if (err? hdr-res)
                            (wire-dec-fail! dec (err-error hdr-res))
                            (let ((header-total (+ hend 4))
                                  (body-len (ok-value hdr-res)))
                              (wire-dec-set-parsed-header! dec (cons header-total body-len))
                              (if (< ln (+ header-total body-len))
                                  (ok #f)
                                  (wire-dec-consume-body! dec header-total body-len))))))))))))))

(define (frame-decoder-finish! dec)
  (wire-assert-decoder 'frame-decoder-finish! dec)
  (cond
   ((wire-dec-failed-err dec) => err)
   ((= (wire-dec-len dec) 0) (ok #t))
   (else
    (wire-dec-fail!
     dec
     (make-wire-error 'frame-incomplete
                      RPC_ERR_PARSE
                      (format #f "unexpected EOF with ~a unread frame bytes"
                              (wire-dec-len dec)))))))

(define* (encode-frame body-bv #:key (max-body-bytes %wire-max-body-bytes))
  (unless (bytevector? body-bv)
    (raise-assertion-error 'encode-frame
                           (format #f "expected bytevector, got ~s" body-bv)))
  (unless (exact-pos-int? max-body-bytes)
    (raise-assertion-error 'encode-frame
                           (format #f "max-body-bytes must be positive integer, got ~s"
                                   max-body-bytes)))
  (let ((blen (bytevector-length body-bv)))
    (if (> blen max-body-bytes)
        (err (make-wire-error
              'frame-too-large
              RPC_ERR_FRAME_TOO_LARGE
              (format #f "frame body size ~a exceeds limit ~a" blen max-body-bytes)))
        (let* ((hdr (string->utf8 (format #f "Content-Length: ~a\r\n\r\n" blen)))
               (hlen (bytevector-length hdr))
               (out (make-bytevector (+ hlen blen) 0)))
          (bytevector-copy! hdr 0 out 0 hlen)
          (when (> blen 0)
            (bytevector-copy! body-bv 0 out hlen blen))
          (ok out)))))

;;; --- Linear pre-parse S-expression nesting depth & directive guard ---

(define %wire-reader-directives
  '("r6rs" "r7rs" "fold-case" "no-fold-case" "curly-infix" "curly-infix-and-bracket-lists"))

(define (wire-safe-sharp-atom? tok)
  (let ((tlen (string-length tok)))
    (and (> tlen 0)
         (let ((low (string-downcase tok)))
           (or (and (member low '("t" "f" "true" "false" "nil")) #t)
               (and (>= tlen 2)
                    (memv (string-ref low 0) '(#\b #\o #\d #\x #\i))
                    (not (string-index tok #\#))))))))

(define (wire-directive-char? ch)
  (or (char=? ch #\-)
      (char-alphabetic? ch)
      (char-numeric? ch)))

(define (wire-reader-directive? name)
  (and (member name %wire-reader-directives) #t))

(define (wire-token-delimiter? ch curly-infix? r7rs-symbols?)
  (or (char-whitespace? ch)
      (memv ch '(#\( #\) #\[ #\] #\" #\;))
      (and curly-infix? (or (char=? ch #\{) (char=? ch #\})))
      (and r7rs-symbols? (char=? ch #\|))))

(define (wire-array-prefix-char? ch)
  (or (char-alphabetic? ch)
      (char-numeric? ch)
      (char=? ch #\@)
      (char=? ch #\:)
      (char=? ch #\-)))

(define (wire-finish-datum stack depth)
  ;; Complete datum ended: unwind consecutive prefix quotes attached to it;
  ;; if those end at a #; datum-comment, pop that single #; and STOP so any
  ;; enclosing quote or outer #; stays pending for the next real datum.
  (let lp ((st stack) (d depth))
    (cond
     ((null? st) (values st d))
     ((eq? (car st) 'quote)
      (lp (cdr st) (- d 1)))
     ((eq? (car st) 'datum-comment)
      (values (cdr st) (- d 1)))
     (else
      (values st d)))))

(define (wire-pop-list stack depth)
  (let lp ((st stack) (d depth))
    (cond
     ((null? st) (values '() 0))
     ((eq? (car st) 'list)
      (wire-finish-datum (cdr st) (- d 1)))
     (else
      (lp (cdr st) (- d 1))))))

(define (wire-scan-sexp str max-depth curly-infix0? r7rs-symbols? prefix-keywords? strict-wire?)
  ;; Single-pass pushdown scanner returning 'ok, 'exceeds-depth, 'directive, or 'unsafe-sharp.
  (let ((len (string-length str)))
    (let loop ((i 0) (stack '()) (depth 0) (curly? curly-infix0?))
      (cond
       ((> depth max-depth) 'exceeds-depth)
       ((>= i len) 'ok)
       (else
        (let ((ch (string-ref str i)))
          (cond
           ((char-whitespace? ch)
            (loop (+ i 1) stack depth curly?))
           ((char=? ch #\;)
            (let skip-line ((j (+ i 1)))
              (cond
               ((>= j len) 'ok)
               ((char=? (string-ref str j) #\newline)
                (loop (+ j 1) stack depth curly?))
               (else (skip-line (+ j 1))))))
           ((char=? ch #\")
            (let skip-str ((j (+ i 1)))
              (cond
               ((>= j len) 'ok)
               ((char=? (string-ref str j) #\\)
                (skip-str (+ j 2)))
               ((char=? (string-ref str j) #\")
                (call-with-values (lambda () (wire-finish-datum stack depth))
                  (lambda (st2 d2)
                    (loop (+ j 1) st2 d2 curly?))))
               (else (skip-str (+ j 1))))))
           ((and r7rs-symbols? (char=? ch #\|))
            (let skip-vbar ((j (+ i 1)))
              (cond
               ((>= j len) 'ok)
               ((char=? (string-ref str j) #\\)
                (skip-vbar (+ j 2)))
               ((char=? (string-ref str j) #\|)
                (call-with-values (lambda () (wire-finish-datum stack depth))
                  (lambda (st2 d2)
                    (loop (+ j 1) st2 d2 curly?))))
               (else (skip-vbar (+ j 1))))))
           ((or (char=? ch #\()
                (char=? ch #\[)
                (and curly? (char=? ch #\{)))
            (loop (+ i 1) (cons 'list stack) (+ depth 1) curly?))
           ((or (char=? ch #\))
                (char=? ch #\])
                (and curly? (char=? ch #\})))
            (call-with-values (lambda () (wire-pop-list stack depth))
              (lambda (st2 d2)
                (loop (+ i 1) st2 d2 curly?))))
           ((or (char=? ch #\') (char=? ch #\`) (char=? ch #\,))
            (let ((next-i (if (and (char=? ch #\,)
                                   (< (+ i 1) len)
                                   (char=? (string-ref str (+ i 1)) #\@))
                              (+ i 2)
                              (+ i 1))))
              (loop next-i (cons 'quote stack) (+ depth 1) curly?)))
           ((and prefix-keywords? (char=? ch #\:))
            (loop (+ i 1) (cons 'quote stack) (+ depth 1) curly?))
           ((char=? ch #\#)
            (if (>= (+ i 1) len)
                (if strict-wire?
                    'unsafe-sharp
                    (call-with-values (lambda () (wire-finish-datum stack depth))
                      (lambda (st2 d2) (loop len st2 d2 curly?))))
                (let ((nch (string-ref str (+ i 1))))
                  (cond
                   ((char=? nch #\|)
                    ;; Nested R6RS/SRFI-30 #| ... |# comment (non-tail-recursive in Guile read)
                    (let skip-blk ((j (+ i 2)) (bdepth 1))
                      (cond
                       ((> (+ depth bdepth) max-depth) 'exceeds-depth)
                       ((>= j len) 'ok)
                       ((and (char=? (string-ref str j) #\#)
                             (< (+ j 1) len)
                             (char=? (string-ref str (+ j 1)) #\|))
                        (skip-blk (+ j 2) (+ bdepth 1)))
                       ((and (char=? (string-ref str j) #\|)
                             (< (+ j 1) len)
                             (char=? (string-ref str (+ j 1)) #\#))
                        (if (<= bdepth 1)
                            (loop (+ j 2) stack depth curly?)
                            (skip-blk (+ j 2) (- bdepth 1))))
                       (else (skip-blk (+ j 1) bdepth)))))
                   ((char=? nch #\!)
                    ;; Guile reader directive (#!r6rs, #!r7rs, #!fold-case, #!no-fold-case,
                    ;; #!curly-infix, #!curly-infix-and-bracket-lists) or SCSH #! ... !# comment
                    (let ((end-dir
                           (let scan-dir ((j (+ i 2)))
                             (if (and (< j len) (wire-directive-char? (string-ref str j)))
                                 (scan-dir (+ j 1))
                                 j))))
                      (let ((name (substring str (+ i 2) end-dir)))
                        (if (wire-reader-directive? name)
                            (if strict-wire?
                                'directive
                                (let ((next-curly?
                                       (or curly?
                                           (string=? name "curly-infix")
                                           (string=? name "curly-infix-and-bracket-lists"))))
                                  (loop end-dir stack depth next-curly?)))
                            (let skip-scsh ((k (+ i 2)))
                              (cond
                               ((>= k len) 'ok)
                               ((and (char=? (string-ref str k) #\!)
                                     (< (+ k 1) len)
                                     (char=? (string-ref str (+ k 1)) #\#))
                                (loop (+ k 2) stack depth curly?))
                               (else (skip-scsh (+ k 1)))))))))
                   ((char=? nch #\;)
                    ;; Datum comment #;
                    (loop (+ i 2) (cons 'datum-comment stack) (+ depth 1) curly?))
                   ((and (char=? nch #\,)
                         (< (+ i 2) len)
                         (char=? (string-ref str (+ i 2)) #\@))
                    ;; Unsyntax-splicing #,@
                    (loop (+ i 3) (cons 'quote stack) (+ depth 1) curly?))
                   ((memv nch '(#\' #\` #\, #\:))
                    ;; Syntax quotes #' #` #, and keyword prefix #:
                    (loop (+ i 2) (cons 'quote stack) (+ depth 1) curly?))
                   ((char=? nch #\\)
                    ;; Character literal: #\x or #\newline
                    (let ((after (+ i 2)))
                      (let ((end-ch
                             (if (>= after len)
                                 len
                                 (let skip-ch ((j (+ after 1)))
                                   (if (and (< j len)
                                            (not (wire-token-delimiter? (string-ref str j)
                                                                        curly?
                                                                        r7rs-symbols?)))
                                       (skip-ch (+ j 1))
                                       j)))))
                        (call-with-values (lambda () (wire-finish-datum stack depth))
                          (lambda (st2 d2) (loop end-ch st2 d2 curly?))))))
                   ((char=? nch #\{)
                    ;; Guile extended symbol #{...}#
                    (let skip-ext ((j (+ i 2)))
                      (cond
                       ((>= j len) 'ok)
                       ((char=? (string-ref str j) #\\)
                        (skip-ext (+ j 2)))
                       ((and (char=? (string-ref str j) #\})
                             (< (+ j 1) len)
                             (char=? (string-ref str (+ j 1)) #\#))
                        (call-with-values (lambda () (wire-finish-datum stack depth))
                          (lambda (st2 d2) (loop (+ j 2) st2 d2 curly?))))
                       (else (skip-ext (+ j 1))))))
                   ((char=? nch #\()
                    ;; Vector #(...) — preserve pending quotes/datum-comments into (
                    (loop (+ i 1) stack depth curly?))
                   (strict-wire?
                    ;; Strict wire mode: allow only #u8(, #vu8(, and safe sharp atoms.
                    ;; Rejects shaped/uniform arrays (#1:999(), #f64()), exact-exponent
                    ;; bombs (#e1e999999), #., #*, #0=, and custom read-hash-extend macros.
                    (cond
                     ((and (char=? nch #\u)
                           (< (+ i 3) len)
                           (char=? (string-ref str (+ i 2)) #\8)
                           (char=? (string-ref str (+ i 3)) #\())
                      (loop (+ i 3) stack depth curly?))
                     ((and (char=? nch #\v)
                           (< (+ i 4) len)
                           (char=? (string-ref str (+ i 2)) #\u)
                           (char=? (string-ref str (+ i 3)) #\8)
                           (char=? (string-ref str (+ i 4)) #\())
                      (loop (+ i 4) stack depth curly?))
                     (else
                      (let* ((atom-end
                              (let scan-rest ((k (+ i 1)))
                                (if (and (< k len)
                                         (not (wire-token-delimiter? (string-ref str k)
                                                                     curly?
                                                                     r7rs-symbols?)))
                                    (scan-rest (+ k 1))
                                    k)))
                             (tok (substring str (+ i 1) atom-end)))
                        (if (wire-safe-sharp-atom? tok)
                            (call-with-values (lambda () (wire-finish-datum stack depth))
                              (lambda (st2 d2) (loop atom-end st2 d2 curly?)))
                            'unsafe-sharp)))))
                   (else
                    ;; Non-strict depth scan: accept array prefixes & sharp atoms
                    (let ((pref-end
                           (let scan-pref ((j (+ i 1)))
                             (if (and (< j len) (wire-array-prefix-char? (string-ref str j)))
                                 (scan-pref (+ j 1))
                                 j))))
                      (if (and (< pref-end len)
                               (char=? (string-ref str pref-end) #\())
                          (loop pref-end stack depth curly?)
                          (let ((atom-end
                                 (let scan-rest ((k pref-end))
                                   (if (and (< k len)
                                            (not (wire-token-delimiter? (string-ref str k)
                                                                        curly?
                                                                        r7rs-symbols?)))
                                       (scan-rest (+ k 1))
                                       k))))
                            (call-with-values (lambda () (wire-finish-datum stack depth))
                              (lambda (st2 d2) (loop atom-end st2 d2 curly?)))))))))))
           (else
            ;; Ordinary atom token (symbol, number, dot)
            (let ((atom-end
                   (let scan-atom ((j (+ i 1)))
                     (if (and (< j len)
                              (not (wire-token-delimiter? (string-ref str j)
                                                          curly?
                                                          r7rs-symbols?)))
                         (scan-atom (+ j 1))
                         j))))
              (call-with-values (lambda () (wire-finish-datum stack depth))
                (lambda (st2 d2) (loop atom-end st2 d2 curly?))))))))))))

(define* (sexp-exceeds-depth? str #:optional (max-depth %wire-max-sexp-depth))
  (unless (string? str)
    (raise-assertion-error 'sexp-exceeds-depth?
                           (format #f "expected string, got ~s" str)))
  (unless (exact-nonneg-int? max-depth)
    (raise-assertion-error 'sexp-exceeds-depth?
                           (format #f "max-depth must be non-negative integer, got ~s"
                                   max-depth)))
  (eq? (wire-scan-sexp str max-depth #f #t #f #f) 'exceeds-depth))

;;; --- S-expression body encode / decode ---

(define* (decode-sexp-body bv #:key (max-depth %wire-max-sexp-depth))
  (unless (bytevector? bv)
    (raise-assertion-error 'decode-sexp-body
                           (format #f "expected bytevector, got ~s" bv)))
  (unless (exact-nonneg-int? max-depth)
    (raise-assertion-error 'decode-sexp-body
                           (format #f "max-depth must be non-negative integer, got ~s"
                                   max-depth)))
  (let ((utf-res (utf8->string-strict bv)))
    (if (err? utf-res)
        (err (make-wire-error 'parse-error
                              RPC_ERR_PARSE
                              (format-utf8-error (err-error utf-res))))
        (let* ((text (ok-value utf-res))
               (ropts (read-options))
               (curly? (and (memq 'curly-infix ropts) #t))
               (r7rs-syms? (and (memq 'r7rs-symbols ropts) #t))
               (kw-tail (memq 'keywords ropts))
               (prefix-kw? (and kw-tail (pair? (cdr kw-tail)) (eq? (cadr kw-tail) 'prefix)))
               (scan-res (wire-scan-sexp text max-depth curly? r7rs-syms? prefix-kw? #t)))
          (cond
           ((eq? scan-res 'directive)
            (err (make-wire-error
                  'parse-error
                  RPC_ERR_PARSE
                  "reader directives (#!...) are not permitted in S-expression body")))
           ((eq? scan-res 'unsafe-sharp)
            (err (make-wire-error
                  'parse-error
                  RPC_ERR_PARSE
                  "unsupported or unsafe sharp syntax (#...) in S-expression body")))
           ((eq? scan-res 'exceeds-depth)
            (err (make-wire-error
                  'parse-error
                  RPC_ERR_PARSE
                  (format #f "S-expression depth exceeds limit (~a)" max-depth))))
           (else
            (with-exception-handler
              (lambda (ex)
                (err (make-wire-error
                      'parse-error
                      RPC_ERR_PARSE
                      (if (exception-with-message? ex)
                          (format #f "S-expression read error: ~a"
                                  (exception-message ex))
                          (format #f "S-expression read error: ~s" ex)))))
              (lambda ()
                (let ((p (open-input-string text)))
                  (with-exception-handler
                    (lambda (ex)
                      (false-if-exception (close-port p))
                      (raise-exception ex))
                    (lambda ()
                      (with-fluid* read-eval? #f
                        (lambda ()
                          (let* ((first (read p))
                                 (second (if (eof-object? first) first (read p))))
                            (close-port p)
                            (cond
                             ((eof-object? first)
                              (err (make-wire-error 'parse-error
                                                    RPC_ERR_PARSE
                                                    "empty S-expression body")))
                             ((not (eof-object? second))
                              (err (make-wire-error 'parse-error
                                                    RPC_ERR_PARSE
                                                    "trailing tokens after S-expression body")))
                             (else
                              (ok first)))))))
                    #:unwind? #t)))
              #:unwind? #t)))))))

(define (wire-validate-writable-datum datum max-depth max-bytes)
  ;; Pre-flight cycle, depth, bignum, and shared-DAG amplification guard
  ;; returning 'ok, 'cycle, 'exceeds-depth, or 'too-large.
  (let ((visiting (make-hash-table 64))
        (budget max-bytes)
        (failure #f))
    (define (charge! cost)
      (set! budget (- budget cost))
      (when (< budget 0)
        (set! failure 'too-large)))
    (define (visit x depth)
      (unless failure
        (cond
         ((pair? x)
          (let ((next-depth (+ depth 1)))
            (if (> next-depth max-depth)
                (set! failure 'exceeds-depth)
                (let ((spine '()))
                  (let spine-loop ((cur x))
                    (unless failure
                      (cond
                       ((pair? cur)
                        (if (hashq-ref visiting cur)
                            (set! failure 'cycle)
                            (begin
                              (hashq-set! visiting cur #t)
                              (set! spine (cons cur spine))
                              (charge! 1)
                              (unless failure
                                (visit (car cur) next-depth)
                                (unless failure
                                  (spine-loop (cdr cur)))))))
                       ((null? cur) #f)
                       (else
                        (charge! 1)
                        (visit cur next-depth)))))
                  (for-each (lambda (cell) (hashq-remove! visiting cell))
                            spine)))))
         ((vector? x)
          (let ((next-depth (+ depth 1)))
            (cond
             ((> next-depth max-depth)
              (set! failure 'exceeds-depth))
             ((hashq-ref visiting x)
              (set! failure 'cycle))
             (else
              (let ((vlen (vector-length x)))
                (charge! (+ 3 (if (> vlen 1) (- vlen 1) 0)))
                (unless failure
                  (hashq-set! visiting x #t)
                  (let vloop ((i 0))
                    (when (and (not failure) (< i vlen))
                      (visit (vector-ref x i) next-depth)
                      (vloop (+ i 1))))
                  (hashq-remove! visiting x)))))))
         ((string? x)
          (charge! (+ (string-length x) 2)))
         ((bytevector? x)
          (charge! (+ 5 (* (bytevector-length x) 2))))
         ((bitvector? x)
          (charge! (+ 2 (bitvector-length x))))
         ((symbol? x)
          (charge! (max 1 (string-length (symbol->string x)))))
         ((keyword? x)
          (charge! (+ 2 (string-length (symbol->string (keyword->symbol x))))))
         ((exact-integer? x)
          (charge! (max 1 (quotient (* (integer-length x) 3) 10))))
         ((and (rational? x) (exact? x))
          (charge! (+ 1
                      (max 1 (quotient (* (integer-length (numerator x)) 3) 10))
                      (max 1 (quotient (* (integer-length (denominator x)) 3) 10)))))
         ((null? x)
          (charge! 2))
         ((boolean? x)
          (charge! 2))
         ((char? x)
          (charge! 3))
         ((number? x)
          (charge! 2))
         (else
          (charge! 1)))))
    (visit datum 0)
    (or failure 'ok)))

(define* (encode-sexp-body datum
                           #:key
                           (max-depth %wire-max-sexp-depth)
                           (max-bytes %wire-max-body-bytes))
  (unless (exact-nonneg-int? max-depth)
    (raise-assertion-error 'encode-sexp-body
                           (format #f "max-depth must be non-negative integer, got ~s"
                                   max-depth)))
  (unless (exact-pos-int? max-bytes)
    (raise-assertion-error 'encode-sexp-body
                           (format #f "max-bytes must be positive integer, got ~s"
                                   max-bytes)))
  (let ((check (wire-validate-writable-datum datum max-depth max-bytes)))
    (cond
     ((eq? check 'cycle)
      (err (make-wire-error 'parse-error
                            RPC_ERR_INTERNAL
                            "cannot encode cyclic S-expression datum")))
     ((eq? check 'exceeds-depth)
      (err (make-wire-error 'parse-error
                            RPC_ERR_INTERNAL
                            (format #f "S-expression datum depth exceeds limit (~a)"
                                    max-depth))))
     ((eq? check 'too-large)
      (err (make-wire-error 'frame-too-large
                            RPC_ERR_FRAME_TOO_LARGE
                            (format #f "S-expression datum exceeds maximum size (~a bytes)"
                                    max-bytes))))
     (else
      (with-exception-handler
        (lambda (ex)
          (err (make-wire-error
                'parse-error
                RPC_ERR_INTERNAL
                (if (exception-with-message? ex)
                    (format #f "S-expression write error: ~a" (exception-message ex))
                    (format #f "S-expression write error: ~s" ex)))))
        (lambda ()
          (let ((p (open-output-string)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception (close-port p))
                (raise-exception ex))
              (lambda ()
                (write datum p)
                (let* ((s (get-output-string p))
                       (bv (string->utf8 s)))
                  (close-port p)
                  (if (> (bytevector-length bv) max-bytes)
                      (err (make-wire-error
                            'frame-too-large
                            RPC_ERR_FRAME_TOO_LARGE
                            (format #f "encoded S-expression body (~a bytes) exceeds limit (~a)"
                                    (bytevector-length bv) max-bytes)))
                      (ok bv))))
              #:unwind? #t)))
        #:unwind? #t)))))

;;; --- Tolerant Versioned RPC Envelope Schema ---

(define-wire-schema %rpc-envelope-schema 1
  (request
   (id #t #f)
   (method #t #f)
   (params #f '()))
  (notification
   (method #t #f)
   (params #f '()))
  (response-ok
   (id #t #f)
   (result #t #f))
  (response-err
   (id #t #f)
   (code #t -32603)
   (message #t "")
   (data #f #f)))

(define (valid-rpc-id? x)
  (or (exact-nonneg-int? x)
      (and (string? x)
           (> (string-length x) 0)
           (<= (string-length x) %wire-max-rpc-id-length)
           (not (string-index x #\nul)))))

(define (wire-method-segment-char? ch)
  (let ((cp (char->integer ch)))
    (or (and (>= cp 97) (<= cp 122))   ; a-z
        (and (>= cp 65) (<= cp 90))    ; A-Z
        (and (>= cp 48) (<= cp 57))    ; 0-9
        (char=? ch #\-)
        (char=? ch #\_))))

(define (valid-rpc-method? x)
  (and (symbol? x)
       (let* ((s (symbol->string x))
              (len (string-length s))
              (slash (string-index s #\/)))
         (and slash
              (> slash 0)
              (< (+ slash 1) len)
              (not (string-index s #\/ (+ slash 1)))
              (let loop ((i 0))
                (or (>= i len)
                    (and (or (= i slash)
                             (wire-method-segment-char? (string-ref s i)))
                         (loop (+ i 1)))))))))

(define (wire-encode-envelope-or-raise who tag fields)
  (let ((res (wire-encode %rpc-envelope-schema tag fields)))
    (if (ok? res)
        (ok-value res)
        (raise-assertion-error who (format-kernel-error (err-error res))))))

(define* (make-rpc-request id method #:optional (params '()))
  (unless (valid-rpc-id? id)
    (raise-assertion-error 'make-rpc-request
                           (format #f "invalid RPC id: ~s" id)))
  (unless (valid-rpc-method? method)
    (raise-assertion-error 'make-rpc-request
                           (format #f "invalid slash-namespaced RPC method: ~s" method)))
  (unless (symbol-alist? params)
    (raise-assertion-error 'make-rpc-request
                           (format #f "params must be a symbol alist, got ~s" params)))
  (wire-encode-envelope-or-raise 'make-rpc-request
                                 'request
                                 `((id . ,id)
                                   (method . ,method)
                                   (params . ,params))))

(define* (make-rpc-notification method #:optional (params '()))
  (unless (valid-rpc-method? method)
    (raise-assertion-error 'make-rpc-notification
                           (format #f "invalid slash-namespaced RPC method: ~s" method)))
  (unless (symbol-alist? params)
    (raise-assertion-error 'make-rpc-notification
                           (format #f "params must be a symbol alist, got ~s" params)))
  (wire-encode-envelope-or-raise 'make-rpc-notification
                                 'notification
                                 `((method . ,method)
                                   (params . ,params))))

(define (make-rpc-response-ok id result)
  (unless (valid-rpc-id? id)
    (raise-assertion-error 'make-rpc-response-ok
                           (format #f "invalid RPC id: ~s" id)))
  (wire-encode-envelope-or-raise 'make-rpc-response-ok
                                 'response-ok
                                 `((id . ,id)
                                   (result . ,result))))

(define* (make-rpc-response-err id code message #:key (data #f))
  (unless (or (not id) (valid-rpc-id? id))
    (raise-assertion-error 'make-rpc-response-err
                           (format #f "invalid RPC error id: ~s" id)))
  (unless (and (integer? code) (exact? code))
    (raise-assertion-error 'make-rpc-response-err
                           (format #f "error code must be exact integer, got ~s" code)))
  (unless (string? message)
    (raise-assertion-error 'make-rpc-response-err
                           (format #f "error message must be string, got ~s" message)))
  (wire-encode-envelope-or-raise 'make-rpc-response-err
                                 'response-err
                                 `((id . ,id)
                                   (code . ,code)
                                   (message . ,message)
                                   (data . ,data))))

(define* (make-rpc-log-error code message #:key (data #f))
  (unless (and (integer? code) (exact? code))
    (raise-assertion-error 'make-rpc-log-error
                           (format #f "error code must be exact integer, got ~s" code)))
  (unless (string? message)
    (raise-assertion-error 'make-rpc-log-error
                           (format #f "error message must be string, got ~s" message)))
  (make-rpc-notification 'log/error
                         `((code . ,code)
                           (message . ,message)
                           (data . ,data))))

(define* (encode-rpc-frame envelope #:key (max-body-bytes %wire-max-body-bytes))
  (unless (exact-pos-int? max-body-bytes)
    (raise-assertion-error 'encode-rpc-frame
                           (format #f "max-body-bytes must be positive integer, got ~s"
                                   max-body-bytes)))
  (result-and-then
   (encode-sexp-body envelope #:max-bytes max-body-bytes)
   (lambda (body-bv)
     (encode-frame body-bv #:max-body-bytes max-body-bytes))))

(define (wire-validate-decoded-message msg)
  (if (wire-unknown? msg)
      (ok msg)
      (let ((tag (car msg))
            (fields (cdr msg)))
        (case tag
          ((request)
           (let ((id (assq-ref fields 'id))
                 (method (assq-ref fields 'method))
                 (params (assq-ref fields 'params)))
             (cond
              ((not (valid-rpc-id? id))
               (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                     "request id must be non-negative integer or non-empty string")))
              ((not (valid-rpc-method? method))
               (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                     "request method must be slash-namespaced symbol")))
              ((not (symbol-alist? params))
               (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                     "request params must be a symbol alist")))
              (else (ok msg)))))
          ((notification)
           (let ((method (assq-ref fields 'method))
                 (params (assq-ref fields 'params)))
             (cond
              ((not (valid-rpc-method? method))
               (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                     "notification method must be slash-namespaced symbol")))
              ((not (symbol-alist? params))
               (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                     "notification params must be a symbol alist")))
              (else (ok msg)))))
          ((response-ok)
           (let ((id (assq-ref fields 'id)))
             (if (valid-rpc-id? id)
                 (ok msg)
                 (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                       "response-ok id is invalid")))))
          ((response-err)
           (let ((id (assq-ref fields 'id))
                 (code (assq-ref fields 'code))
                 (message (assq-ref fields 'message)))
             (cond
              ((not (or (not id) (valid-rpc-id? id)))
               (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                     "response-err id is invalid")))
              ((not (and (integer? code) (exact? code)))
               (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                     "response-err code must be exact integer")))
              ((not (string? message))
               (err (make-wire-error 'invalid-request RPC_ERR_INVALID_REQUEST
                                     "response-err message must be string")))
              (else (ok msg)))))
          (else
           (ok msg))))))

(define* (decode-rpc-message body-bv #:key (max-depth %wire-max-sexp-depth))
  (result-and-then
   (decode-sexp-body body-bv #:max-depth max-depth)
   (lambda (datum)
     (let ((decoded (wire-decode %rpc-envelope-schema datum
                                 #:min-version %wire-protocol-version
                                 #:max-version %wire-protocol-version)))
       (if (err? decoded)
           (err (make-wire-error 'invalid-request
                                 RPC_ERR_INVALID_REQUEST
                                 (format-kernel-error (err-error decoded))))
           (wire-validate-decoded-message (ok-value decoded)))))))
