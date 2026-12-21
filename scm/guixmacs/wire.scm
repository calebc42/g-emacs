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
  #:use-module (guixmacs contracts)
  #:export (;; Protocol version & hard wire limits (EBP SPEC §6.1 / §6.2)
            %wire-protocol-version
            %wire-max-header-bytes
            %wire-max-body-bytes
            %wire-max-sexp-depth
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

;;; --- Small validation helpers ---

(define (wire-exact-nonneg? x)
  (and (integer? x) (exact? x) (>= x 0)))

(define (wire-exact-pos? x)
  (and (integer? x) (exact? x) (> x 0)))

(define (wire-validate-bv-slice who bv start count)
  (unless (bytevector? bv)
    (raise-assertion-error who (format #f "expected bytevector, got ~s" bv)))
  (let ((blen (bytevector-length bv)))
    (unless (and (wire-exact-nonneg? start) (<= start blen))
      (raise-assertion-error
       who
       (format #f "start out of range [0, ~a]: ~s" blen start)))
    (let ((avail (- blen start)))
      (cond
       ((not count) avail)
       ((and (wire-exact-nonneg? count) (<= count avail)) count)
       (else
        (raise-assertion-error
         who
         (format #f "count out of range [0, ~a]: ~s" avail count)))))))

(define (wire-alist? xs)
  (and (list? xs)
       (every (lambda (entry) (and (pair? entry) (symbol? (car entry)))) xs)))

;;; --- EBP §6.1 / §6.2 Content-Length framing ---

(define-record-type <frame-decoder>
  (%make-frame-decoder max-header-bytes max-body-bytes buf start len parsed-header)
  frame-decoder?
  (max-header-bytes wire-dec-max-header)
  (max-body-bytes wire-dec-max-body)
  (buf wire-dec-buf wire-dec-set-buf!)
  (start wire-dec-start wire-dec-set-start!)
  (len wire-dec-len wire-dec-set-len!)
  ;; #f or (header-total-bytes . body-length)
  (parsed-header wire-dec-parsed-header wire-dec-set-parsed-header!))

(define* (make-frame-decoder #:key
                             (max-header-bytes %wire-max-header-bytes)
                             (max-body-bytes %wire-max-body-bytes))
  (unless (wire-exact-pos? max-header-bytes)
    (raise-assertion-error
     'make-frame-decoder
     (format #f "max-header-bytes must be a positive exact integer, got ~s"
             max-header-bytes)))
  (unless (wire-exact-pos? max-body-bytes)
    (raise-assertion-error
     'make-frame-decoder
     (format #f "max-body-bytes must be a positive exact integer, got ~s"
             max-body-bytes)))
  (%make-frame-decoder max-header-bytes max-body-bytes
                       (make-bytevector 1024 0) 0 0 #f))

(define (wire-assert-decoder who dec)
  (unless (frame-decoder? dec)
    (raise-assertion-error who (format #f "expected frame-decoder, got ~s" dec))))

(define (frame-decoder-pending-bytes dec)
  (wire-assert-decoder 'frame-decoder-pending-bytes dec)
  (wire-dec-len dec))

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
  (let ((n (wire-validate-bv-slice 'frame-decoder-feed! bv start count)))
    (when (> n 0)
      (wire-dec-ensure-space! dec n)
      (let ((buf (wire-dec-buf dec))
            (dest (+ (wire-dec-start dec) (wire-dec-len dec))))
        (bytevector-copy! bv start buf dest n)
        (wire-dec-set-len! dec (+ (wire-dec-len dec) n))))
    (wire-dec-len dec)))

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
      (let loop ((i s) (acc 0))
        (if (>= i e)
            (ok acc)
            (let ((b (bytevector-u8-ref buf i)))
              (if (and (>= b 48) (<= b 57))
                  (let ((next (+ (* acc 10) (- b 48))))
                    (if (> next max-body)
                        (err (make-wire-error
                              'frame-too-large
                              RPC_ERR_FRAME_TOO_LARGE
                              (format #f "Content-Length exceeds maximum body size (~a bytes)"
                                      max-body)))
                        (loop (+ i 1) next)))
                  (err (make-wire-error
                        'frame-close
                        RPC_ERR_PARSE
                        "non-decimal byte in Content-Length header value"))))))))))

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
                    (err (make-wire-error
                          'frame-too-large
                          RPC_ERR_FRAME_TOO_LARGE
                          (format #f "frame header exceeds ~a bytes" max-hdr)))
                    (ok #f)))
               ((> (+ hend 4) max-hdr)
                (err (make-wire-error
                      'frame-too-large
                      RPC_ERR_FRAME_TOO_LARGE
                      (format #f "frame header exceeds ~a bytes" max-hdr))))
               (else
                (let ((hdr-res (wire-parse-header-block buf st hend max-body)))
                  (if (err? hdr-res)
                      hdr-res
                      (let ((header-total (+ hend 4))
                            (body-len (ok-value hdr-res)))
                        (wire-dec-set-parsed-header! dec (cons header-total body-len))
                        (if (< ln (+ header-total body-len))
                            (ok #f)
                            (wire-dec-consume-body! dec header-total body-len))))))))))))

(define (frame-decoder-finish! dec)
  (wire-assert-decoder 'frame-decoder-finish! dec)
  (if (= (wire-dec-len dec) 0)
      (ok #t)
      (err (make-wire-error 'frame-incomplete
                            RPC_ERR_PARSE
                            (format #f "unexpected EOF with ~a unread frame bytes"
                                    (wire-dec-len dec))))))

(define* (encode-frame body-bv #:key (max-body-bytes %wire-max-body-bytes))
  (unless (bytevector? body-bv)
    (raise-assertion-error 'encode-frame
                           (format #f "expected bytevector, got ~s" body-bv)))
  (unless (wire-exact-pos? max-body-bytes)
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

;;; --- Linear pre-parse S-expression nesting depth guard ---

(define (wire-char-delimiter? ch)
  (or (char-whitespace? ch)
      (memv ch '(#\( #\) #\[ #\] #\" #\;))))

(define* (sexp-exceeds-depth? str #:optional (max-depth %wire-max-sexp-depth))
  (unless (string? str)
    (raise-assertion-error 'sexp-exceeds-depth?
                           (format #f "expected string, got ~s" str)))
  (unless (wire-exact-nonneg? max-depth)
    (raise-assertion-error 'sexp-exceeds-depth?
                           (format #f "max-depth must be non-negative integer, got ~s"
                                   max-depth)))
  (let ((len (string-length str)))
    (let loop ((i 0) (depth 0) (qrun 0) (mode 'normal) (block-depth 0))
      (cond
       ((or (> depth max-depth) (> (+ depth qrun) max-depth)) #t)
       ((>= i len) #f)
       ((eq? mode 'string)
        (let ((ch (string-ref str i)))
          (cond
           ((char=? ch #\\) (loop (+ i 2) depth 0 'string 0))
           ((char=? ch #\") (loop (+ i 1) depth 0 'normal 0))
           (else (loop (+ i 1) depth 0 'string 0)))))
       ((eq? mode 'line-comment)
        (let ((ch (string-ref str i)))
          (if (char=? ch #\newline)
              (loop (+ i 1) depth qrun 'normal 0)
              (loop (+ i 1) depth qrun 'line-comment 0))))
       ((eq? mode 'block-comment)
        (let ((ch (string-ref str i))
              (next (and (< (+ i 1) len) (string-ref str (+ i 1)))))
          (cond
           ((and (char=? ch #\#) next (char=? next #\|))
            (loop (+ i 2) depth qrun 'block-comment (+ block-depth 1)))
           ((and (char=? ch #\|) next (char=? next #\#))
            (if (<= block-depth 1)
                (loop (+ i 2) depth qrun 'normal 0)
                (loop (+ i 2) depth qrun 'block-comment (- block-depth 1))))
           (else
            (loop (+ i 1) depth qrun 'block-comment block-depth)))))
       (else
        (let ((ch (string-ref str i)))
          (cond
           ((char=? ch #\")
            (loop (+ i 1) depth 0 'string 0))
           ((char=? ch #\;)
            (loop (+ i 1) depth qrun 'line-comment 0))
           ((and (char=? ch #\#) (< (+ i 1) len))
            (let ((nch (string-ref str (+ i 1))))
              (cond
               ((char=? nch #\|)
                (loop (+ i 2) depth qrun 'block-comment 1))
               ((char=? nch #\\)
                ;; Character literal: #\x or #\newline
                (let ((after (+ i 2)))
                  (if (>= after len)
                      (loop len depth 0 'normal 0)
                      (let skip ((j (+ after 1)))
                        (if (and (< j len)
                                 (not (wire-char-delimiter? (string-ref str j))))
                            (skip (+ j 1))
                            (loop j depth 0 'normal 0))))))
               ((memv nch '(#\' #\` #\,))
                (loop (+ i 2) depth (+ qrun 1) 'normal 0))
               (else
                (loop (+ i 1) depth 0 'normal 0)))))
           ((or (char=? ch #\() (char=? ch #\[))
            (loop (+ i 1) (+ depth 1) 0 'normal 0))
           ((or (char=? ch #\)) (char=? ch #\]))
            (loop (+ i 1) (max 0 (- depth 1)) 0 'normal 0))
           ((or (char=? ch #\') (char=? ch #\`) (char=? ch #\,))
            (loop (+ i 1) depth (+ qrun 1) 'normal 0))
           ((char-whitespace? ch)
            (loop (+ i 1) depth qrun 'normal 0))
           (else
            (loop (+ i 1) depth 0 'normal 0)))))))))

;;; --- S-expression body encode / decode ---

(define* (decode-sexp-body bv #:key (max-depth %wire-max-sexp-depth))
  (unless (bytevector? bv)
    (raise-assertion-error 'decode-sexp-body
                           (format #f "expected bytevector, got ~s" bv)))
  (let ((utf-res (utf8->string-strict bv)))
    (if (err? utf-res)
        (err (make-wire-error 'parse-error
                              RPC_ERR_PARSE
                              (format-utf8-error (err-error utf-res))))
        (let ((text (ok-value utf-res)))
          (if (sexp-exceeds-depth? text max-depth)
              (err (make-wire-error
                    'parse-error
                    RPC_ERR_PARSE
                    (format #f "S-expression depth exceeds limit (~a)" max-depth)))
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
                        (ok first))))))
                #:unwind? #t))))))

(define (encode-sexp-body datum)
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
        (write datum p)
        (let ((s (get-output-string p)))
          (close-port p)
          (ok (string->utf8 s)))))
    #:unwind? #t))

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
  (or (wire-exact-nonneg? x)
      (and (string? x)
           (> (string-length x) 0)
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
  (unless (wire-alist? params)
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
  (unless (wire-alist? params)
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
  (result-and-then
   (encode-sexp-body envelope)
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
              ((not (wire-alist? params))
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
              ((not (wire-alist? params))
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
