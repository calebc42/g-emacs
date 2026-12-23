;;; guixmacs --- SRFI-64 unit, wire, RPC & end-to-end test suite for (guixmacs wire) & (guixmacs repl)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-64)
             (srfi srfi-1)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 binary-ports)
             (ice-9 exceptions)
             (ice-9 popen)
             (ice-9 ports)
             (ice-9 rdelim)
             (ice-9 textual-ports)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs env)
             (guixmacs contracts)
             (guixmacs kernel reactor)
             (guixmacs kernel pool)
             (guixmacs kernel pty)
             (guixmacs image)
             (guixmacs inspect)
             (guixmacs wire)
             (guixmacs rpc)
             (guixmacs repl)
             (fibers)
             (fibers channels)
             (fibers conditions)
             (fibers operations)
             ((fibers timers) #:select (sleep-operation)))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-repl.scm"))
                "/test-support.scm"))

;;; --- Helpers ---

(define (raw-send-all sock bv)
  (let ((total (bytevector-length bv))
        (fd (port->fdes sock)))
    (let loop ((off 0))
      (when (< off total)
        (let* ((chunk (if (= off 0)
                          bv
                          (let ((s (make-bytevector (- total off) 0)))
                            (bytevector-copy! bv off s 0 (- total off))
                            s)))
               (n (catch 'system-error
                    (lambda () (send sock chunk))
                    (lambda args
                      (let ((eno (system-error-errno args)))
                        (if (or (= eno EAGAIN) (= eno EWOULDBLOCK))
                            #f
                            (apply throw args)))))))
          (if n
              (loop (+ off n))
              (begin
                (await-fd-writable fd)
                (loop off))))))))

(define (raw-read-one-frame sock dec)
  (let ((buf (make-bytevector 4096 0))
        (fd (port->fdes sock)))
    (let loop ()
      (let ((fres (frame-decoder-next! dec)))
        (cond
         ((err? fres) fres)
         ((ok-value fres) fres)
         (else
          (let ((n (catch 'system-error
                     (lambda () (recv! sock buf))
                     (lambda args
                       (let ((eno (system-error-errno args)))
                         (if (or (= eno EAGAIN) (= eno EWOULDBLOCK))
                             #f
                             (apply throw args)))))))
            (cond
             ((not n)
              (await-fd-readable fd)
              (loop))
             ((= n 0)
              (ok 'eof))
             (else
              (frame-decoder-feed! dec buf 0 n)
              (loop))))))))))

(define (run-shell-capture cmd)
  (let* ((p (open-input-pipe cmd))
         (out (get-string-all p))
         (st (close-pipe p)))
    (cons (status:exit-val st) (if (eof-object? out) "" out))))

(define (shell-quote s)
  (string-append "'" (string-join (string-split s #\') "'\\''") "'"))

(define (string-contains-sub? hay needle)
  (and (string? hay) (string? needle) (string-contains hay needle) #t))

(define %guixmacs-bin
  (or (false-if-exception (readlink "/proc/self/exe"))
      (string-append (getcwd) "/build/guixmacs")))

;;; =========================================================================
;;; Test Suite Begin
;;; =========================================================================

(test-begin "guixmacs-repl")

;;; -------------------------------------------------------------------------
;;; Group 1: Pure (guixmacs wire) framing & EBP §6.2 adversarial goldens
;;; -------------------------------------------------------------------------

(test-group "wire-framing-and-codec"
  ;; Basic encode/decode round-trip
  (let* ((body (string->utf8 "(+ 1 2)"))
         (enc (encode-frame body)))
    (test-assert "encode-frame succeeds" (ok? enc))
    (let ((dec (make-frame-decoder)))
      (frame-decoder-feed! dec (ok-value enc))
      (let ((f (frame-decoder-next! dec)))
        (test-assert "decode single frame ok" (ok? f))
        (test-equal "decoded body exact bytes" body (ok-value f))
        (test-equal "decoder drained" 0 (frame-decoder-pending-bytes dec))
        (test-assert "clean EOF finish ok" (ok? (frame-decoder-finish! dec))))))

  ;; Empty body (Content-Length: 0)
  (let* ((enc (encode-frame (make-bytevector 0)))
         (dec (make-frame-decoder)))
    (test-assert "encode empty frame ok" (ok? enc))
    (frame-decoder-feed! dec (ok-value enc))
    (let ((f (frame-decoder-next! dec)))
      (test-assert "decode empty frame ok" (ok? f))
      (test-equal "empty body length 0" 0 (bytevector-length (ok-value f)))))

  ;; Byte-by-byte trickle feeding + pipelined frames
  (let* ((f1 (ok-value (encode-frame (string->utf8 "alpha"))))
         (f2 (ok-value (encode-frame (string->utf8 "beta"))))
         (combined (bv-concat f1 f2))
         (dec (make-frame-decoder))
         (got '()))
    (let loop ((i 0))
      (when (< i (bytevector-length combined))
        (frame-decoder-feed! dec combined i 1)
        (let ((r (frame-decoder-next! dec)))
          (when (and (ok? r) (ok-value r))
            (set! got (cons (utf8->string-lossy (ok-value r)) got))))
        (loop (+ i 1))))
    (test-equal "byte-by-byte pipelined frames" '("alpha" "beta") (reverse got))
    (test-equal "pending zero after trickle" 0 (frame-decoder-pending-bytes dec)))

  ;; Case-insensitive Content-Length, OWS spaces/tabs, unknown header ignored
  (let ((dec (make-frame-decoder)))
    (frame-decoder-feed!
     dec
     (string->utf8 "X-Custom: hello\r\ncOnTeNt-LeNgTh:\t 4 \t\r\n\r\nping"))
    (let ((r (frame-decoder-next! dec)))
      (test-assert "case-insensitive header + OWS ok" (ok? r))
      (test-equal "body ping" "ping" (utf8->string-lossy (ok-value r)))))

  ;; EBP §6.2 adversarial header rejections
  (for-each
   (lambda (case-pair)
     (let* ((label (car case-pair))
            (raw (cadr case-pair))
            (expected-kind (caddr case-pair))
            (dec (make-frame-decoder #:max-header-bytes 64 #:max-body-bytes 1024)))
       (frame-decoder-feed! dec (string->utf8 raw))
       (let ((r (frame-decoder-next! dec)))
         (test-assert (string-append "reject " label) (err? r))
         (test-equal (string-append "kind " label)
                     expected-kind
                     (wire-error-kind (err-error r))))))
   `(("leading-zero"       "Content-Length: 05\r\n\r\nhello"                  frame-close)
     ("plus-sign"          "Content-Length: +5\r\n\r\nhello"                  frame-close)
     ("minus-sign"         "Content-Length: -1\r\n\r\n"                       frame-close)
     ("empty-cl"           "Content-Length:   \r\n\r\n"                       frame-close)
     ("non-decimal"        "Content-Length: 12a\r\n\r\n"                      frame-close)
     ("probe-w2a-garbage"  "Content-Length: 99999999abc\r\n\r\n"              frame-close)
     ("duplicate-cl"       "Content-Length: 2\r\nContent-Length: 2\r\n\r\nhi" frame-close)
     ("missing-cl"         "X-Other: foo\r\n\r\nhi"                           frame-close)
     ("bare-lf"            "Content-Length: 2\nX-Evil: 1\r\n\r\nhi"           frame-close)
     ("space-in-name"      "Content Length: 2\r\n\r\nhi"                      frame-close)
     ("oversized-body"     "Content-Length: 99999999\r\n\r\n"                 frame-too-large)
     ("oversized-hdr-open" ,(make-string 100 #\A)                             frame-too-large)
     ("oversized-hdr-done" ,(string-append "X-Pad: " (make-string 70 #\A) "\r\nContent-Length: 0\r\n\r\n")
                                                                              frame-too-large)))

  ;; <frame-decoder> terminal failed? latch (Finding #7)
  (let ((dec (make-frame-decoder #:max-header-bytes 64 #:max-body-bytes 1024)))
    (test-assert "fresh decoder not failed" (not (frame-decoder-failed? dec)))
    (frame-decoder-feed! dec (string->utf8 "Content-Length: 99999999abc\r\n\r\n"))
    (let ((r1 (frame-decoder-next! dec)))
      (test-assert "PROBE-W2a fails" (err? r1))
      (test-equal "PROBE-W2a code -32700" RPC_ERR_PARSE (wire-error-code (err-error r1)))
      (test-equal "PROBE-W2a kind frame-close" 'frame-close (wire-error-kind (err-error r1)))
      (test-assert "decoder latched failed?" (frame-decoder-failed? dec))
      (test-equal "failed decoder drops pending bytes" 0 (frame-decoder-pending-bytes dec))
      ;; Subsequent feed is ignored (no buffer growth) and next!/finish! return latched error
      (test-equal "failed decoder feed returns 0" 0
                  (frame-decoder-feed! dec (ok-value (encode-frame (string->utf8 "(+ 1 2)")))))
      (test-equal "failed decoder pending stays 0" 0 (frame-decoder-pending-bytes dec))
      (let ((r2 (frame-decoder-next! dec))
            (fin (frame-decoder-finish! dec)))
        (test-assert "latched next! returns err" (err? r2))
        (test-equal "latched next! same kind" 'frame-close (wire-error-kind (err-error r2)))
        (test-assert "latched finish! returns err" (err? fin))
        (test-equal "latched finish! same kind" 'frame-close (wire-error-kind (err-error fin))))))

  ;; String RPC ID max-length cap (Finding #7)
  (let* ((max-id (make-string %wire-max-rpc-id-length #\a))
         (over-id (make-string (+ %wire-max-rpc-id-length 1) #\a)))
    (test-assert "256-char string RPC ID valid" (valid-rpc-id? max-id))
    (test-assert "257-char string RPC ID invalid" (not (valid-rpc-id? over-id)))
    (let ((ok-dec (decode-rpc-message
                   (ok-value (encode-sexp-body
                              `(request 1 ((id . ,max-id) (method . rpc/ping) (params . ())))))))
          (bad-dec (decode-rpc-message
                    (ok-value (encode-sexp-body
                               `(request 1 ((id . ,over-id) (method . rpc/ping) (params . ()))))))))
      (test-assert "256-char string RPC ID decodes ok" (ok? ok-dec))
      (test-assert "257-char string RPC ID rejected" (err? bad-dec))
      (test-equal "257-char string RPC ID code -32600" RPC_ERR_INVALID_REQUEST
                  (wire-error-code (err-error bad-dec)))))

  ;; Mid-frame EOF -> frame-incomplete (also latches failed?)
  (let ((dec (make-frame-decoder)))
    (frame-decoder-feed! dec (string->utf8 "Content-Length: 10\r\n\r\nabc"))
    (test-equal "partial body returns #f" #f (ok-value (frame-decoder-next! dec)))
    (let ((fin (frame-decoder-finish! dec)))
      (test-assert "mid-frame EOF fails" (err? fin))
      (test-equal "mid-frame EOF kind" 'frame-incomplete (wire-error-kind (err-error fin)))
      (test-assert "mid-frame EOF latches failed?" (frame-decoder-failed? dec))))

  ;; Invalid UTF-8 & trailing tokens in S-exp body
  (let ((bad-utf8 (decode-sexp-body #u8(#xff #xfe))))
    (test-assert "invalid UTF-8 rejected" (err? bad-utf8))
    (test-equal "invalid UTF-8 code -32700" RPC_ERR_PARSE (wire-error-code (err-error bad-utf8))))
  (let ((trailing (decode-sexp-body (string->utf8 "(+ 1 2) 3"))))
    (test-assert "trailing tokens rejected" (err? trailing))
    (test-equal "trailing tokens code -32700" RPC_ERR_PARSE (wire-error-code (err-error trailing))))

  ;; sexp-exceeds-depth? skipping strings, comments & character literals
  (test-assert "depth 4 within limit 4" (not (sexp-exceeds-depth? "((((1))))" 4)))
  (test-assert "depth 5 exceeds limit 4" (sexp-exceeds-depth? "(((((1)))))" 4))
  (test-assert "parens in string ignored" (not (sexp-exceeds-depth? "(\"((((((((\")" 4)))
  (test-assert "parens in line comment ignored" (not (sexp-exceeds-depth? "; (((((((((\n(1)" 4)))
  (test-assert "parens in nested block comment ignored"
               (not (sexp-exceeds-depth? "#| ((( #| (((( |# ((( |# (1)" 4)))
  (test-assert "char literal #\\( ignored" (not (sexp-exceeds-depth? "(#\\( #\\( #\\( #\\( #\\()" 4)))
  (test-assert "quote bomb caught" (sexp-exceeds-depth? "''''''x" 4))

  ;; Finding #3 (PROBE-W1b–PROBE-W1g): depth bypasses, directives, & false positives
  ;; PROBE-W1b: ,@ and #,@ 5000x
  (let ((s-unq (string-append (apply string-append (make-list 5000 ",@")) "x"))
        (s-uns (string-append (apply string-append (make-list 5000 "#,@")) "x")))
    (test-assert "PROBE-W1b: ,@ x5000 exceeds depth" (sexp-exceeds-depth? s-unq 128))
    (let ((r (decode-sexp-body (string->utf8 s-unq))))
      (test-assert "PROBE-W1b: ,@ x5000 rejected by decode-sexp-body" (err? r))
      (test-equal "PROBE-W1b: ,@ x5000 RPC_ERR_PARSE" RPC_ERR_PARSE (wire-error-code (err-error r))))
    (test-assert "PROBE-W1b: #,@ x5000 exceeds depth" (sexp-exceeds-depth? s-uns 128))
    (let ((r (decode-sexp-body (string->utf8 s-uns))))
      (test-assert "PROBE-W1b: #,@ x5000 rejected by decode-sexp-body" (err? r))
      (test-equal "PROBE-W1b: #,@ x5000 RPC_ERR_PARSE" RPC_ERR_PARSE (wire-error-code (err-error r)))))

  ;; PROBE-W1c: #!curly-infix + 500 nested {...} & shallow directive rejection
  (let ((s-ci (string-append "#!curly-infix " (make-string 500 #\{) "1" (make-string 500 #\}))))
    (test-assert "PROBE-W1c: #!curly-infix 500 braces exceeds depth" (sexp-exceeds-depth? s-ci 128))
    (let ((r (decode-sexp-body (string->utf8 s-ci))))
      (test-assert "PROBE-W1c: #!curly-infix 500 braces rejected" (err? r))
      (test-equal "PROBE-W1c: #!curly-infix 500 braces RPC_ERR_PARSE"
                  RPC_ERR_PARSE (wire-error-code (err-error r)))))
  (for-each
   (lambda (pair)
     (let ((r (decode-sexp-body (string->utf8 (cdr pair)))))
       (test-assert (string-append "reject directive: " (car pair)) (err? r))
       (test-equal (string-append "directive RPC_ERR_PARSE: " (car pair))
                   RPC_ERR_PARSE (wire-error-code (err-error r)))))
   '(("curly-infix"                   . "#!curly-infix {1 + 2}")
     ("curly-infix-and-bracket-lists" . "#!curly-infix-and-bracket-lists {1 + 2}")
     ("fold-case"                     . "#!fold-case FOO")
     ("no-fold-case"                  . "#!no-fold-case FOO")
     ("r6rs"                          . "#!r6rs 1")
     ("fold-case-no-ws"               . "#!fold-case(FOO)")))

  ;; PROBE-W1d: alternating '( x128 (depth 256), boundary 64 vs 65, '#( x65, ,@( x65
  (let ((alt-128 (string-append (apply string-append (make-list 128 "'(")) "1" (make-string 128 #\))))
        (alt-64  (string-append (apply string-append (make-list 64  "'(")) "1" (make-string 64  #\))))
        (alt-65  (string-append (apply string-append (make-list 65  "'(")) "1" (make-string 65  #\))))
        (vec-65  (string-append (apply string-append (make-list 65 "'#(")) "1" (make-string 65  #\))))
        (uqs-65  (string-append (apply string-append (make-list 65 ",@(")) "1" (make-string 65  #\)))))
    (test-assert "PROBE-W1d: alternating '( x128 exceeds 128" (sexp-exceeds-depth? alt-128 128))
    (test-assert "PROBE-W1d: alternating '( x128 rejected" (err? (decode-sexp-body (string->utf8 alt-128))))
    (test-assert "PROBE-W1d: alternating '( x64 (depth 128) allowed" (not (sexp-exceeds-depth? alt-64 128)))
    (test-assert "PROBE-W1d: alternating '( x64 decodes ok" (ok? (decode-sexp-body (string->utf8 alt-64))))
    (test-assert "PROBE-W1d: alternating '( x65 (depth 130) exceeds 128" (sexp-exceeds-depth? alt-65 128))
    (test-assert "PROBE-W1d: alternating '( x65 rejected" (err? (decode-sexp-body (string->utf8 alt-65))))
    (test-assert "PROBE-W1d: alternating '#( x65 exceeds 128" (sexp-exceeds-depth? vec-65 128))
    (test-assert "PROBE-W1d: alternating ,@( x65 exceeds 128" (sexp-exceeds-depth? uqs-65 128)))

  ;; PROBE-W1e: #; x500, alternating '#;1 x200, #: x500, nested #| x200
  (let ((dc-500 (string-append (apply string-append (make-list 500 "#;")) "1"))
        (qdc-200 (string-append (apply string-append (make-list 200 "'#;1 ")) "x"))
        (kw-500 (string-append (apply string-append (make-list 500 "#:")) "foo"))
        (blk-200 (string-append (apply string-append (make-list 200 "#|"))
                                (apply string-append (make-list 200 "|#"))
                                " 1")))
    (test-assert "PROBE-W1e: #; x500 exceeds 128" (sexp-exceeds-depth? dc-500 128))
    (test-assert "PROBE-W1e: #; x500 rejected" (err? (decode-sexp-body (string->utf8 dc-500))))
    (test-assert "PROBE-W1e: alternating '#;1 x200 exceeds 128" (sexp-exceeds-depth? qdc-200 128))
    (test-assert "PROBE-W1e: alternating '#;1 x200 rejected" (err? (decode-sexp-body (string->utf8 qdc-200))))
    (test-assert "PROBE-W1e: #: x500 exceeds 128" (sexp-exceeds-depth? kw-500 128))
    (test-assert "PROBE-W1e: #: x500 rejected" (err? (decode-sexp-body (string->utf8 kw-500))))
    (test-assert "PROBE-W1e: nested #| x200 exceeds 128" (sexp-exceeds-depth? blk-200 128))
    (test-assert "PROBE-W1e: nested #| x200 rejected" (err? (decode-sexp-body (string->utf8 blk-200)))))

  ;; PROBE-W1f: directives inside string literals are preserved
  (let* ((req-str "(request 1 ((id . 1) (method . eval/region) (params . ((code . \"#!fold-case FOO\\n#!curly-infix {1 + 2}\")))))")
         (dec-res (decode-sexp-body (string->utf8 req-str))))
    (test-assert "PROBE-W1f: directive inside string literal decodes ok" (ok? dec-res))
    (test-equal "PROBE-W1f: directive string content preserved verbatim"
                "#!fold-case FOO\n#!curly-infix {1 + 2}"
                (assq-ref (assq-ref (caddr (ok-value dec-res)) 'params) 'code)))

  ;; PROBE-W1g: no false positives on |...|, #{...}#, #!...!# + parser-differential defense
  (test-assert "PROBE-W1g: vertical-bar symbol |(((((| no false positive"
               (not (sexp-exceeds-depth? "|(((((|" 4)))
  (test-assert "PROBE-W1g: escaped vertical-bar symbol no false positive"
               (not (sexp-exceeds-depth? "|a\\|(((((b|" 4)))
  (test-assert "PROBE-W1g: Guile extended symbol #{(((((#}# no false positive"
               (not (sexp-exceeds-depth? "#{(((((#}#" 4)))
  (test-assert "PROBE-W1g: Guile extended symbol #{a\\}\\}#(((((#}# no false positive"
               (not (sexp-exceeds-depth? "#{a\\}\\}#(((((#}#" 4)))
  (test-assert "PROBE-W1g: Guile extended symbol #{(((((#}# decodes ok"
               (ok? (decode-sexp-body (string->utf8 "#{(((((#}#"))))
  (test-assert "PROBE-W1g: #! ... !# comment no false positive"
               (not (sexp-exceeds-depth? "#! ((((( !# (1)" 4)))
  (test-assert "PROBE-W1g: #! ... !!# comment no false positive"
               (not (sexp-exceeds-depth? "#! ((( !!# (1)" 4)))
  (let ((r (decode-sexp-body (string->utf8 "#! ((((( !# (1)"))))
    (test-assert "PROBE-W1g: #! ... !# comment decodes ok" (ok? r))
    (test-equal "PROBE-W1g: #! ... !# decoded value" '(1) (ok-value r)))
  ;; Parser-differential defense: bare | when r7rs-symbols is disabled cannot hide parens
  (let ((diff1 (string-append "(| " (make-string 500 #\() "1" (make-string 500 #\)) " |)"))
        (diff2 (string-append "(foo|bar " (make-string 500 #\() "1" (make-string 500 #\)) " bar|baz)")))
    (test-assert "parser-diff: (| 500 parens |) rejected in decode-sexp-body"
                 (err? (decode-sexp-body (string->utf8 diff1))))
    (test-assert "parser-diff: (foo|bar 500 parens bar|baz) rejected in decode-sexp-body"
                 (err? (decode-sexp-body (string->utf8 diff2)))))
  ;; Sibling quoted datums & datum comments do not leak depth
  (let ((sib "('a 'b 'c 'd 'e \"(((\" #\\a #;(1) (2))"))
    (test-assert "sibling quoted datums do not leak depth" (not (sexp-exceeds-depth? sib 4)))
    (test-assert "sibling quoted datums decode ok" (ok? (decode-sexp-body (string->utf8 sib)))))

  ;; Pipelined recovery after parse error
  (let* ((bad-frame (ok-value (encode-frame (string->utf8 "((("))))
         (good-frame (ok-value (encode-rpc-frame (make-rpc-request 7 'rpc/ping '()))))
         (dec (make-frame-decoder)))
    (frame-decoder-feed! dec (bv-concat bad-frame good-frame))
    (let* ((b1 (ok-value (frame-decoder-next! dec)))
           (m1 (decode-rpc-message b1))
           (b2 (ok-value (frame-decoder-next! dec)))
           (m2 (decode-rpc-message b2)))
      (test-assert "frame 1 parse error" (err? m1))
      (test-equal "frame 1 code -32700" RPC_ERR_PARSE (wire-error-code (err-error m1)))
      (test-assert "frame 2 recovers ok" (ok? m2))
      (test-equal "frame 2 tag request" 'request (car (ok-value m2)))
      (test-equal "frame 2 id 7" 7 (assq-ref (cdr (ok-value m2)) 'id))))

  ;; Slash-namespaced method validation & tolerant <wire-unknown>
  (test-assert "slash method valid" (valid-rpc-method? 'eval/region))
  (test-assert "dotted method rejected" (not (valid-rpc-method? 'eval.region)))
  (test-assert "bare symbol method rejected" (not (valid-rpc-method? 'ping)))
  (test-assert "double slash rejected" (not (valid-rpc-method? 'a/b/c)))
  (let* ((unk-body (ok-value (encode-sexp-body '(future-event 1 ((x . 42))))))
         (unk-dec (decode-rpc-message unk-body)))
    (test-assert "unknown envelope tag preserved" (ok? unk-dec))
    (test-assert "unknown tag is <wire-unknown>" (wire-unknown? (ok-value unk-dec)))
    (test-equal "unknown tag name" 'future-event (wire-unknown-tag (ok-value unk-dec))))

  ;; F-09: C-reader amplification & unsafe sharp syntax rejection
  (for-each
   (lambda (entry)
     (let* ((label (car entry))
            (raw (cdr entry))
            (t0 (monotonic-ns))
            (r (decode-sexp-body (string->utf8 raw)))
            (dt-ms (/ (- (monotonic-ns) t0) 1000000.0)))
       (test-assert (string-append "F-09 reject unsafe sharp: " label)
         (and (err? r)
              (= (wire-error-code (err-error r)) RPC_ERR_PARSE)
              (< dt-ms 200.0)))))
   '(("exact-exp-lower"   . "#e1e9999999")
     ("exact-exp-upper"   . "#E1e9999999")
     ("exact-exp-neg"     . "#e1e-9999999")
     ("exact-exp-short"   . "#e1s9999999")
     ("exact-exp-double"  . "#e1d9999999")
     ("radix-exact-exp"   . "#d#e1e9999999")
     ("inexact-exact-exp" . "#i#e1e9999999")
     ("array-1d-huge"     . "#1:999999999()")
     ("array-2d-huge"     . "#2:100000:100000()")
     ("array-lb-huge"     . "#1@0:999999999()")
     ("array-u8-huge"     . "#1u8:999999999()")
     ("array-f64"         . "#f64(1.0 2.0)")
     ("bitvector"         . "#*1010")
     ("datum-label-cycle" . "#0=(a . #0#)")
     ("u8-non-paren"      . "#u8\"abc\"")
     ("read-eval-dot"     . "#.(+ 1 2)")
     ("custom-macro"      . "#?custom")
     ("r7rs-directive"    . "#!r7rs 1")
     ("bare-eof-sharp"    . "#")))

  ;; F-09: Safe sharp forms & sharp-looking string literals still decode identically
  (for-each
   (lambda (entry)
     (let* ((label (car entry))
            (raw (cadr entry))
            (expected (caddr entry))
            (r (decode-sexp-body (string->utf8 raw))))
       (test-assert (string-append "F-09 safe sharp ok: " label) (ok? r))
       (test-equal (string-append "F-09 safe sharp value: " label)
                   expected (ok-value r))))
   `(("#t"         "#t"                  #t)
     ("#f"         "#f"                  #f)
     ("#true"      "#true"               #t)
     ("#false"     "#false"              #f)
     ("#nil"       "#nil"                #nil)
     ("vector"     "#(1 2 3)"            #(1 2 3))
     ("vu8"        "#vu8(1 2 3)"         #vu8(1 2 3))
     ("u8"         "#u8(1 2 3)"          #vu8(1 2 3))
     ("hex"        "#xdeadbeef"          #xdeadbeef)
     ("bin"        "#b1010"              #b1010)
     ("oct"        "#o755"               #o755)
     ("dec"        "#d42"                42)
     ("inexact"    "#i1/2"               0.5)
     ("char"       "#\\newline"          #\newline)
     ("ext-sym"    "#{a b}#"             #{a b}#)
     ("blk-cmt"    "#| comment |# 42"    42)
     ("scsh-cmt"   "#! comment !# 42"    42)
     ("datum-cmt"  "#;1 2"               2)
     ("keyword"    "#:kw"                #:kw)
     ("in-string"  "\"#e1e9999999 #f64(1)\"" "#e1e9999999 #f64(1)")))

  ;; F-09: Direct with-fluid* read-eval? #f isolation
  (let ((side-effect #f))
    (with-fluid* read-eval? #t
      (lambda ()
        (let ((r (decode-sexp-body
                  (string->utf8 "(#.(begin (set! side-effect #t) 1))"))))
          (test-assert "F-09 read-eval? #t still rejects #. payload" (err? r))
          (test-equal "F-09 read-eval? #. code RPC_ERR_PARSE"
                      RPC_ERR_PARSE (wire-error-code (err-error r)))
          (test-equal "F-09 read-eval? #. zero side effects" #f side-effect)
          (test-equal "F-09 caller read-eval? fluid preserved" #t (fluid-ref read-eval?))))))

  ;; F-09: Cycle-, depth-, bignum-, and DAG-safe encode-sexp-body
  (let ((cyc-cdr (list 1 2))
        (cyc-car (list #f))
        (cyc-vec (vector #f)))
    (set-cdr! (cdr cyc-cdr) cyc-cdr)
    (set-car! cyc-car cyc-car)
    (vector-set! cyc-vec 0 cyc-vec)
    (let ((r1 (encode-sexp-body cyc-cdr))
          (r2 (encode-sexp-body cyc-car))
          (r3 (encode-sexp-body cyc-vec)))
      (test-assert "F-09 cyclic cdr list rejected"
        (and (err? r1) (= (wire-error-code (err-error r1)) RPC_ERR_INTERNAL)))
      (test-assert "F-09 cyclic car list rejected"
        (and (err? r2) (= (wire-error-code (err-error r2)) RPC_ERR_INTERNAL)))
      (test-assert "F-09 cyclic vector rejected"
        (and (err? r3) (= (wire-error-code (err-error r3)) RPC_ERR_INTERNAL)))))

  (let* ((dag (let lp ((i 0) (x '(1)))
                (if (= i 40) x (lp (+ i 1) (cons x x)))))
         (r-dag (encode-sexp-body dag #:max-bytes 4096))
         (r-big (encode-sexp-body (expt 10 100000) #:max-bytes 4096))
         (deep (let lp ((i 0) (x 1))
                 (if (= i 129) x (lp (+ i 1) (list x)))))
         (r-deep (encode-sexp-body deep))
         (flat (make-list 1000 7))
         (r-flat (encode-sexp-body flat))
         (shared (let ((s '(1 2))) (list s s)))
         (r-shared (encode-sexp-body shared)))
    (test-assert "F-09 exponential shared DAG rejected with RPC_ERR_FRAME_TOO_LARGE"
      (and (err? r-dag) (= (wire-error-code (err-error r-dag)) RPC_ERR_FRAME_TOO_LARGE)))
    (test-assert "F-09 huge exact bignum rejected with RPC_ERR_FRAME_TOO_LARGE"
      (and (err? r-big) (= (wire-error-code (err-error r-big)) RPC_ERR_FRAME_TOO_LARGE)))
    (test-assert "F-09 deeply nested datum (depth 129) rejected with RPC_ERR_INTERNAL"
      (and (err? r-deep) (= (wire-error-code (err-error r-deep)) RPC_ERR_INTERNAL)))
    (test-assert "F-09 flat 1000-element list encodes and round-trips cleanly"
      (and (ok? r-flat)
           (equal? flat (ok-value (decode-sexp-body (ok-value r-flat))))))
    (test-assert "F-09 benign acyclic sharing encodes and round-trips cleanly"
      (and (ok? r-shared)
           (equal? '((1 2) (1 2)) (ok-value (decode-sexp-body (ok-value r-shared))))))))

;;; -------------------------------------------------------------------------
;;; Groups 2-5: Live Fibers Unix-socket Server & Client Tests
;;; -------------------------------------------------------------------------

(define %fibers-tmp-root (make-temp-dir "gm-repl-test"))

(define (run-fibers-test thunk)
  (let ((caught #f))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex) (set! caught ex))
         thunk
         #:unwind? #t))
     #:drain? #f)
    (when caught
      (raise-exception caught))))

;; -----------------------------------------------------------------------
;; Group 2: EBP §5.6 Unix socket security & lifecycle
;; -----------------------------------------------------------------------
(test-group "unix-socket-security-and-lifecycle"
  (run-fibers-test
   (lambda ()
     (let* ((sub-dir (string-append %fibers-tmp-root "/sec-dir"))
            (sock-path (string-append sub-dir "/repl.sock"))
            (srv-res (start-repl-server #:socket-path sock-path)))
       (test-assert "start-repl-server creates dir & binds" (ok? srv-res))
       (let* ((srv (ok-value srv-res))
              (dst (lstat sub-dir))
              (sst (lstat sock-path)))
         (test-equal "parent dir perms 0700" #o700 (logand (stat:perms dst) #o777))
         (test-equal "socket perms 0600" #o600 (logand (stat:perms sst) #o777))
         (test-equal "socket uid is current user" (getuid) (stat:uid sst))
         (test-assert "server reports running?" (repl-server-running? srv))

         ;; Live EADDRINUSE refusal
         (let ((dup (start-repl-server #:socket-path sock-path)))
           (test-assert "live socket refuses second server" (err? dup))
           (test-equal "live socket errno EADDRINUSE" EADDRINUSE
                       (kernel-error-errno (err-error dup))))

         ;; Abrupt client disconnect (no SIGPIPE crash)
         (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0)))
           (connect raw AF_UNIX sock-path)
           (raw-send-all raw (ok-value (encode-rpc-frame (make-rpc-request 1 'rpc/ping '()))))
           ((@ (guile) close-port) raw))
         (perform-operation (sleep-operation 0.02))
         ;; Server must still accept healthy connections
         (let ((cres (call-with-repl-client
                      (lambda (c) (repl-client-ping c #:nonce 42))
                      sock-path)))
           (test-assert "server survives abrupt peer close" (ok? cres))
           (test-equal "ping nonce echoed" 42 (assq-ref (ok-value cres) 'nonce)))

         ;; Clean stop unlinks socket
         (stop-repl-server! srv)
         (perform-operation (repl-server-stopped-operation srv))
         (test-assert "server stopped" (not (repl-server-running? srv)))
         (test-assert "socket unlinked on stop" (not (file-exists? sock-path)))))

     ;; Symlink parent dir refusal
     (let* ((real-d (string-append %fibers-tmp-root "/real-d"))
            (sym-d (string-append %fibers-tmp-root "/sym-d")))
       (mkdir real-d #o700)
       (symlink real-d sym-d)
       (let ((res (start-repl-server #:socket-path (string-append sym-d "/s.sock"))))
         (test-assert "refuses symlink parent dir" (err? res))
         (test-equal "symlink parent errno EACCES" GM_EACCES
                     (kernel-error-errno (err-error res)))))

     ;; Non-socket regular file refusal
     (let ((reg-file (string-append %fibers-tmp-root "/not-a-socket")))
       (write-text-file reg-file "keep me")
       (let ((res (start-repl-server #:socket-path reg-file)))
         (test-assert "refuses overwriting non-socket" (err? res))
         (test-equal "non-socket errno EINVAL" GM_EINVAL
                     (kernel-error-errno (err-error res)))
         (test-assert "regular file untouched" (file-exists? reg-file))))

     ;; Stale ECONNREFUSED socket cleanup
     (let* ((stale-path (string-append %fibers-tmp-root "/stale.sock"))
            (dead (socket PF_UNIX (logior SOCK_STREAM SOCK_CLOEXEC) 0)))
       (bind dead AF_UNIX stale-path)
       (chmod stale-path #o600)
       ((@ (guile) close-port) dead)
       (test-assert "stale socket exists before start" (file-exists? stale-path))
       (let ((res (call-with-repl-server
                   (lambda (srv)
                     (call-with-repl-client
                      (lambda (c) (repl-client-ping c))
                      (repl-server-socket-path srv)))
                   #:socket-path stale-path)))
         (test-assert "stale socket cleaned & server bound" (ok? res))
         (test-equal "ping after stale cleanup" #t (assq-ref (ok-value res) 'pong)))
       (test-assert "stale socket cleaned up after stop" (not (file-exists? stale-path)))))))

;; -----------------------------------------------------------------------
;; Group 3: Concurrent multi-client S-exp RPC & Fibers safety
;; -----------------------------------------------------------------------
(test-group "concurrent-rpc-and-fibers-safety"
  (run-fibers-test
   (lambda ()
     (let* ((sock-path (string-append %fibers-tmp-root "/rpc.sock"))
            (img (make-live-image))
            (file-reg-path (string-append %fibers-tmp-root "/region-test.scm"))
            (mod-dir (string-append %fibers-tmp-root "/reload-mods"))
            (mod-file (string-append mod-dir "/gmtest-hot.scm"))
            (rpc-escape-file (string-append %fibers-tmp-root "/rpc-escape.scm"))
            (rpc-pwned-file (string-append %fibers-tmp-root "/rpc-pwned.flag")))
       (write-text-file file-reg-path
                        (string-append "(define skipped-top 1)\n"
                                       "(define reg-a 19)\n"
                                       "(+ reg-a 23)\n"
                                       "(define skipped-bottom 99)\n"))
       (mkdir mod-dir #o700)
       (write-text-file mod-file
                        "(define-module (gmtest-hot) #:export (hot-fn))\n(define (hot-fn) 'v1)\n")
       (write-text-file rpc-escape-file
                        (format #f "(define-module (.. rpc-escape))\n(call-with-output-file ~s (lambda (p) (display \"pwned\" p)))\n"
                                rpc-pwned-file))
       (set! %load-path (cons mod-dir %load-path))

       (call-with-repl-server
        (lambda (_srv)
          (let* ((ca (ok-value (repl-connect sock-path #:client-name "client-a")))
                 (cb (ok-value (repl-connect sock-path #:client-name "client-b"))))
            ;; Session hello info populated
            (test-equal "hello protocol v1" 1
                        (assq-ref (repl-client-server-info ca) 'protocol-version))

            ;; Module isolation across two clients
            (test-assert "client A set module"
                         (ok? (repl-client-set-module! ca '(gm-iso-a))))
            (test-assert "client B set module"
                         (ok? (repl-client-set-module! cb '(gm-iso-b))))
            (test-assert "client A defines iso-val"
                         (ok? (repl-client-eval-region ca "(define iso-val 111)")))
            (test-assert "client B defines iso-val"
                         (ok? (repl-client-eval-region cb "(define iso-val 222)")))
            (let ((ra (ok-value (repl-client-eval-region ca "iso-val")))
                  (rb (ok-value (repl-client-eval-region cb "iso-val"))))
              (test-equal "client A sees 111" "111"
                          (assq-ref (car (assq-ref ra 'values)) 'repr))
              (test-equal "client B sees 222" "222"
                          (assq-ref (car (assq-ref rb 'values)) 'repr)))

            ;; Shared $id round-trip across clients
            (let* ((ev (ok-value (repl-client-eval-region ca "(list 10 20 30)")))
                   (oid (assq-ref (car (assq-ref ev 'values)) 'id))
                   (desc-res (repl-client-describe cb #:object-id oid)))
              (test-assert "eval returns object id" (and (integer? oid) (> oid 0)))
              (test-assert "client B describes client A object" (ok? desc-res))
              (test-equal "described kind is pair" 'pair
                          (assq-ref (assq-ref (ok-value desc-res) 'description) 'kind)))

            ;; Fibers concurrency + io-pool + pty inside eval/region
            (let ((fib-res
                   (repl-client-eval-region
                    ca
                    (string-append
                     "(use-modules (fibers) (fibers channels) (guixmacs result) "
                     "             (guixmacs kernel pool) (guixmacs kernel pty) (guixmacs utf8))\n"
                     "(let ((ch (make-channel)))\n"
                     "  (spawn-fiber (lambda () (sleep 0.01) (put-message ch 'fib-ok)))\n"
                     "  (let* ((f (get-message ch))\n"
                     "         (pool-ok (ok-value (with-io-pool\n"
                     "                             (lambda (p)\n"
                     "                               (ok (ok? (io-read-file p \"" file-reg-path "\")))))))\n"
                     "         (pty-out (utf8->string-lossy\n"
                     "                   (ok-value (call-with-pty\n"
                     "                              '(\"/bin/sh\" \"-c\" \"echo pty-rpc-ok\")\n"
                     "                              (lambda (pt) (pty-read-all pt))))))\n"
                     "         (pty-ok (and (string-contains pty-out \"pty-rpc-ok\") #t)))\n"
                     "    (list f pool-ok pty-ok)))"))))
              (test-assert "Fibers + io-pool + pty inside eval/region ok" (ok? fib-res))
              (test-equal "Fibers + io-pool + pty result"
                          "(fib-ok #t #t)"
                          (assq-ref (car (assq-ref (ok-value fib-res) 'values)) 'repr)))

            ;; Error object registration + inspect/slot drill-down into captured frame local
            (let ((err-res
                   (repl-client-eval-region
                    ca
                    "(define (gm-inner x) (+ x \"bad\"))\n(define (gm-outer y) (let ((secret (+ y 54314))) (+ secret (gm-inner y))))\n(gm-outer 10)")))
              (test-assert "runtime error returns err" (err? err-res))
              (let* ((re (err-error err-res))
                     (eid (assq-ref (rpc-error-data re) 'error-object-id)))
                (test-equal "runtime error code 2003" RPC_ERR_EVAL_RUNTIME (rpc-error-code re))
                (test-assert "error-object-id present" (and (integer? eid) (> eid 0)))
                ;; Find frame & local slot holding 54324, then drill with inspect/slot path
                (let* ((frames-desc (ok-value (repl-client-inspect-slot ca eid #:key 'frames)))
                       (fslots (assq-ref (assq-ref frames-desc 'description) 'slots))
                       (found-secret
                        (let lp ((idx 0))
                          (if (>= idx (length fslots))
                              #f
                              (let ((fres (repl-client-inspect-slot ca eid #:path (list 'frames idx))))
                                (if (err? fres)
                                    (lp (+ idx 1))
                                    (let* ((bslots (assq-ref (assq-ref (ok-value fres) 'description) 'slots))
                                           (hit (find (lambda (s)
                                                        (equal? (assq-ref (cdr s) 'repr) "54324"))
                                                      bslots)))
                                      (if hit
                                          (let ((vres (repl-client-inspect-slot
                                                       ca eid #:path (list 'frames idx (car hit)))))
                                            (and (ok? vres)
                                                 (assq-ref (assq-ref (ok-value vres) 'description) 'summary)))
                                          (lp (+ idx 1))))))))))
                  (test-assert "drilled into captured frame local secret=54324"
                               (and (string? found-secret)
                                    (string-contains-sub? found-secret "54324"))))))

            ;; inspect/apropos & inspect/source with excerpt
            (let ((ap (repl-client-apropos ca "os-path->string" #:limit 10)))
              (test-assert "apropos ok" (ok? ap))
              (test-assert "apropos finds os-path->string"
                           (> (assq-ref (ok-value ap) 'count) 0)))
            (let ((src (repl-client-find-source ca #:symbol 'close-fd!
                                                #:context-module '(guixmacs kernel reactor)
                                                #:excerpt? #t)))
              (test-assert "find-source ok" (ok? src))
              (test-assert "find-source has text"
                           (string-contains-sub? (assq-ref (ok-value src) 'text) "reactor.scm")))

            ;; eval/file-region
            (let ((fr (repl-client-eval-file-region ca file-reg-path 2 3)))
              (test-assert "eval/file-region ok" (ok? fr))
              (test-equal "eval/file-region value 42" "42"
                          (assq-ref (car (assq-ref (ok-value fr) 'values)) 'repr)))

            ;; module/reload
            (test-assert "initial module load" (ok? (repl-client-eval-region ca "(use-modules (gmtest-hot)) (hot-fn)")))
            (write-text-file mod-file
                             "(define-module (gmtest-hot) #:export (hot-fn hot-v2))\n(define (hot-fn) 'v2)\n(define (hot-v2) 99)\n")
            (let ((rel (repl-client-reload-module! ca '(gmtest-hot))))
              (test-assert "module/reload ok" (ok? rel))
              (test-equal "reload reports added export hot-v2" '(hot-v2)
                          (assq-ref (ok-value rel) 'added-exports))
              (let ((v2 (ok-value (repl-client-eval-region ca "(hot-fn)"))))
                (test-equal "hot-fn updated to v2" "v2"
                            (assq-ref (car (assq-ref v2 'values)) 'repr)))
              (let ((hsrc (repl-client-find-source ca #:symbol 'hot-fn
                                                   #:context-module '(gmtest-hot)
                                                   #:excerpt? #t)))
                (test-assert "find-source hot-fn ok" (ok? hsrc))
                (test-assert "find-source hot-fn excerpt non-empty"
                             (let ((ex (assq-ref (ok-value hsrc) 'excerpt)))
                               (and (pair? ex) (integer? (caar ex)) (string? (cdar ex)))))))

            ;; RPC module/reload & module/set path traversal and NUL refusal
            (for-each
             (lambda (pair)
               (let* ((label (car pair))
                      (bad-mod (cdr pair))
                      (res (repl-client-reload-module! ca bad-mod)))
                 (test-assert (string-append "RPC module/reload refused: " label) (err? res))
                 (test-equal (string-append "RPC module/reload INVALID_PARAMS: " label)
                             RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error res)))))
             (list (cons ".." (list (string->symbol "..") 'rpc-escape))
                   (cons "." (list (string->symbol ".") 'gmtest-hot))
                   (cons "empty" (list (string->symbol "")))
                   (cons "slash" (list (string->symbol "../rpc-escape")))
                   (cons "nul" (list (string->symbol "foo\x00bar")))))
            (for-each
             (lambda (pair)
               (let* ((label (car pair))
                      (bad-mod (cdr pair))
                      (res (repl-client-set-module! ca bad-mod)))
                 (test-assert (string-append "RPC module/set refused: " label) (err? res))
                 (test-equal (string-append "RPC module/set INVALID_PARAMS: " label)
                             RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error res)))))
             (list (cons ".." (list (string->symbol "..") 'rpc-escape))
                   (cons "slash" (list (string->symbol "../rpc-escape")))))
            (test-assert "RPC out-of-load-path rpc-escape.scm never executed"
                         (not (file-exists? rpc-pwned-file)))

            ;; RPC huge irritant error (PROBE-A2) stays structured RPC_ERR_EVAL_RUNTIME (not -32603)
            (let ((r-big-err (repl-client-eval-region ca "(+ (make-string 1000000 #\\Z) 1)")))
              (test-assert "RPC huge irritant returns err" (err? r-big-err))
              (test-equal "RPC huge irritant code is EVAL_RUNTIME (not INTERNAL)"
                          RPC_ERR_EVAL_RUNTIME (rpc-error-code (err-error r-big-err)))
              (test-assert "RPC huge irritant message bounded <= 4200"
                           (<= (string-length (rpc-error-message (err-error r-big-err))) 4200)))

            ;; RPC multi-stream escaped quotes + 4-byte UTF-8 emojis stays under 4 MiB wire cap
            (let ((r-flood (repl-client-eval-region
                            ca
                            "(display (make-string 1100000 #\\\")) (display (make-string 1100000 #\\x1F600) (current-error-port)) 'wire-ok")))
              (test-assert "RPC multi-stream flood succeeds within 4 MiB wire cap" (ok? r-flood))
              (let ((v (ok-value r-flood)))
                (test-equal "RPC flood return value intact" "wire-ok"
                            (assq-ref (car (assq-ref v 'values)) 'repr))
                (test-assert "RPC flood stdout truncated"
                             (string-contains-sub? (assq-ref v 'stdout) "[output truncated]"))
                (test-assert "RPC flood stderr truncated"
                             (string-contains-sub? (assq-ref v 'stderr) "[output truncated]"))))

            ;; RPC bignum line/col & out-of-range end-line return INVALID_PARAMS without crashing session (Finding #11)
            (let ((r-bl (repl-client-eval-region ca "1" #:line (expt 10 20)))
                  (r-bc (repl-client-eval-region ca "1" #:col (expt 10 20)))
                  (r-alive (repl-client-eval-region ca "(+ 2 3)"))
                  (r-fbig (repl-client-eval-file-region ca file-reg-path 1 (expt 10 20)))
                  (r-feod (repl-client-eval-file-region ca file-reg-path 1 999)))
              (test-assert "RPC bignum line returns err" (err? r-bl))
              (test-equal "RPC bignum line code INVALID_PARAMS"
                          RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error r-bl)))
              (test-assert "RPC bignum col returns err" (err? r-bc))
              (test-equal "RPC bignum col code INVALID_PARAMS"
                          RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error r-bc)))
              (test-assert "RPC session stays alive after bignum line/col" (ok? r-alive))
              (test-equal "RPC post-bignum eval value 5" "5"
                          (assq-ref (car (assq-ref (ok-value r-alive) 'values)) 'repr))
              (test-assert "RPC file-region bignum end-line returns err" (err? r-fbig))
              (test-equal "RPC file-region bignum end-line INVALID_PARAMS"
                          RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error r-fbig)))
              (test-assert "RPC file-region end-line past EOF returns err" (err? r-feod))
              (test-equal "RPC file-region end-line past EOF INVALID_PARAMS"
                          RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error r-feod))))

            ;; RPC module/set fresh module supports define-public & does not mutate #:pure modules (Finding #9)
            (test-assert "RPC module/set fresh module ok"
                         (ok? (repl-client-set-module! ca '(gmtest-rpc-fresh-pub))))
            (let ((rpub (repl-client-eval-region ca "(define-public rpc-pub-v 9) rpc-pub-v")))
              (test-assert "RPC fresh module define-public ok" (ok? rpub))
              (test-equal "RPC fresh module define-public value 9" "9"
                          (assq-ref (car (assq-ref (ok-value rpub) 'values)) 'repr)))
            (save-module-excursion
             (lambda ()
               (eval '(define-module (gmtest-rpc-pure) #:pure) (interaction-environment))))
            (test-assert "RPC module/set pure module ok"
                         (ok? (repl-client-set-module! ca '(gmtest-rpc-pure))))
            (test-equal "RPC module/set does not pollute #:pure module-uses"
                        '()
                        (module-uses (resolve-module '(gmtest-rpc-pure) #f #:ensure #f)))

            ;; RPC inspect/source traversal refusal, relative .. filename block & huge excerpt cap (Inspection #1)
            (test-assert "RPC restore session module to (guile-user)"
                         (ok? (repl-client-set-module! ca '(guile-user))))
            (let ((r-src-trav (repl-client-find-source ca
                                                       #:module (list (string->symbol "..") 'rpc-escape)
                                                       #:excerpt? #t)))
              (test-assert "RPC inspect/source traversal module refused" (err? r-src-trav))
              (test-equal "RPC inspect/source traversal INVALID_PARAMS"
                          RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error r-src-trav))))
            (test-assert "RPC eval proc with ../rpc-escape.scm filename ok"
                         (ok? (repl-client-eval-region ca "(define (rpc-dotdot-fn) 1)"
                                                       #:filename "../rpc-escape.scm")))
            (let ((r-dd (repl-client-find-source ca #:symbol 'rpc-dotdot-fn #:excerpt? #t)))
              (test-assert "RPC inspect/source dotdot proc ok" (ok? r-dd))
              (test-equal "RPC inspect/source dotdot proc resolved-path is #f"
                          #f (assq-ref (assq-ref (ok-value r-dd) 'source) 'resolved-path))
              (test-equal "RPC inspect/source dotdot proc excerpt is #f"
                          #f (assq-ref (ok-value r-dd) 'excerpt)))
            (let ((r-span (repl-client-find-source ca
                                                   #:symbol 'hot-fn
                                                   #:context-module '(gmtest-hot)
                                                   #:excerpt? #t
                                                   #:before (expt 10 20)
                                                   #:after (expt 10 20))))
              (test-assert "RPC inspect/source bignum before/after ok" (ok? r-span))
              (let ((ex (assq-ref (ok-value r-span) 'excerpt)))
                (test-assert "RPC inspect/source bignum excerpt non-empty & bounded <= 401 lines"
                             (and (pair? ex) (<= (length ex) 401)))))

            ;; RPC inspect/describe read-only module check (Inspection #3)
            (let ((rd-sym (repl-client-describe ca #:symbol 'foo #:module '(gmtest-rpc-never-loaded)))
                  (rd-mod (repl-client-describe ca #:module '(gmtest-rpc-never-loaded))))
              (test-assert "RPC describe-symbol unloaded mod err" (err? rd-sym))
              (test-equal "RPC describe-symbol unloaded NOT_FOUND"
                          RPC_ERR_NOT_FOUND (rpc-error-code (err-error rd-sym)))
              (test-assert "RPC describe-module unloaded mod err" (err? rd-mod))
              (test-equal "RPC describe-module unloaded NOT_FOUND"
                          RPC_ERR_NOT_FOUND (rpc-error-code (err-error rd-mod)))
              (test-equal "RPC inspect/describe did NOT create unloaded module"
                          #f (resolve-module '(gmtest-rpc-never-loaded) #f #:ensure #f)))

            ;; RPC inspect/describe on hostile hash table & 200 KB docstring stays under 4 MiB wire cap (Inspection #4)
            (let ((r-ht (repl-client-eval-region
                         ca
                         "(let ((ht (make-hash-table 8)) (c (list 'x)) (b 10))\n  (set-cdr! c c)\n  (hash-set! ht (make-string 200000 #\\k) 1)\n  (hash-set! ht (expt b 50000) 2)\n  (hashq-set! ht c 3)\n  ht)")))
              (test-assert "RPC hostile ht eval ok" (ok? r-ht))
              (let* ((ht-id (assq-ref (car (assq-ref (ok-value r-ht) 'values)) 'id))
                     (rd-ht (repl-client-describe ca #:object-id ht-id)))
                (test-assert "RPC describe hostile ht ok (not -32603)" (ok? rd-ht))
                (test-assert "RPC describe hostile ht text bounded"
                             (< (string-length (assq-ref (ok-value rd-ht) 'text)) 65536))))
            (test-assert "RPC define proc with 200 KB doc ok"
                         (ok? (repl-client-eval-region
                               ca
                               "(define (rpc-huge-doc-fn) 1)\n(set-procedure-property! rpc-huge-doc-fn 'documentation (make-string 200000 #\\d))\n")))
            (let ((rd-doc (repl-client-describe ca #:symbol 'rpc-huge-doc-fn)))
              (test-assert "RPC describe 200 KB doc proc ok (not -32603)" (ok? rd-doc))
              (test-assert "RPC describe 200 KB doc text bounded < 64 KiB"
                           (< (string-length (assq-ref (ok-value rd-doc) 'text)) 65536)))

            ;; RPC inspect/describe by object-id reuses the exact same ID (Inspection #6)
            (let ((r-sym (repl-client-eval-region ca "'rpc-reuse-id-test")))
              (test-assert "RPC reuse-id eval ok" (ok? r-sym))
              (let* ((oid (assq-ref (car (assq-ref (ok-value r-sym) 'values)) 'id))
                     (d1 (repl-client-describe ca #:object-id oid))
                     (d2 (repl-client-describe ca #:object-id oid)))
                (test-assert "RPC describe by id ok (both calls)" (and (ok? d1) (ok? d2)))
                (test-equal "RPC describe preserves exact id (call 1)"
                            oid (assq-ref (assq-ref (assq-ref (ok-value d1) 'description) 'object-ref) 'id))
                (test-equal "RPC describe preserves exact id (call 2)"
                            oid (assq-ref (assq-ref (assq-ref (ok-value d2) 'description) 'object-ref) 'id))))

            (repl-client-close! ca)
            (repl-client-close! cb)))
        #:image img
        #:socket-path sock-path)))))

;; -----------------------------------------------------------------------
;; Group 4: Same-connection rpc/cancel
;; -----------------------------------------------------------------------
(test-group "same-connection-rpc-cancel"
  (run-fibers-test
   (lambda ()
     (let ((sock-path (string-append %fibers-tmp-root "/cancel.sock")))
       (call-with-repl-server
        (lambda (_srv)
          (call-with-repl-client
           (lambda (c)
             ;; Cancel tight CPU loop on same connection
             (let* ((t0 (gm-monotonic-ns))
                    (r1 (repl-client-eval-region
                         c "(let loop () (loop))"
                         #:cancel-operation (sleep-operation 0.02)))
                    (ms1 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
               (test-assert "CPU loop cancelled" (err? r1))
               (test-equal "CPU loop error code 1301" RPC_ERR_CANCELLED
                           (rpc-error-code (err-error r1)))
               (test-equal "CPU loop error msg" "request-cancelled"
                           (rpc-error-message (err-error r1)))
               (test-assert "CPU loop cancelled < 500 ms" (< ms1 500.0)))

             ;; Cancel blocking (sleep 60) on same connection
             (let* ((t0 (gm-monotonic-ns))
                    (r2 (repl-client-eval-region
                         c "(use-modules (fibers)) (sleep 60)"
                         #:cancel-operation (sleep-operation 0.02)))
                    (ms2 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
               (test-assert "sleep 60 cancelled" (err? r2))
               (test-equal "sleep 60 error code 1301" RPC_ERR_CANCELLED
                           (rpc-error-code (err-error r2)))
               (test-assert "sleep 60 cancelled < 250 ms" (< ms2 250.0)))

             ;; Cancel permanently-blocked (get-message (make-channel)) & verify eval/list is empty
             (let ((r3 (repl-client-eval-region
                        c "(use-modules (fibers channels)) (get-message (make-channel))"
                        #:cancel-operation (sleep-operation 0.02))))
               (test-assert "abandoned get-message cancelled" (err? r3))
               (test-equal "abandoned get-message error code 1301" RPC_ERR_CANCELLED
                           (rpc-error-code (err-error r3))))
             (sleep 0.05)
             (let ((list-res (repl-client-eval-list c)))
               (test-assert "eval/list ok after cancelling blocked evals" (ok? list-res))
               (test-equal "eval/list empty after cancelling blocked evals"
                           '() (assq-ref (ok-value list-res) 'evals)))

             ;; Unknown cancel ignored, connection stays healthy
             (test-assert "unknown cancel notify ok" (ok? (repl-client-cancel! c 999999)))
             (let ((p (repl-client-ping c #:nonce 123)))
               (test-assert "connection healthy after cancels" (ok? p))
               (test-equal "ping nonce 123" 123 (assq-ref (ok-value p) 'nonce))))
           sock-path))
        #:socket-path sock-path)))))

;; -----------------------------------------------------------------------
;; Group 5: Live wire fault handling over raw Unix socket
;; -----------------------------------------------------------------------
(test-group "live-wire-fault-handling"
  (run-fibers-test
   (lambda ()
     (let ((sock-path (string-append %fibers-tmp-root "/fault.sock")))
       (call-with-repl-server
        (lambda (_srv)
          ;; 5a. Malformed body + pipelined rpc/ping in one write -> -32700 then pong
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (connect raw AF_UNIX sock-path)
            (let ((f-bad (ok-value (encode-frame (string->utf8 "((("))))
                  (f-ping (ok-value (encode-rpc-frame (make-rpc-request 99 'rpc/ping '())))))
              (raw-send-all raw (bv-concat f-bad f-ping)))
            (let* ((b1 (ok-value (raw-read-one-frame raw dec)))
                   (m1 (ok-value (decode-rpc-message b1)))
                   (b2 (ok-value (raw-read-one-frame raw dec)))
                   (m2 (ok-value (decode-rpc-message b2))))
              (test-equal "first reply is response-err" 'response-err (car m1))
              (test-equal "first reply code -32700" RPC_ERR_PARSE (assq-ref (cdr m1) 'code))
              (test-equal "second reply is response-ok" 'response-ok (car m2))
              (test-equal "second reply id 99" 99 (assq-ref (cdr m2) 'id))
              (test-equal "second reply pong #t" #t
                          (assq-ref (assq-ref (cdr m2) 'result) 'pong)))
            ((@ (guile) close-port) raw))

          ;; 5b. Oversized Content-Length -> 1400 log/error notification then close
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (connect raw AF_UNIX sock-path)
            (raw-send-all raw (string->utf8 "Content-Length: 99999999\r\n\r\n"))
            (let* ((b1 (ok-value (raw-read-one-frame raw dec)))
                   (m1 (ok-value (decode-rpc-message b1)))
                   (after (ok-value (raw-read-one-frame raw dec))))
              (test-equal "oversized reply is notification" 'notification (car m1))
              (test-equal "oversized method is log/error" 'log/error (assq-ref (cdr m1) 'method))
              (test-equal "oversized code 1400" RPC_ERR_FRAME_TOO_LARGE
                          (assq-ref (assq-ref (cdr m1) 'params) 'code))
              (test-equal "server closes socket after 1400" 'eof after))
            ((@ (guile) close-port) raw)))
        #:socket-path sock-path)))))

;; -----------------------------------------------------------------------
;; Group 5b: Slow/non-reading client backpressure, cancel, EOF & eviction
;; -----------------------------------------------------------------------
(test-group "slow-client-backpressure-and-eviction"
  (run-fibers-test
   (lambda ()
     (define (wait-until pred max-ms)
       (let ((deadline (+ (gm-monotonic-ns) (* max-ms 1000000))))
         (let loop ()
           (if (pred)
               #t
               (if (>= (gm-monotonic-ns) deadline)
                   #f
                   (begin
                     (perform-operation (sleep-operation 0.01))
                     (loop)))))))

     (define (wait-until-eval-count img target max-ms)
       (wait-until (lambda () (= (length (image-active-evals img)) target))
                   max-ms))

     (define (wait-until-recent-objects img min-count max-ms)
       (wait-until (lambda () (>= (length (image-recent-objects img 64)) min-count))
                   max-ms))

     (define (drain-raw-until-close raw dec max-frames)
       (let loop ((n 0))
         (if (>= n max-frames)
             #f
             (let ((r (catch 'system-error
                        (lambda () (raw-read-one-frame raw dec))
                        (lambda _args (ok 'eof)))))
               (cond
                ((err? r) #t)
                ((eq? (ok-value r) 'eof) #t)
                (else (loop (+ n 1))))))))

     (define* (send-eval-req raw id code #:key (concurrent? #f))
       (raw-send-all
        raw
        (ok-value (encode-rpc-frame
                   (make-rpc-request id 'eval/region
                                     (append `((code . ,code)
                                               (filename . "repl")
                                               (line . 0)
                                               (col . 0)
                                               (capture-output? . #t))
                                             (if concurrent? '((concurrent? . #t)) '())))))))

     ;; 5c-1. PROBE-R1b exact repro + recovery drain (default queue limits)
     (let ((sock-path (string-append %fibers-tmp-root "/r1b-cancel.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                ;; Start an infinite CPU loop eval (id=1)
                (send-eval-req raw 1 "(let loop () (loop))")
                (test-assert "PROBE-R1b: loop eval active"
                             (wait-until-eval-count img 1 2000))
                ;; Saturate server->client AF_UNIX buffer (~1.5 MiB stdout from tiny requests)
                ;; without reading a single byte from `raw'.
                (let lp ((id 10))
                  (when (< id 22)
                    (send-eval-req raw id "(begin (display (make-string 131072 #\\A)) 'fill)"
                                   #:concurrent? #t)
                    (lp (+ id 1))))
                (test-assert "PROBE-R1b: 12 filler evals finished"
                             (wait-until-recent-objects img 12 5000))
                (test-assert "PROBE-R1b: only loop eval remains active"
                             (wait-until-eval-count img 1 2000))
                ;; Allow writer fiber to fill kernel buffer and park on EAGAIN.
                (perform-operation (sleep-operation 0.02))
                ;; Send inline rpc/ping requests (previously deadlocked reader on write-chan)
                ;; followed by rpc/cancel for id=1 — still without reading.
                (raw-send-all
                 raw
                 (bv-concat
                  (ok-value (encode-rpc-frame (make-rpc-request 100 'rpc/ping '((nonce . 100)))))
                  (ok-value (encode-rpc-frame (make-rpc-request 101 'rpc/ping '((nonce . 101)))))
                  (ok-value (encode-rpc-frame (make-rpc-request 102 'rpc/ping '((nonce . 102)))))
                  (ok-value (encode-rpc-frame (make-rpc-notification 'rpc/cancel '((id . 1)))))))
                (test-assert "PROBE-R1b: rpc/cancel interrupts eval while client is not reading"
                             (wait-until-eval-count img 0 500))
                ;; Resume reading: all 16 queued replies must arrive intact.
                (let ((got-fillers 0)
                      (got-pings '())
                      (cancel-code #f))
                  (let lp ((k 0))
                    (when (< k 16)
                      (let* ((f (raw-read-one-frame raw dec))
                             (m (and (ok? f) (bytevector? (ok-value f))
                                     (ok-value (decode-rpc-message (ok-value f))))))
                        (when m
                          (let ((tag (car m))
                                (fields (cdr m)))
                            (cond
                             ((and (eq? tag 'response-ok)
                                   (let ((rid (assq-ref fields 'id)))
                                     (and (integer? rid) (>= rid 10) (< rid 22))))
                              (set! got-fillers (+ got-fillers 1)))
                             ((and (eq? tag 'response-ok)
                                   (memv (assq-ref fields 'id) '(100 101 102))
                                   (eq? (assq-ref (assq-ref fields 'result) 'pong) #t))
                              (set! got-pings (cons (assq-ref fields 'id) got-pings)))
                             ((and (eq? tag 'response-err)
                                   (equal? (assq-ref fields 'id) 1))
                              (set! cancel-code (assq-ref fields 'code))))))
                        (lp (+ k 1)))))
                  (test-equal "PROBE-R1b: all 12 filler replies drained" 12 got-fillers)
                  (test-equal "PROBE-R1b: all 3 inline pings drained" '(100 101 102) (reverse got-pings))
                  (test-equal "PROBE-R1b: cancel reply code 1301" RPC_ERR_CANCELLED cancel-code))
                ;; Session remains healthy after draining.
                (raw-send-all
                 raw
                 (ok-value (encode-rpc-frame (make-rpc-request 200 'rpc/ping '((nonce . 200))))))
                (let* ((f (raw-read-one-frame raw dec))
                       (m (ok-value (decode-rpc-message (ok-value f)))))
                  (test-equal "PROBE-R1b: follow-up ping id 200" 200 (assq-ref (cdr m) 'id))
                  (test-equal "PROBE-R1b: follow-up ping pong #t" #t
                              (assq-ref (assq-ref (cdr m) 'result) 'pong)))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path))

     ;; 5c-2. Half-close (SHUT_WR) EOF teardown while writer is blocked on full socket
     (let ((sock-path (string-append %fibers-tmp-root "/r1b-eof.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                (send-eval-req raw 1 "(let loop () (loop))")
                (test-assert "SHUT_WR: loop eval active" (wait-until-eval-count img 1 2000))
                (let lp ((id 10))
                  (when (< id 22)
                    (send-eval-req raw id "(begin (display (make-string 131072 #\\B)) 'fill)"
                                   #:concurrent? #t)
                    (lp (+ id 1))))
                (test-assert "SHUT_WR: 12 filler evals finished"
                             (wait-until-recent-objects img 12 5000))
                (perform-operation (sleep-operation 0.02))
                (raw-send-all raw (ok-value (encode-rpc-frame (make-rpc-request 2 'rpc/ping '()))))
                ;; Half-close write end only: read end stays open so writer gets no EPIPE.
                (shutdown raw 1)
                (test-assert "SHUT_WR: reader sees EOF and cancels active eval"
                             (wait-until-eval-count img 0 500))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path))

     ;; 5c-3a. Slow-consumer overflow eviction (byte cap) + healthy peer isolation
     (let ((sock-path (string-append %fibers-tmp-root "/r1b-evict-bytes.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let* ((hc (ok-value (repl-connect sock-path #:client-name "healthy")))
                 (raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                 (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (false-if-exception (repl-client-close! hc))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                (send-eval-req raw 1 "(let loop () (loop))")
                (test-assert "evict-bytes: loop eval active" (wait-until-eval-count img 1 2000))
                (let lp ((id 10))
                  (when (< id 22)
                    (false-if-exception
                     (send-eval-req raw id "(begin (display (make-string 131072 #\\C)) 'fill)"
                                    #:concurrent? #t))
                    (lp (+ id 1))))
                (test-assert "evict-bytes: stalled client evicted & eval interrupted"
                             (wait-until-eval-count img 0 2000))
                (test-assert "evict-bytes: stalled socket closed by server"
                             (drain-raw-until-close raw dec 64))
                (let ((p (repl-client-ping hc #:nonce 77)))
                  (test-assert "evict-bytes: healthy peer unaffected" (ok? p))
                  (test-equal "evict-bytes: healthy peer nonce 77" 77
                              (assq-ref (ok-value p) 'nonce)))
                ((@ (guile) close-port) raw)
                (repl-client-close! hc))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path
        #:max-write-queue-bytes 65536))

     ;; 5c-3b. Slow-consumer overflow eviction (frame cap)
     (let ((sock-path (string-append %fibers-tmp-root "/r1b-evict-frames.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                (send-eval-req raw 1 "(let loop () (loop))")
                (test-assert "evict-frames: loop eval active" (wait-until-eval-count img 1 2000))
                ;; First saturate kernel socket buffer, then flood >8 inline pings.
                (let lp ((id 10))
                  (when (< id 22)
                    (false-if-exception
                     (send-eval-req raw id "(begin (display (make-string 65536 #\\D)) 'fill)"
                                    #:concurrent? #t))
                    (lp (+ id 1))))
                (perform-operation (sleep-operation 0.05))
                (let lp ((id 100))
                  (when (< id 132)
                    (false-if-exception
                     (raw-send-all raw (ok-value (encode-rpc-frame (make-rpc-request id 'rpc/ping '())))))
                    (lp (+ id 1))))
                (test-assert "evict-frames: stalled client evicted & eval interrupted"
                             (wait-until-eval-count img 0 2000))
                (test-assert "evict-frames: stalled socket closed by server"
                             (drain-raw-until-close raw dec 128))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path
        #:max-write-queue-frames 8))

     ;; 5c-4. frame-too-large teardown on non-reading client (bounded flush-close watchdog)
     (let ((sock-path (string-append %fibers-tmp-root "/r1b-oversized.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                (send-eval-req raw 1 "(let loop () (loop))")
                (test-assert "oversized-stalled: loop eval active" (wait-until-eval-count img 1 2000))
                (let lp ((id 10))
                  (when (< id 22)
                    (send-eval-req raw id "(begin (display (make-string 131072 #\\E)) 'fill)"
                                   #:concurrent? #t)
                    (lp (+ id 1))))
                (test-assert "oversized-stalled: 12 filler evals finished"
                             (wait-until-recent-objects img 12 5000))
                (perform-operation (sleep-operation 0.02))
                (raw-send-all raw (string->utf8 "Content-Length: 99999999\r\n\r\n"))
                (test-assert "oversized-stalled: flush-close watchdog interrupts eval & closes"
                             (wait-until-eval-count img 0 2500))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path))

     ;; 5c-5. Contract assertions (INV-E2) on queue limit kwargs
     (for-each
      (lambda (bad-val)
        (test-assert (format #f "rejects invalid max-write-queue-frames ~s" bad-val)
                     (with-exception-handler
                       (lambda (ex) (assertion-failure? ex))
                       (lambda ()
                         (start-repl-server
                          #:socket-path (string-append %fibers-tmp-root "/bad-cfg.sock")
                          #:max-write-queue-frames bad-val)
                         #f)
                       #:unwind? #t))
        (test-assert (format #f "rejects invalid max-write-queue-bytes ~s" bad-val)
                     (with-exception-handler
                       (lambda (ex) (assertion-failure? ex))
                       (lambda ()
                         (start-repl-server
                          #:socket-path (string-append %fibers-tmp-root "/bad-cfg.sock")
                          #:max-write-queue-bytes bad-val)
                         #f)
                       #:unwind? #t)))
      (list 0 -1 "bad" 'bad)))))

;; -----------------------------------------------------------------------
;; Group 5c: Transient accept error resilience & overload caps (1401)
;; -----------------------------------------------------------------------
(test-group "accept-resilience-and-overload-caps"
  ;; 5d-1. Pure accept-errno classification
  (let ((classify (@@ (guixmacs repl server) repl-classify-accept-errno)))
    (for-each
     (lambda (pair)
       (test-equal (string-append "accept errno retry: " (car pair))
                   'retry (classify (cdr pair))))
     `(("ECONNABORTED" . ,ECONNABORTED)
       ("EPROTO"       . ,EPROTO)
       ("EPERM"        . ,EPERM)))
    (for-each
     (lambda (pair)
       (test-equal (string-append "accept errno backoff: " (car pair))
                   'backoff (classify (cdr pair))))
     `(("EMFILE"  . ,EMFILE)
       ("ENFILE"  . ,ENFILE)
       ("ENOMEM"  . ,ENOMEM)
       ("ENOBUFS" . ,ENOBUFS)))
    (for-each
     (lambda (pair)
       (test-equal (string-append "accept errno fatal: " (car pair))
                   'fatal (classify (cdr pair))))
     `(("EBADF"      . ,EBADF)
       ("EINVAL"     . ,EINVAL)
       ("ENOTSOCK"   . ,ENOTSOCK)
       ("EOPNOTSUPP" . ,EOPNOTSUPP))))

  ;; 5d-2. Live kernel EMFILE survival, automatic recovery & stop-during-backoff
  (let* ((emfile-dir (string-append %fibers-tmp-root "/emfile-dir"))
         (emfile-sock (string-append emfile-dir "/emfile.sock"))
         (script-path (string-append %fibers-tmp-root "/emfile-probe.scm"))
         (script-src
          (string-append
           "(use-modules (guixmacs kernel raw)
                         (guixmacs result)
                         (guixmacs repl)
                         (fibers)
                         (fibers operations)
                         ((fibers timers) #:select (sleep-operation)))
            (define (exhaust-fds!)
              (let ((pipes
                     (let lp ((acc '()))
                       (let ((p (catch 'system-error
                                  (lambda () (pipe))
                                  (lambda _args #f))))
                         (if p (lp (cons p acc)) acc))))
                    (socks
                     (let lp ((acc '()))
                       (let ((s (catch 'system-error
                                  (lambda () (socket PF_UNIX (logior SOCK_STREAM SOCK_CLOEXEC) 0))
                                  (lambda _args #f))))
                         (if s (lp (cons s acc)) acc)))))
                (cons pipes socks)))
            (define (release-fds! fds)
              (for-each (lambda (p)
                          (false-if-exception ((@ (guile) close-port) (car p)))
                          (false-if-exception ((@ (guile) close-port) (cdr p))))
                        (car fds))
              (for-each (lambda (s)
                          (false-if-exception ((@ (guile) close-port) s)))
                        (cdr fds)))
            (define (hit-emfile?)
              (catch 'system-error
                (lambda ()
                  (let ((s (socket PF_UNIX SOCK_STREAM 0)))
                    ((@ (guile) close-port) s)
                    #f))
                (lambda args
                  (= (system-error-errno args) EMFILE))))
            (let ((sock-path " (format #f "~s" emfile-sock) ")
                  (ok-all? #f)
                  (diag #f))
              (run-fibers
               (lambda ()
                 (let* ((srv (ok-value (start-repl-server #:socket-path sock-path)))
                        (probe1 (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                        (probe2 (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                        (fds1 (exhaust-fds!))
                        (em1? (hit-emfile?)))
                   (false-if-exception (connect probe1 AF_UNIX sock-path))
                   (perform-operation (sleep-operation 0.08))
                   (let ((still-up? (repl-server-running? srv)))
                     (release-fds! fds1)
                     (false-if-exception ((@ (guile) close-port) probe1))
                     (let* ((ping-res (call-with-repl-client
                                       (lambda (c) (repl-client-ping c #:nonce 42))
                                       sock-path))
                            (ping-ok? (and (ok? ping-res)
                                           (equal? (assq-ref (ok-value ping-res) 'nonce) 42)))
                            (fds2 (exhaust-fds!))
                            (em2? (hit-emfile?)))
                       (false-if-exception (connect probe2 AF_UNIX sock-path))
                       (perform-operation (sleep-operation 0.03))
                       (let ((t0 (gm-monotonic-ns)))
                         (stop-repl-server! srv)
                         (perform-operation (repl-server-stopped-operation srv))
                         (let ((stop-ms (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                           (release-fds! fds2)
                           (false-if-exception ((@ (guile) close-port) probe2))
                           (set! diag (list 'em1? em1? 'still-up? still-up?
                                            'ping-ok? ping-ok? 'em2? em2?
                                            'stop-ms stop-ms))
                           (set! ok-all? (and em1? still-up? ping-ok? em2? (< stop-ms 500.0)))))))))
               #:parallelism 2
               #:drain? #f)
              (if ok-all?
                  (begin (display \"EMFILE-ALL-OK\\n\") (exit 0))
                  (begin (display \"EMFILE-FAIL: \") (write diag) (newline) (exit 1))))\n")))
    (mkdir emfile-dir #o700)
    (write-text-file script-path script-src)
    (let* ((cmd (string-append "ulimit -n 96 && exec "
                               (shell-quote %guixmacs-bin)
                               " --run-script "
                               (shell-quote script-path)))
           (res (run-shell-capture cmd)))
      (test-equal "live EMFILE subprocess exit 0" 0 (car res))
      (test-assert "live EMFILE survival, recovery & stop-during-backoff ok"
                   (string-contains-sub? (cdr res) "EMFILE-ALL-OK"))))

  ;; 5d-3..5d-5. Overload caps & INV-E2 assertions inside Fibers
  (run-fibers-test
   (lambda ()
     (define (wait-until pred max-ms)
       (let ((deadline (+ (gm-monotonic-ns) (* max-ms 1000000))))
         (let loop ()
           (if (pred)
               #t
               (if (>= (gm-monotonic-ns) deadline)
                   #f
                   (begin
                     (perform-operation (sleep-operation 0.01))
                     (loop)))))))

     ;; 5d-3. #:max-clients cap (1401 log/error + close) & slot recovery
     (let ((sock-path (string-append %fibers-tmp-root "/max-clients.sock")))
       (call-with-repl-server
        (lambda (_srv)
          (let ((c1 #f) (c2 #f) (c3 #f) (raw3 #f))
            (with-exception-handler
              (lambda (ex)
                (when raw3 (false-if-exception ((@ (guile) close-port) raw3)))
                (when c1 (false-if-exception (repl-client-close! c1)))
                (when c2 (false-if-exception (repl-client-close! c2)))
                (when c3 (false-if-exception (repl-client-close! c3)))
                (raise-exception ex))
              (lambda ()
                (let ((r1 (repl-connect sock-path #:client-name "mc-1"))
                      (r2 (repl-connect sock-path #:client-name "mc-2")))
                  (test-assert "max-clients: client 1 connects" (ok? r1))
                  (test-assert "max-clients: client 2 connects" (ok? r2))
                  (set! c1 (ok-value r1))
                  (set! c2 (ok-value r2)))
                (test-assert "max-clients: client 1 ping ok" (ok? (repl-client-ping c1 #:nonce 1)))
                (test-assert "max-clients: client 2 ping ok" (ok? (repl-client-ping c2 #:nonce 2)))

                ;; 3rd raw socket receives log/error 1401 then EOF/close
                (set! raw3 (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (connect raw3 AF_UNIX sock-path)
                (let* ((dec (make-frame-decoder))
                       (b1 (raw-read-one-frame raw3 dec))
                       (m1 (and (ok? b1) (bytevector? (ok-value b1))
                                (ok-value (decode-rpc-message (ok-value b1)))))
                       (after (catch 'system-error
                                (lambda () (raw-read-one-frame raw3 dec))
                                (lambda _args (ok 'eof)))))
                  (test-assert "max-clients: 3rd client receives frame" (pair? m1))
                  (test-equal "max-clients: 3rd frame is notification" 'notification (car m1))
                  (test-equal "max-clients: 3rd method is log/error" 'log/error
                              (assq-ref (cdr m1) 'method))
                  (let ((params (assq-ref (cdr m1) 'params)))
                    (test-equal "max-clients: 3rd code is 1401 OVERLOADED" RPC_ERR_OVERLOADED
                                (assq-ref params 'code))
                    (test-equal "max-clients: 3rd data reason is max-clients" 'max-clients
                                (assq-ref (assq-ref params 'data) 'reason))
                    (test-equal "max-clients: 3rd data max-clients is 2" 2
                                (assq-ref (assq-ref params 'data) 'max-clients)))
                  (test-assert "max-clients: server closes 3rd socket"
                               (or (err? after) (eq? (ok-value after) 'eof))))
                ((@ (guile) close-port) raw3)
                (set! raw3 #f)

                ;; 4th repl-connect fails promptly without hanging
                (let ((r4 (repl-connect sock-path #:client-name "mc-4")))
                  (test-assert "max-clients: 4th repl-connect rejected" (err? r4)))

                ;; Existing clients remain healthy
                (test-assert "max-clients: client 1 still healthy"
                             (ok? (repl-client-ping c1 #:nonce 11)))
                (test-assert "max-clients: client 2 still healthy"
                             (ok? (repl-client-ping c2 #:nonce 22)))

                ;; Closing client 1 frees a slot for client 3
                (repl-client-close! c1)
                (set! c1 #f)
                (perform-operation (sleep-operation 0.05))
                (let ((r3 (repl-connect sock-path #:client-name "mc-3")))
                  (test-assert "max-clients: client 3 connects after slot freed" (ok? r3))
                  (set! c3 (ok-value r3))
                  (let ((p3 (repl-client-ping c3 #:nonce 33)))
                    (test-assert "max-clients: client 3 ping ok" (ok? p3))
                    (test-equal "max-clients: client 3 nonce 33" 33
                                (assq-ref (ok-value p3) 'nonce))))
                (repl-client-close! c2)
                (set! c2 #f)
                (repl-client-close! c3)
                (set! c3 #f))
              #:unwind? #t)))
        #:socket-path sock-path
        #:max-clients 2))

     ;; 5d-4. #:max-active-evals cap (1401), control/inspect exemption & slot release
     (let ((sock-path (string-append %fibers-tmp-root "/max-evals.sock"))
           (overload-file (string-append %fibers-tmp-root "/overload-file.scm"))
           (img (make-live-image)))
       (write-text-file overload-file "(+ 1 2)\n")
       (call-with-repl-server
        (lambda (_srv)
          (let ((c1 #f) (c2 #f)
                (cc1 (make-condition))
                (cc2 (make-condition))
                (done1 (make-channel))
                (done2 (make-channel)))
            (with-exception-handler
              (lambda (ex)
                (signal-condition! cc1)
                (signal-condition! cc2)
                (when c1 (false-if-exception (repl-client-close! c1)))
                (when c2 (false-if-exception (repl-client-close! c2)))
                (raise-exception ex))
              (lambda ()
                (set! c1 (ok-value (repl-connect sock-path #:client-name "me-1")))
                (set! c2 (ok-value (repl-connect sock-path #:client-name "me-2")))
                (spawn-fiber
                 (lambda ()
                   (put-message done1
                                (repl-client-eval-region
                                 c1 "(use-modules (fibers)) (sleep 60)"
                                 #:cancel-operation (wait-operation cc1)))))
                (spawn-fiber
                 (lambda ()
                   (put-message done2
                                (repl-client-eval-region
                                 c2 "(use-modules (fibers)) (sleep 60)"
                                 #:cancel-operation (wait-operation cc2)))))
                (test-assert "max-active-evals: 2 blocking evals active"
                             (wait-until (lambda () (= (length (image-active-evals img)) 2)) 2000))

                ;; All 4 eval methods return 1401 OVERLOADED while saturated
                (let ((r-reg (repl-client-eval-region c2 "(+ 1 2)" #:concurrent? #t))
                      (r-freg (repl-client-eval-file-region c2 overload-file 1 1 #:concurrent? #t))
                      (r-load (repl-client-load-file! c2 overload-file #:concurrent? #t))
                      (r-rel (repl-client-reload-module! c2 '(guile-user) #:concurrent? #t))
                      (r-bad (repl-client-request c2 'eval/region '((code . 123)))))
                  (test-assert "max-active-evals: 3rd eval/region err" (err? r-reg))
                  (test-equal "max-active-evals: eval/region code 1401" RPC_ERR_OVERLOADED
                              (rpc-error-code (err-error r-reg)))
                  (test-equal "max-active-evals: eval/region data reason" 'max-active-evals
                              (assq-ref (rpc-error-data (err-error r-reg)) 'reason))
                  (test-assert "max-active-evals: eval/file-region err" (err? r-freg))
                  (test-equal "max-active-evals: eval/file-region code 1401" RPC_ERR_OVERLOADED
                              (rpc-error-code (err-error r-freg)))
                  (test-assert "max-active-evals: file/load err" (err? r-load))
                  (test-equal "max-active-evals: file/load code 1401" RPC_ERR_OVERLOADED
                              (rpc-error-code (err-error r-load)))
                  (test-assert "max-active-evals: module/reload err" (err? r-rel))
                  (test-equal "max-active-evals: module/reload code 1401" RPC_ERR_OVERLOADED
                              (rpc-error-code (err-error r-rel)))
                  (test-assert "max-active-evals: invalid params still INVALID_PARAMS" (err? r-bad))
                  (test-equal "max-active-evals: invalid params code -32602" RPC_ERR_INVALID_PARAMS
                              (rpc-error-code (err-error r-bad))))

                ;; Control & read-only introspection remain exempt
                (test-assert "max-active-evals: rpc/ping exempt"
                             (ok? (repl-client-ping c2 #:nonce 9)))
                (test-assert "max-active-evals: eval/list exempt"
                             (ok? (repl-client-eval-list c2)))
                (test-assert "max-active-evals: inspect/describe exempt"
                             (ok? (repl-client-describe c2 #:target 'image)))

                ;; Cancel eval #1 -> slot released cleanly
                (signal-condition! cc1)
                (let ((res1 (get-message done1)))
                  (test-assert "max-active-evals: eval #1 cancelled" (err? res1))
                  (test-equal "max-active-evals: eval #1 code 1301" RPC_ERR_CANCELLED
                              (rpc-error-code (err-error res1))))
                (let ((r-ok (repl-client-eval-region c1 "(+ 20 22)")))
                  (test-assert "max-active-evals: eval succeeds after cancel freed slot" (ok? r-ok))
                  (test-equal "max-active-evals: eval value 42" "42"
                              (assq-ref (car (assq-ref (ok-value r-ok) 'values)) 'repr)))

                ;; Runtime error also releases slot cleanly
                (let ((r-err (repl-client-eval-region c1 "(+ 1 \"bad\")"))
                      (r-after (repl-client-eval-region c1 "(+ 3 4)")))
                  (test-assert "max-active-evals: runtime error returns err" (err? r-err))
                  (test-equal "max-active-evals: runtime error code 2003" RPC_ERR_EVAL_RUNTIME
                              (rpc-error-code (err-error r-err)))
                  (test-assert "max-active-evals: eval succeeds after runtime error" (ok? r-after))
                  (test-equal "max-active-evals: post-error eval value 7" "7"
                              (assq-ref (car (assq-ref (ok-value r-after) 'values)) 'repr)))

                ;; 5 back-to-back sequential evals with only 1 free slot (no release race)
                (let lp ((k 0))
                  (when (< k 5)
                    (let ((rk (repl-client-eval-region c1 "(+ 1 1)")))
                      (test-assert (format #f "max-active-evals: sequential eval #~a ok" k) (ok? rk))
                      (test-equal (format #f "max-active-evals: sequential eval #~a = 2" k) "2"
                                  (assq-ref (car (assq-ref (ok-value rk) 'values)) 'repr)))
                    (lp (+ k 1))))

                ;; Cancel eval #2 and verify clean state
                (signal-condition! cc2)
                (let ((res2 (get-message done2)))
                  (test-assert "max-active-evals: eval #2 cancelled" (err? res2))
                  (test-equal "max-active-evals: eval #2 code 1301" RPC_ERR_CANCELLED
                              (rpc-error-code (err-error res2))))
                (perform-operation (sleep-operation 0.03))
                (let ((lst (repl-client-eval-list c1)))
                  (test-assert "max-active-evals: final eval/list ok" (ok? lst))
                  (test-equal "max-active-evals: final eval/list empty" '()
                              (assq-ref (ok-value lst) 'evals)))

                (repl-client-close! c1)
                (set! c1 #f)
                (repl-client-close! c2)
                (set! c2 #f))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path
        #:max-active-evals 2))

     ;; 5d-5. Contract assertions (INV-E2) on #:max-clients & #:max-active-evals
     (for-each
      (lambda (bad-val)
        (test-assert (format #f "rejects invalid max-clients ~s" bad-val)
                     (with-exception-handler
                       (lambda (ex) (assertion-failure? ex))
                       (lambda ()
                         (start-repl-server
                          #:socket-path (string-append %fibers-tmp-root "/bad-mc.sock")
                          #:max-clients bad-val)
                         #f)
                       #:unwind? #t))
        (test-assert (format #f "rejects invalid max-active-evals ~s" bad-val)
                     (with-exception-handler
                       (lambda (ex) (assertion-failure? ex))
                       (lambda ()
                         (start-repl-server
                          #:socket-path (string-append %fibers-tmp-root "/bad-me.sock")
                          #:max-active-evals bad-val)
                         #f)
                       #:unwind? #t)))
      (list 0 -1 "bad" 'bad)))))

;; -----------------------------------------------------------------------
;; Group 5e: Duplicate in-flight RPC request IDs (PROBE-R1)
;; -----------------------------------------------------------------------
(test-group "duplicate-inflight-request-ids"
  (run-fibers-test
   (lambda ()
     (define (wait-until pred max-ms)
       (let ((deadline (+ (gm-monotonic-ns) (* max-ms 1000000))))
         (let loop ()
           (if (pred)
               #t
               (if (>= (gm-monotonic-ns) deadline)
                   #f
                   (begin
                     (perform-operation (sleep-operation 0.01))
                     (loop)))))))

     (define (wait-until-eval-count img target max-ms)
       (wait-until (lambda () (= (length (image-active-evals img)) target))
                   max-ms))

     (define (eval-req-frame id code)
       (ok-value (encode-rpc-frame
                  (make-rpc-request id 'eval/region
                                    `((code . ,code)
                                      (filename . "repl")
                                      (line . 0)
                                      (col . 0)
                                      (capture-output? . #t))))))

     (define (send-eval-req raw id code)
       (raw-send-all raw (eval-req-frame id code)))

     (define (read-msg raw dec)
       (let ((f (raw-read-one-frame raw dec)))
         (and (ok? f)
              (bytevector? (ok-value f))
              (let ((m (decode-rpc-message (ok-value f))))
                (and (ok? m) (ok-value m))))))

     ;; 5e-1. PROBE-R1 exact repro (integer ID: sequential + pipelined)
     (let ((sock-path (string-append %fibers-tmp-root "/r1-dup-int.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                ;; Sequential duplicate integer ID=1
                (send-eval-req raw 1 "(let loop () (loop))")
                (test-assert "PROBE-R1 int: first eval active"
                             (wait-until-eval-count img 1 2000))
                (send-eval-req raw 1 "(let loop () (loop))")
                (let ((dup (read-msg raw dec)))
                  (test-assert "PROBE-R1 int: dup reply decoded" (pair? dup))
                  (test-equal "PROBE-R1 int: dup is response-err" 'response-err (car dup))
                  (test-equal "PROBE-R1 int: dup id 1" 1 (assq-ref (cdr dup) 'id))
                  (test-equal "PROBE-R1 int: dup code -32600" RPC_ERR_INVALID_REQUEST
                              (assq-ref (cdr dup) 'code))
                  (test-equal "PROBE-R1 int: dup reason duplicate-id" 'duplicate-id
                              (assq-ref (assq-ref (cdr dup) 'data) 'reason))
                  (test-equal "PROBE-R1 int: dup data id 1" 1
                              (assq-ref (assq-ref (cdr dup) 'data) 'id)))
                (test-equal "PROBE-R1 int: duplicate did not launch second eval"
                            1 (length (image-active-evals img)))
                (raw-send-all
                 raw
                 (ok-value (encode-rpc-frame (make-rpc-notification 'rpc/cancel '((id . 1))))))
                (let ((can (read-msg raw dec)))
                  (test-assert "PROBE-R1 int: cancel reply decoded" (pair? can))
                  (test-equal "PROBE-R1 int: cancel is response-err" 'response-err (car can))
                  (test-equal "PROBE-R1 int: cancel id 1" 1 (assq-ref (cdr can) 'id))
                  (test-equal "PROBE-R1 int: cancel code 1301" RPC_ERR_CANCELLED
                              (assq-ref (cdr can) 'code)))
                (test-assert "PROBE-R1 int: active evals empty after cancel"
                             (wait-until-eval-count img 0 1000))

                ;; Pipelined in one send: dup eval/region id=2 + rpc/cancel id=2
                (raw-send-all
                 raw
                 (bv-concat
                  (eval-req-frame 2 "(let loop () (loop))")
                  (eval-req-frame 2 "(let loop () (loop))")
                  (ok-value (encode-rpc-frame (make-rpc-notification 'rpc/cancel '((id . 2)))))))
                (let* ((m1 (read-msg raw dec))
                       (m2 (read-msg raw dec))
                       (codes (list (assq-ref (cdr m1) 'code)
                                    (assq-ref (cdr m2) 'code))))
                  (test-assert "PROBE-R1 pipelined: got -32600 duplicate-id"
                               (memv RPC_ERR_INVALID_REQUEST codes))
                  (test-assert "PROBE-R1 pipelined: got 1301 cancelled"
                               (memv RPC_ERR_CANCELLED codes))
                  (test-assert "PROBE-R1 pipelined: active evals empty"
                               (wait-until-eval-count img 0 1000)))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path))

     ;; 5e-2. Duplicate string RPC ID (equal? matching across distinct string instances)
     (let ((sock-path (string-append %fibers-tmp-root "/r1-dup-str.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                (send-eval-req raw (string-copy "req-dup-1") "(let loop () (loop))")
                (test-assert "PROBE-R1 str: first eval active"
                             (wait-until-eval-count img 1 2000))
                (send-eval-req raw (string-copy "req-dup-1") "(let loop () (loop))")
                (let ((dup (read-msg raw dec)))
                  (test-equal "PROBE-R1 str: dup is response-err" 'response-err (car dup))
                  (test-equal "PROBE-R1 str: dup id matches" "req-dup-1" (assq-ref (cdr dup) 'id))
                  (test-equal "PROBE-R1 str: dup code -32600" RPC_ERR_INVALID_REQUEST
                              (assq-ref (cdr dup) 'code))
                  (test-equal "PROBE-R1 str: dup reason duplicate-id" 'duplicate-id
                              (assq-ref (assq-ref (cdr dup) 'data) 'reason)))
                (test-equal "PROBE-R1 str: active eval count stays 1"
                            1 (length (image-active-evals img)))
                (raw-send-all
                 raw
                 (ok-value (encode-rpc-frame
                            (make-rpc-notification 'rpc/cancel
                                                   `((id . ,(string-copy "req-dup-1")))))))
                (let ((can (read-msg raw dec)))
                  (test-equal "PROBE-R1 str: cancel code 1301" RPC_ERR_CANCELLED
                              (assq-ref (cdr can) 'code))
                  (test-equal "PROBE-R1 str: cancel id matches" "req-dup-1"
                              (assq-ref (cdr can) 'id)))
                (test-assert "PROBE-R1 str: active evals empty after cancel"
                             (wait-until-eval-count img 0 1000))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path))

     ;; 5e-3. Disconnect cleanup after duplicate-ID attempt (zero orphaned evals)
     (let ((sock-path (string-append %fibers-tmp-root "/r1-dup-disc.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                (send-eval-req raw 99 "(let loop () (loop))")
                (test-assert "dup-disconnect: first eval active"
                             (wait-until-eval-count img 1 2000))
                (send-eval-req raw 99 "(let loop () (loop))")
                (let ((dup (read-msg raw dec)))
                  (test-equal "dup-disconnect: dup code -32600" RPC_ERR_INVALID_REQUEST
                              (assq-ref (cdr dup) 'code)))
                (test-equal "dup-disconnect: active eval count is 1"
                            1 (length (image-active-evals img)))
                ((@ (guile) close-port) raw)
                (test-assert "dup-disconnect: active evals empty after close"
                             (wait-until-eval-count img 0 1000)))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path))

     ;; 5e-4. Cross-method collision & eval-slot preservation (#:max-active-evals 1)
     (let ((sock-path (string-append %fibers-tmp-root "/r1-dup-cross.sock"))
           (dup-file (string-append %fibers-tmp-root "/dup-file.scm"))
           (img (make-live-image)))
       (write-text-file dup-file "(+ 1 2)\n")
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                (send-eval-req raw 7 "(let loop () (loop))")
                (test-assert "cross-method: id=7 active"
                             (wait-until-eval-count img 1 2000))
                ;; Send 4 colliding requests with id=7 across different methods
                (raw-send-all
                 raw
                 (bv-concat
                  (ok-value (encode-rpc-frame (make-rpc-request 7 'rpc/ping '((nonce . 7)))))
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 7 'eval/file-region
                                               `((path . ,dup-file)
                                                 (start-line . 1)
                                                 (end-line . 1)))))
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 7 'inspect/describe '((target . image)))))
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 7 'eval/region '((code . 123)))))))
                (let lp ((k 0))
                  (when (< k 4)
                    (let ((m (read-msg raw dec)))
                      (test-equal (format #f "cross-method #~a response-err" k)
                                  'response-err (car m))
                      (test-equal (format #f "cross-method #~a code -32600" k)
                                  RPC_ERR_INVALID_REQUEST (assq-ref (cdr m) 'code))
                      (test-equal (format #f "cross-method #~a reason duplicate-id" k)
                                  'duplicate-id (assq-ref (assq-ref (cdr m) 'data) 'reason)))
                    (lp (+ k 1))))
                (test-equal "cross-method: original eval still active"
                            1 (length (image-active-evals img)))
                ;; Distinct id=8 rpc/ping succeeds
                (raw-send-all
                 raw
                 (ok-value (encode-rpc-frame (make-rpc-request 8 'rpc/ping '((nonce . 8))))))
                (let ((p (read-msg raw dec)))
                  (test-equal "cross-method: ping id=8 ok" 'response-ok (car p))
                  (test-equal "cross-method: ping id=8 pong" #t
                              (assq-ref (assq-ref (cdr p) 'result) 'pong)))
                ;; Cancel id=7 cleanly
                (raw-send-all
                 raw
                 (ok-value (encode-rpc-frame (make-rpc-notification 'rpc/cancel '((id . 7))))))
                (let ((can (read-msg raw dec)))
                  (test-equal "cross-method: id=7 cancel code 1301" RPC_ERR_CANCELLED
                              (assq-ref (cdr can) 'code)))
                (test-assert "cross-method: active evals empty"
                             (wait-until-eval-count img 0 1000))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path
        #:max-active-evals 1))

     ;; 5e-5. Non-eval/region async in-flight collision (eval/file-region)
     (let ((sock-path (string-append %fibers-tmp-root "/r1-dup-freg.sock"))
           (slow-file (string-append %fibers-tmp-root "/slow-freg.scm"))
           (img (make-live-image)))
       (write-text-file slow-file "(use-modules (fibers))\n(sleep 0.25)\n'done-freg\n")
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock-path)
                ;; Pipeline slow eval/file-region id=20 + colliding eval/region id=20
                (raw-send-all
                 raw
                 (bv-concat
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 20 'eval/file-region
                                               `((path . ,slow-file)
                                                 (start-line . 1)
                                                 (end-line . 3)))))
                  (eval-req-frame 20 "(+ 1 2)")))
                (let* ((m1 (read-msg raw dec))
                       (m2 (read-msg raw dec))
                       (err-msg (if (eq? (car m1) 'response-err) m1 m2))
                       (ok-msg  (if (eq? (car m1) 'response-ok) m1 m2)))
                  (test-equal "freg-dup: err is response-err" 'response-err (car err-msg))
                  (test-equal "freg-dup: err id 20" 20 (assq-ref (cdr err-msg) 'id))
                  (test-equal "freg-dup: err code -32600" RPC_ERR_INVALID_REQUEST
                              (assq-ref (cdr err-msg) 'code))
                  (test-equal "freg-dup: err reason duplicate-id" 'duplicate-id
                              (assq-ref (assq-ref (cdr err-msg) 'data) 'reason))
                  (test-equal "freg-dup: ok is response-ok" 'response-ok (car ok-msg))
                  (test-equal "freg-dup: ok id 20" 20 (assq-ref (cdr ok-msg) 'id))
                  (test-equal "freg-dup: ok value done-freg" "done-freg"
                              (assq-ref (car (assq-ref (assq-ref (cdr ok-msg) 'result) 'values))
                                        'repr)))
                ;; Reuse id=20 after completion succeeds
                (send-eval-req raw 20 "(+ 40 2)")
                (let ((r3 (read-msg raw dec)))
                  (test-equal "freg-dup: id=20 reuse ok" 'response-ok (car r3))
                  (test-equal "freg-dup: id=20 reuse value 42" "42"
                              (assq-ref (car (assq-ref (assq-ref (cdr r3) 'result) 'values))
                                        'repr)))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path))

     ;; 5e-6. Sequential ID reuse (after completion & cancel) + per-session isolation
     (let ((sock-path (string-append %fibers-tmp-root "/r1-dup-reuse.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw1 (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (raw2 (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec1 (make-frame-decoder))
                (dec2 (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw1))
                (false-if-exception ((@ (guile) close-port) raw2))
                (raise-exception ex))
              (lambda ()
                (connect raw1 AF_UNIX sock-path)
                (connect raw2 AF_UNIX sock-path)
                ;; Sequential reuse of id=1 after normal completion
                (send-eval-req raw1 1 "(+ 10 5)")
                (let ((r1 (read-msg raw1 dec1)))
                  (test-equal "id-reuse: first eval ok" 'response-ok (car r1))
                  (test-equal "id-reuse: first eval 15" "15"
                              (assq-ref (car (assq-ref (assq-ref (cdr r1) 'result) 'values))
                                        'repr)))
                (send-eval-req raw1 1 "(+ 20 5)")
                (let ((r2 (read-msg raw1 dec1)))
                  (test-equal "id-reuse: post-completion reuse ok" 'response-ok (car r2))
                  (test-equal "id-reuse: post-completion reuse 25" "25"
                              (assq-ref (car (assq-ref (assq-ref (cdr r2) 'result) 'values))
                                        'repr)))
                ;; Sequential reuse of id=1 immediately after cancellation
                (send-eval-req raw1 1 "(let loop () (loop))")
                (test-assert "id-reuse: cancel target active"
                             (wait-until-eval-count img 1 2000))
                (raw-send-all
                 raw1
                 (ok-value (encode-rpc-frame (make-rpc-notification 'rpc/cancel '((id . 1))))))
                (let ((rc (read-msg raw1 dec1)))
                  (test-equal "id-reuse: cancel 1301" RPC_ERR_CANCELLED
                              (assq-ref (cdr rc) 'code)))
                (send-eval-req raw1 1 "(+ 30 5)")
                (let ((r3 (read-msg raw1 dec1)))
                  (test-equal "id-reuse: post-cancel reuse ok" 'response-ok (car r3))
                  (test-equal "id-reuse: post-cancel reuse 35" "35"
                              (assq-ref (car (assq-ref (assq-ref (cdr r3) 'result) 'values))
                                        'repr)))
                ;; Per-session isolation: raw1 and raw2 both run id=1 concurrently
                (send-eval-req raw1 1 "(let loop () (loop))")
                (send-eval-req raw2 1 "(let loop () (loop))")
                (test-assert "session-isolation: both sessions run id=1 concurrently"
                             (wait-until-eval-count img 2 2000))
                (raw-send-all
                 raw1
                 (ok-value (encode-rpc-frame (make-rpc-notification 'rpc/cancel '((id . 1))))))
                (let ((c1 (read-msg raw1 dec1)))
                  (test-equal "session-isolation: raw1 cancelled 1301" RPC_ERR_CANCELLED
                              (assq-ref (cdr c1) 'code)))
                (test-assert "session-isolation: raw2 eval remains active"
                             (wait-until-eval-count img 1 1000))
                (raw-send-all
                 raw2
                 (ok-value (encode-rpc-frame (make-rpc-notification 'rpc/cancel '((id . 1))))))
                (let ((c2 (read-msg raw2 dec2)))
                  (test-equal "session-isolation: raw2 cancelled 1301" RPC_ERR_CANCELLED
                              (assq-ref (cdr c2) 'code)))
                (test-assert "session-isolation: all evals drained"
                             (wait-until-eval-count img 0 1000))
                ((@ (guile) close-port) raw1)
                ((@ (guile) close-port) raw2))
              #:unwind? #t)))
        #:image img
        #:socket-path sock-path)))))

;; -----------------------------------------------------------------------
;; Group 5f: <repl-client> corrupt server frames, log/error & id=#f errors
;; -----------------------------------------------------------------------
(test-group "client-corrupt-frames-and-server-errors"
  (run-fibers-test
   (lambda ()
     (define (with-mock-unix-server sock-path handler client-proc)
       (false-if-exception (delete-file sock-path))
       (let ((lsock (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
             (done-cond (make-condition))
             (srv-done (make-condition)))
         (bind lsock AF_UNIX sock-path)
         (chmod sock-path #o600)
         (listen lsock 4)
         (spawn-fiber
          (lambda ()
            (let ((peer #f))
              (with-exception-handler
                (lambda (_ex)
                  (when peer (false-if-exception ((@ (guile) close-port) peer)))
                  (signal-condition! srv-done))
                (lambda ()
                  (let accept-loop ()
                    (let ((acc
                           (catch 'system-error
                             (lambda ()
                               (let ((res (accept lsock (logior SOCK_NONBLOCK SOCK_CLOEXEC))))
                                 (if res (car res) 'would-block)))
                             (lambda args
                               (let ((eno (system-error-errno args)))
                                 (if (or (= eno EAGAIN) (= eno EWOULDBLOCK) (= eno EINTR))
                                     'would-block
                                     'err))))))
                      (cond
                       ((eq? acc 'would-block)
                        (let ((ev (perform-operation
                                   (choice-operation
                                    (wrap-operation (wait-operation done-cond)
                                                    (lambda () 'done))
                                    (wrap-operation (sleep-operation 0.005)
                                                    (lambda () 'poll))))))
                          (unless (eq? ev 'done)
                            (accept-loop))))
                       ((eq? acc 'err) #f)
                       (else
                        (set! peer acc)
                        (handler peer done-cond)
                        (false-if-exception ((@ (guile) close-port) peer))
                        (set! peer #f)))))
                  (signal-condition! srv-done))
                #:unwind? #t))))
         (define (cleanup!)
           (signal-condition! done-cond)
           (perform-operation
            (choice-operation (wait-operation srv-done)
                              (sleep-operation 0.5)))
           (false-if-exception ((@ (guile) close-port) lsock))
           (false-if-exception (delete-file sock-path)))
         (let ((res (with-exception-handler
                      (lambda (ex)
                        (cleanup!)
                        (raise-exception ex))
                      (lambda () (client-proc sock-path done-cond))
                      #:unwind? #t)))
           (cleanup!)
           res)))

     ;; 5f-1. PROBE-R5 exact repro: framed corrupt S-exp "((((" with socket kept open
     (let ((sock-path (string-append %fibers-tmp-root "/r5-corrupt-sexp.sock"))
           (seen-errs (make-atomic-box '())))
       (with-mock-unix-server
        sock-path
        (lambda (peer done-cond)
          (let ((dec (make-frame-decoder)))
            (raw-read-one-frame peer dec)
            (raw-send-all peer (ok-value (encode-frame (string->utf8 "(((("))))
            ;; Keep peer open intentionally so client MUST conclude on corrupt frame!
            (perform-operation (wait-operation done-cond))))
        (lambda (path _done)
          (let ((c (ok-value (repl-connect
                              path
                              #:hello? #f
                              #:on-error (lambda (e)
                                           (atomic-box-set!
                                            seen-errs
                                            (cons e (atomic-box-ref seen-errs))))))))
            (let* ((t0 (gm-monotonic-ns))
                   (r (repl-client-ping c #:nonce 1))
                   (ms (/ (- (gm-monotonic-ns) t0) 1000000.0)))
              (test-assert "PROBE-R5: ping fails promptly (< 1000ms)" (< ms 1000.0))
              (test-assert "PROBE-R5: ping returns err" (err? r))
              (test-assert "PROBE-R5: error is wire-error" (wire-error? (err-error r)))
              (test-equal "PROBE-R5: error code -32700 PARSE" RPC_ERR_PARSE
                          (wire-error-code (err-error r)))
              (test-assert "PROBE-R5: client is now closed" (not (repl-client-open? c)))
              (test-assert "PROBE-R5: closed-operation ready"
                           (eq? 'closed
                                (perform-operation
                                 (choice-operation
                                  (wrap-operation (repl-client-closed-operation c)
                                                  (lambda () 'closed))
                                  (wrap-operation (sleep-operation 0.2)
                                                  (lambda () 'timeout))))))
              (test-assert "PROBE-R5: last-error recorded"
                           (and (wire-error? (repl-client-last-error c))
                                (= (wire-error-code (repl-client-last-error c)) RPC_ERR_PARSE)))
              (test-equal "PROBE-R5: on-error invoked once" 1
                          (length (atomic-box-ref seen-errs)))
              (test-assert "PROBE-R5: on-error received wire-error"
                           (wire-error? (car (atomic-box-ref seen-errs)))))
            (repl-client-close! c)))))

     ;; 5f-2. Invalid RPC envelope (wrong protocol version 99) with socket kept open
     (let ((sock-path (string-append %fibers-tmp-root "/r5-bad-env.sock")))
       (with-mock-unix-server
        sock-path
        (lambda (peer done-cond)
          (let ((dec (make-frame-decoder)))
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (ok-value (encode-frame
                        (string->utf8 "(response-ok 99 ((id . 1) (result . ())))"))))
            (perform-operation (wait-operation done-cond))))
        (lambda (path _done)
          (let ((c (ok-value (repl-connect path #:hello? #f))))
            (let ((r (repl-client-ping c #:nonce 2)))
              (test-assert "bad-envelope: ping returns err" (err? r))
              (test-assert "bad-envelope: error is wire-error" (wire-error? (err-error r)))
              (test-equal "bad-envelope: code -32600 INVALID_REQUEST" RPC_ERR_INVALID_REQUEST
                          (wire-error-code (err-error r)))
              (test-assert "bad-envelope: client closed" (not (repl-client-open? c))))
            (repl-client-close! c)))))

     ;; 5f-3. Corrupt frame + valid response-ok in the SAME chunk -> fails closed
     (let ((sock-path (string-append %fibers-tmp-root "/r5-corrupt-plus-ok.sock")))
       (with-mock-unix-server
        sock-path
        (lambda (peer done-cond)
          (let ((dec (make-frame-decoder)))
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (bv-concat
              (ok-value (encode-frame (string->utf8 "((((")))
              (ok-value (encode-rpc-frame (make-rpc-response-ok 1 '((pong . #t)))))))
            (perform-operation (wait-operation done-cond))))
        (lambda (path _done)
          (let ((c (ok-value (repl-connect path #:hello? #f))))
            (let ((r (repl-client-ping c #:nonce 3)))
              (test-assert "corrupt+ok: fails instead of skipping corrupt frame" (err? r))
              (test-assert "corrupt+ok: wire-error" (wire-error? (err-error r)))
              (test-equal "corrupt+ok: code -32700" RPC_ERR_PARSE
                          (wire-error-code (err-error r)))
              (test-assert "corrupt+ok: client closed" (not (repl-client-open? c))))
            (repl-client-close! c)))))

     ;; 5f-4a. Fatal log/error 1401 OVERLOADED during repl-connect session/hello
     (let ((sock-path (string-append %fibers-tmp-root "/r5-log-1401.sock"))
           (seen (make-atomic-box #f)))
       (with-mock-unix-server
        sock-path
        (lambda (peer done-cond)
          (let ((dec (make-frame-decoder)))
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (ok-value (encode-rpc-frame
                        (make-rpc-log-error RPC_ERR_OVERLOADED
                                            "max clients reached"
                                            #:data '((reason . max-clients))))))
            (perform-operation (wait-operation done-cond))))
        (lambda (path _done)
          (let ((r (repl-connect path
                                 #:on-error (lambda (e) (atomic-box-set! seen e)))))
            (test-assert "log/error 1401: repl-connect returns err" (err? r))
            (test-assert "log/error 1401: error is rpc-error" (rpc-error? (err-error r)))
            (test-equal "log/error 1401: code 1401" RPC_ERR_OVERLOADED
                        (rpc-error-code (err-error r)))
            (test-equal "log/error 1401: data reason max-clients" 'max-clients
                        (assq-ref (rpc-error-data (err-error r)) 'reason))
            (test-assert "log/error 1401: on-error received rpc-error"
                         (and (rpc-error? (atomic-box-ref seen))
                              (= (rpc-error-code (atomic-box-ref seen))
                                 RPC_ERR_OVERLOADED)))))))

     ;; 5f-4b. Fatal log/error 1400 FRAME_TOO_LARGE mid-session (socket kept open)
     (let ((sock-path (string-append %fibers-tmp-root "/r5-log-1400.sock")))
       (with-mock-unix-server
        sock-path
        (lambda (peer done-cond)
          (let ((dec (make-frame-decoder)))
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (ok-value (encode-rpc-frame
                        (make-rpc-log-error RPC_ERR_FRAME_TOO_LARGE "frame too large"))))
            (perform-operation (wait-operation done-cond))))
        (lambda (path _done)
          (let ((c (ok-value (repl-connect path #:hello? #f))))
            (let ((r (repl-client-ping c #:nonce 4)))
              (test-assert "log/error 1400: ping returns err" (err? r))
              (test-assert "log/error 1400: rpc-error" (rpc-error? (err-error r)))
              (test-equal "log/error 1400: code 1400" RPC_ERR_FRAME_TOO_LARGE
                          (rpc-error-code (err-error r)))
              (test-assert "log/error 1400: client closed" (not (repl-client-open? c)))
              (test-equal "log/error 1400: last-error code 1400" RPC_ERR_FRAME_TOO_LARGE
                          (rpc-error-code (repl-client-last-error c))))
            (repl-client-close! c)))))

     ;; 5f-5a. Advisory non-fatal log/error recorded & callback invoked while session stays open
     (let ((sock-path (string-append %fibers-tmp-root "/r5-log-advisory.sock"))
           (seen (make-atomic-box #f)))
       (with-mock-unix-server
        sock-path
        (lambda (peer done-cond)
          (let ((dec (make-frame-decoder)))
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (bv-concat
              (ok-value (encode-rpc-frame
                         (make-rpc-log-error 5000 "bg warning" #:data '((job . 7)))))
              (ok-value (encode-rpc-frame
                         (make-rpc-response-ok 1 '((pong . #t) (nonce . 5)))))))
            (perform-operation (wait-operation done-cond))))
        (lambda (path _done)
          (let ((c (ok-value (repl-connect
                              path
                              #:hello? #f
                              #:on-error (lambda (e) (atomic-box-set! seen e))))))
            (let ((r (repl-client-ping c #:nonce 5)))
              (test-assert "advisory log/error: ping still ok" (ok? r))
              (test-equal "advisory log/error: pong #t" #t (assq-ref (ok-value r) 'pong))
              (test-assert "advisory log/error: client remains open" (repl-client-open? c))
              (test-assert "advisory log/error: last-error is rpc-error 5000"
                           (and (rpc-error? (repl-client-last-error c))
                                (= (rpc-error-code (repl-client-last-error c)) 5000)))
              (test-equal "advisory log/error: last-error data job=7" 7
                          (assq-ref (rpc-error-data (repl-client-last-error c)) 'job))
              (test-assert "advisory log/error: on-error callback invoked"
                           (and (rpc-error? (atomic-box-ref seen))
                                (= (rpc-error-code (atomic-box-ref seen)) 5000))))
            (repl-client-close! c)))))

     ;; 5f-5b. Non-1400/1401 log/error followed immediately by EOF surfaces rpc-error
     (let ((sock-path (string-append %fibers-tmp-root "/r5-log-eof.sock")))
       (with-mock-unix-server
        sock-path
        (lambda (peer _done-cond)
          (let ((dec (make-frame-decoder)))
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (ok-value (encode-rpc-frame
                        (make-rpc-log-error RPC_ERR_INTERNAL "worker died"))))))
        (lambda (path _done)
          (let ((c (ok-value (repl-connect path #:hello? #f))))
            (let ((r (repl-client-ping c #:nonce 6)))
              (test-assert "log/error+EOF: ping returns err" (err? r))
              (test-assert "log/error+EOF: surfaces rpc-error (not ECONNRESET)"
                           (rpc-error? (err-error r)))
              (test-equal "log/error+EOF: code -32603 INTERNAL" RPC_ERR_INTERNAL
                          (rpc-error-code (err-error r)))
              (test-equal "log/error+EOF: message preserved" "worker died"
                          (rpc-error-message (err-error r)))
              (test-assert "log/error+EOF: client closed" (not (repl-client-open? c))))
            (repl-client-close! c)))))

     ;; 5f-5c. Malformed log/error notification params -> concludes with wire-error -32600
     (let ((sock-path (string-append %fibers-tmp-root "/r5-log-malformed.sock")))
       (with-mock-unix-server
        sock-path
        (lambda (peer done-cond)
          (let ((dec (make-frame-decoder)))
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (ok-value (encode-rpc-frame
                        (make-rpc-notification 'log/error
                                               '((code . "bad") (message . 123))))))
            (perform-operation (wait-operation done-cond))))
        (lambda (path _done)
          (let ((c (ok-value (repl-connect path #:hello? #f))))
            (let ((r (repl-client-ping c #:nonce 7)))
              (test-assert "malformed log/error: ping returns err" (err? r))
              (test-assert "malformed log/error: wire-error" (wire-error? (err-error r)))
              (test-equal "malformed log/error: code -32600" RPC_ERR_INVALID_REQUEST
                          (wire-error-code (err-error r)))
              (test-assert "malformed log/error: client closed" (not (repl-client-open? c))))
            (repl-client-close! c)))))

     ;; 5f-6. response-err with id=#f unblocks pending request & preserves healthy session
     (let ((sock-path (string-append %fibers-tmp-root "/r5-id-false.sock"))
           (seen (make-atomic-box #f)))
       (with-mock-unix-server
        sock-path
        (lambda (peer done-cond)
          (let ((dec (make-frame-decoder)))
            ;; First request -> reply with response-err id=#f
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (ok-value (encode-rpc-frame
                        (make-rpc-response-err #f RPC_ERR_PARSE "bad request"))))
            ;; Second request -> reply with normal response-ok id=2
            (raw-read-one-frame peer dec)
            (raw-send-all
             peer
             (ok-value (encode-rpc-frame
                        (make-rpc-response-ok 2 '((pong . #t) (nonce . 2))))))
            (perform-operation (wait-operation done-cond))))
        (lambda (path _done)
          (let ((c (ok-value (repl-connect
                              path
                              #:hello? #f
                              #:on-error (lambda (e) (atomic-box-set! seen e))))))
            (let ((r1 (repl-client-ping c #:nonce 1)))
              (test-assert "response-err id=#f: first ping fails promptly" (err? r1))
              (test-assert "response-err id=#f: error is rpc-error" (rpc-error? (err-error r1)))
              (test-equal "response-err id=#f: code -32700" RPC_ERR_PARSE
                          (rpc-error-code (err-error r1)))
              (test-equal "response-err id=#f: message preserved" "bad request"
                          (rpc-error-message (err-error r1)))
              (test-assert "response-err id=#f: last-error recorded"
                           (and (rpc-error? (repl-client-last-error c))
                                (= (rpc-error-code (repl-client-last-error c)) RPC_ERR_PARSE)))
              (test-assert "response-err id=#f: on-error received rpc-error"
                           (and (rpc-error? (atomic-box-ref seen))
                                (= (rpc-error-code (atomic-box-ref seen)) RPC_ERR_PARSE)))
              (test-assert "response-err id=#f: client remains open" (repl-client-open? c)))
            (let ((r2 (repl-client-ping c #:nonce 2)))
              (test-assert "response-err id=#f: subsequent ping succeeds" (ok? r2))
              (test-equal "response-err id=#f: subsequent pong #t" #t
                          (assq-ref (ok-value r2) 'pong)))
            (repl-client-close! c)))))

     ;; 5f-7. Contract assertions (INV-E2) on #:on-error & repl-client-last-error
     (for-each
      (lambda (bad-cb)
        (test-assert (format #f "repl-connect rejects invalid on-error ~s" bad-cb)
                     (with-exception-handler
                       (lambda (ex) (assertion-failure? ex))
                       (lambda ()
                         (repl-connect (string-append %fibers-tmp-root "/no-such.sock")
                                       #:on-error bad-cb)
                         #f)
                       #:unwind? #t))
        (test-assert (format #f "call-with-repl-client rejects invalid on-error ~s" bad-cb)
                     (with-exception-handler
                       (lambda (ex) (assertion-failure? ex))
                       (lambda ()
                         (call-with-repl-client
                          (lambda (_c) #t)
                          (string-append %fibers-tmp-root "/no-such.sock")
                          #:on-error bad-cb)
                         #f)
                       #:unwind? #t)))
      (list 123 "bad"))
     (test-assert "repl-client-last-error rejects non-client"
                  (with-exception-handler
                    (lambda (ex) (assertion-failure? ex))
                    (lambda () (repl-client-last-error 'not-a-client) #f)
                    #:unwind? #t)))))

;; -----------------------------------------------------------------------
;; Group 5g: Cancellable eval/file-region, file/load, module/reload & async module/set (Finding #6)
;; -----------------------------------------------------------------------
(test-group "cancellable-file-load-reload-and-async-module-set"
  (run-fibers-test
   (lambda ()
     (define (wait-until pred max-ms)
       (let ((deadline (+ (gm-monotonic-ns) (* max-ms 1000000))))
         (let loop ()
           (if (pred)
               #t
               (if (>= (gm-monotonic-ns) deadline)
                   #f
                   (begin
                     (perform-operation (sleep-operation 0.01))
                     (loop)))))))

     (let* ((sock-path (string-append %fibers-tmp-root "/r3-cancel-file.sock"))
            (img (make-live-image))
            (sleep-file (string-append %fibers-tmp-root "/r3-sleep.scm"))
            (loop-file (string-append %fibers-tmp-root "/r3-loop.scm"))
            (mod-dir (string-append %fibers-tmp-root "/r3-mods"))
            (rel-file (string-append mod-dir "/gmtest-r3-rel.scm"))
            (slow-mod-file (string-append mod-dir "/gmtest-r3-slowset.scm"))
            (orig-load-path %load-path))
       (mkdir mod-dir #o700)
       (write-text-file sleep-file "(use-modules (fibers))\n(sleep 10)\n'never\n")
       (write-text-file loop-file "(let loop () (loop))\n")
       (write-text-file rel-file
                        "(define-module (gmtest-r3-rel) #:export (r3-fn))\n(define (r3-fn) 'orig-v1)\n")
       (write-text-file slow-mod-file
                        "(define-module (gmtest-r3-slowset) #:export (slow-val))\n(usleep 250000)\n(define slow-val 99)\n")
       (set! %load-path (cons mod-dir %load-path))
       (with-exception-handler
         (lambda (ex)
           (set! %load-path orig-load-path)
           (raise-exception ex))
         (lambda ()
           (call-with-repl-server
            (lambda (_srv)
              (call-with-repl-client
               (lambda (c)
                 ;; PROBE-R3a: Cancel eval/file-region running (sleep 10)
                 (let* ((t0 (gm-monotonic-ns))
                        (r1 (repl-client-eval-file-region
                             c sleep-file 1 3
                             #:cancel-operation (sleep-operation 0.03)))
                        (ms1 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                   (test-assert "PROBE-R3: eval/file-region sleep cancelled" (err? r1))
                   (test-equal "PROBE-R3: eval/file-region sleep code 1301" RPC_ERR_CANCELLED
                               (rpc-error-code (err-error r1)))
                   (test-assert "PROBE-R3: eval/file-region sleep < 500ms" (< ms1 500.0)))

                 ;; PROBE-R3b: Cancel eval/file-region running tight CPU loop
                 (let* ((t0 (gm-monotonic-ns))
                        (r2 (repl-client-eval-file-region
                             c loop-file 1 1
                             #:cancel-operation (sleep-operation 0.03)))
                        (ms2 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                   (test-assert "PROBE-R3: eval/file-region CPU loop cancelled" (err? r2))
                   (test-equal "PROBE-R3: eval/file-region CPU loop code 1301" RPC_ERR_CANCELLED
                               (rpc-error-code (err-error r2)))
                   (test-assert "PROBE-R3: eval/file-region CPU loop < 500ms" (< ms2 500.0)))

                 ;; Cancel file/load running (sleep 10)
                 (let* ((t0 (gm-monotonic-ns))
                        (r3 (repl-client-load-file!
                             c sleep-file
                             #:cancel-operation (sleep-operation 0.03)))
                        (ms3 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                   (test-assert "PROBE-R3: file/load cancelled" (err? r3))
                   (test-equal "PROBE-R3: file/load code 1301" RPC_ERR_CANCELLED
                               (rpc-error-code (err-error r3)))
                   (test-assert "PROBE-R3: file/load < 500ms" (< ms3 500.0)))

                 ;; Cancel module/reload running (sleep 10) -> preserves exports & frees gate
                 (test-assert "PROBE-R3: initial r3-rel load ok"
                              (ok? (repl-client-eval-region c "(use-modules (gmtest-r3-rel)) (r3-fn)")))
                 (write-text-file
                  rel-file
                  "(define-module (gmtest-r3-rel) #:export (r3-fn))\n(use-modules (fibers))\n(sleep 10)\n(define (r3-fn) 'bad)\n")
                 (let* ((t0 (gm-monotonic-ns))
                        (r4 (repl-client-reload-module!
                             c '(gmtest-r3-rel)
                             #:cancel-operation (sleep-operation 0.03)))
                        (ms4 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                   (test-assert "PROBE-R3: module/reload cancelled" (err? r4))
                   (test-equal "PROBE-R3: module/reload code 1301" RPC_ERR_CANCELLED
                               (rpc-error-code (err-error r4)))
                   (test-assert "PROBE-R3: module/reload < 500ms" (< ms4 500.0)))
                 (let ((chk (repl-client-eval-region c "(r3-fn)")))
                   (test-equal "PROBE-R3: cancelled reload kept orig-v1" "orig-v1"
                               (assq-ref (car (assq-ref (ok-value chk) 'values)) 'repr)))
                 (write-text-file
                  rel-file
                  "(define-module (gmtest-r3-rel) #:export (r3-fn))\n(define (r3-fn) 'clean-v2)\n")
                 (test-assert "PROBE-R3: subsequent reload succeeds after cancel"
                              (ok? (repl-client-reload-module! c '(gmtest-r3-rel))))
                 (let ((chk2 (repl-client-eval-region c "(r3-fn)")))
                   (test-equal "PROBE-R3: updated r3-fn is clean-v2" "clean-v2"
                               (assq-ref (car (assq-ref (ok-value chk2) 'values)) 'repr)))

                 ;; Non-blocking module/set: rpc/ping on same session completes while module/set sleeps 250ms
                 (let ((set-done (make-channel)))
                   (spawn-fiber
                    (lambda ()
                      (put-message set-done
                                   (repl-client-set-module! c '(gmtest-r3-slowset)))))
                   (perform-operation (sleep-operation 0.02))
                   (let* ((t0 (gm-monotonic-ns))
                          (pr (repl-client-ping c #:nonce 44))
                          (pms (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                     (test-assert "async module/set: concurrent rpc/ping ok" (ok? pr))
                     (test-equal "async module/set: concurrent rpc/ping nonce 44" 44
                                 (assq-ref (ok-value pr) 'nonce))
                     (test-assert "async module/set: ping not blocked by 250ms module load (< 150ms)"
                                  (< pms 150.0)))
                   (let ((sres (get-message set-done)))
                     (test-assert "async module/set: completes ok" (ok? sres))
                     (test-equal "async module/set: switched to gmtest-r3-slowset"
                                 '(gmtest-r3-slowset) (assq-ref (ok-value sres) 'module))))

                 (test-assert "PROBE-R3: active evals drained"
                              (wait-until (lambda () (null? (image-active-evals img))) 1000)))
               sock-path)

              ;; Raw disconnect cleanup cancels in-flight eval/file-region
              (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0)))
                (with-exception-handler
                  (lambda (ex)
                    (false-if-exception ((@ (guile) close-port) raw))
                    (raise-exception ex))
                  (lambda ()
                    (connect raw AF_UNIX sock-path)
                    (raw-send-all
                     raw
                     (ok-value (encode-rpc-frame
                                (make-rpc-request 1 'eval/file-region
                                                  `((path . ,sleep-file)
                                                    (start-line . 1)
                                                    (end-line . 3))))))
                    (test-assert "file-region disconnect: eval active"
                                 (wait-until (lambda () (= (length (image-active-evals img)) 1)) 1000))
                    ((@ (guile) close-port) raw)
                    (test-assert "file-region disconnect: active evals empty after close"
                                 (wait-until (lambda () (null? (image-active-evals img))) 1000)))
                  #:unwind? #t)))
            #:image img
            #:socket-path sock-path)
           (set! %load-path orig-load-path))
         #:unwind? #t)))))

;;; -------------------------------------------------------------------------
;;; Group 6: End-to-end upgraded `build/guixmacs --repl` subprocess tests
;;; -------------------------------------------------------------------------

(test-group "e2e-cli-repl-subprocess"
  ;; 6-unit. repl-sexp-incomplete? tracks |...| and #{...}# symbols & repl-parse-region-args (Finding #8)
  (let ((incomplete? (@@ (guixmacs repl cli) repl-sexp-incomplete?))
        (parse-region (@@ (guixmacs repl cli) repl-parse-region-args)))
    (test-assert "sexp-incomplete?: |(| is complete" (not (incomplete? "|(|")))
    (test-assert "sexp-incomplete?: |foo\\|(| is complete" (not (incomplete? "|foo\\|(|")))
    (test-assert "sexp-incomplete?: unclosed |foo is incomplete" (incomplete? "|foo"))
    (test-assert "sexp-incomplete?: multiline |a\\nb| is complete" (not (incomplete? "|a\nb|")))
    (test-assert "sexp-incomplete?: #\\| char literal is complete" (not (incomplete? "#\\|")))
    (test-assert "sexp-incomplete?: #{a(b}# is complete" (not (incomplete? "#{a(b}#")))
    (test-assert "sexp-incomplete?: unclosed #{a is incomplete" (incomplete? "#{a"))
    (test-equal "parse-region: unquoted path with spaces"
                '("/tmp/my dir/test file.scm" 2 3)
                (parse-region "/tmp/my dir/test file.scm 2 3"))
    (test-equal "parse-region: quoted path with spaces"
                '("/tmp/my dir/test file.scm" 2 3)
                (parse-region "\"/tmp/my dir/test file.scm\" 2 3"))
    (test-equal "parse-region: invalid range returns #f" #f (parse-region "foo.scm 5 2"))
    (test-equal "parse-region: missing line numbers returns #f" #f (parse-region "foo.scm")))

  (let* ((script-path (string-append %fibers-tmp-root "/repl-input.scm"))
         (space-dir (string-append %fibers-tmp-root "/dir with spaces"))
         (space-file (string-append space-dir "/my region file.scm"))
         (early-quit-script (string-append %fibers-tmp-root "/early-quit.scm"))
         (early-quit-flag (string-append %fibers-tmp-root "/early-quit-pwned.flag"))
         (input-text (string-append
                      "(use-modules (guixmacs kernel reactor))\n"
                      "(+ 20 22)\n"
                      ",d close-fd!\n"
                      ",a os-path->\n"
                      ",q\n")))
    (mkdir space-dir #o700)
    (write-text-file space-file "(define skip-me 0)\n(+ 100 23)\n(define skip-end 0)\n")
    (write-text-file script-path input-text)
    ;; Regular-file stdin with ,q on line 1 followed by >8 KiB + side-effecting form
    (write-text-file
     early-quit-script
     (string-append
      ",q\n"
      (format #f "(call-with-output-file ~s (lambda (p) (display \"ran\" p)))\n" early-quit-flag)
      (make-string 10000 #\;) "\n"))

    ;; 6a. Piped stdin
    (let* ((cmd (string-append "cat " (shell-quote script-path)
                               " | " (shell-quote %guixmacs-bin) " --repl"))
           (res (run-shell-capture cmd))
           (rc (car res))
           (out (cdr res)))
      (test-equal "piped --repl exit 0" 0 rc)
      (test-assert "piped --repl evals 42" (string-contains-sub? out "= 42"))
      (test-assert "piped --repl ,d close-fd!" (string-contains-sub? out "procedure close-fd!"))
      (test-assert "piped --repl ,a os-path->" (string-contains-sub? out "os-path->string")))

    ;; 6b. Redirected regular-file stdin (< file)
    (let* ((cmd (string-append (shell-quote %guixmacs-bin)
                               " --repl < " (shell-quote script-path)))
           (res (run-shell-capture cmd))
           (rc (car res))
           (out (cdr res)))
      (test-equal "file-redirected --repl exit 0" 0 rc)
      (test-assert "file-redirected --repl evals 42" (string-contains-sub? out "= 42"))
      (test-assert "file-redirected --repl ,d close-fd!"
                   (string-contains-sub? out "procedure close-fd!"))
      (test-assert "file-redirected --repl ,a os-path->"
                   (string-contains-sub? out "os-path->string")))

    ;; 6c. ,region on path with spaces (unquoted + quoted) via --repl (Finding #8)
    (let* ((reg-script (string-append %fibers-tmp-root "/region-spaces.scm")))
      (write-text-file
       reg-script
       (string-append
        ",region " space-file " 2 2\n"
        ",region " (format #f "~s" space-file) " 2 2\n"
        ",q\n"))
      (let* ((cmd (string-append (shell-quote %guixmacs-bin)
                                 " --repl < " (shell-quote reg-script)))
             (res (run-shell-capture cmd)))
        (test-equal ",region with spaces exit 0" 0 (car res))
        (test-assert ",region with spaces evals 123"
                     (string-contains-sub? (cdr res) "= 123"))))

    ;; 6d. Regular-file stdin stops immediately on ,q without evaluating trailing lines (Finding #8)
    (let* ((cmd (string-append (shell-quote %guixmacs-bin)
                               " --repl < " (shell-quote early-quit-script)))
           (res (run-shell-capture cmd)))
      (test-equal "regular-file ,q exit 0" 0 (car res))
      (test-assert "regular-file ,q did not run trailing form"
                   (not (file-exists? early-quit-flag))))

    ;; 6e. --repl --socket=PATH syntax accepted & malformed --socket= rejected (Finding #8)
    (let* ((repl-sock (string-append %fibers-tmp-root "/repl-eq.sock"))
           (cmd (string-append "printf '(+ 6 7)\\n,q\\n' | "
                               (shell-quote %guixmacs-bin)
                               " --repl --socket=" (shell-quote repl-sock)))
           (res (run-shell-capture cmd)))
      (test-equal "--repl --socket=PATH exit 0" 0 (car res))
      (test-assert "--repl --socket=PATH evals 13" (string-contains-sub? (cdr res) "= 13"))
      (test-assert "--repl --socket=PATH unlinks socket on exit" (not (file-exists? repl-sock))))
    (let* ((bad-d (run-shell-capture (string-append (shell-quote %guixmacs-bin)
                                                    " --daemon --socket= 2>&1")))
           (bad-c (run-shell-capture (string-append (shell-quote %guixmacs-bin)
                                                    " --connect --socket= 2>&1"))))
      (test-equal "malformed --daemon --socket= exits 2" 2 (car bad-d))
      (test-equal "malformed --connect --socket= exits 2" 2 (car bad-c)))))

;;; -------------------------------------------------------------------------
;;; Group 7: End-to-end `--daemon` + two `--connect` clients + SIGTERM
;;; -------------------------------------------------------------------------

(test-group "e2e-daemon-and-connect-subprocess"
  (let* ((sock-path (string-append %fibers-tmp-root "/e2e-daemon.sock"))
         (p-pair (pipe))
         (rport (car p-pair))
         (wport (cdr p-pair))
         (pid (primitive-fork)))
    (if (= pid 0)
        (begin
          (close-port rport)
          (dup2 (port->fdes wport) 1)
          (close-port wport)
          (execl %guixmacs-bin %guixmacs-bin "--daemon" (string-append "--socket=" sock-path))
          (primitive-exit 127))
        (begin
          (close-port wport)
          (let ((ready-line (read-line rport)))
            (test-assert "daemon prints ready line"
                         (and (string? ready-line)
                              (string-contains-sub? ready-line "guixmacs daemon listening")))
            (test-assert "daemon socket exists" (file-exists? sock-path))

            ;; Client 1 sets shared state in daemon image using --socket=PATH
            (let* ((c1-cmd (string-append
                            "printf '(define shared-daemon-val 777)\\n,q\\n' | "
                            (shell-quote %guixmacs-bin)
                            " --connect --socket=" (shell-quote sock-path)))
                   (c1-res (run-shell-capture c1-cmd)))
              (test-equal "connect client 1 (--socket=PATH) exit 0" 0 (car c1-res)))

            ;; Client 2 reads shared state using positional socket path + ,di
            (let* ((c2-cmd (string-append
                            "printf '(+ shared-daemon-val 23)\\n,di\\n,q\\n' | "
                            (shell-quote %guixmacs-bin)
                            " --connect " (shell-quote sock-path)))
                   (c2-res (run-shell-capture c2-cmd)))
              (test-equal "connect client 2 exit 0" 0 (car c2-res))
              (test-assert "client 2 sees shared state 800"
                           (string-contains-sub? (cdr c2-res) "= 800"))
              (test-assert "client 2 ,di describes live image"
                           (string-contains-sub? (cdr c2-res) "guixmacs")))

            ;; SIGTERM clean shutdown & socket unlink
            (kill pid SIGTERM)
            (let ((wp (waitpid pid)))
              (test-equal "daemon exits 0 on SIGTERM" 0 (status:exit-val (cdr wp))))
            (close-port rport)
            (test-assert "daemon unlinks socket on SIGTERM"
                         (not (file-exists? sock-path))))))))

;; -----------------------------------------------------------------------
;; Group 8: F-13 Dynamic (current-input-port) stdin reader (non-FD-0 pipe & string port)
;; -----------------------------------------------------------------------
(test-group "dynamic-current-input-port-stdin-reader"
  (run-fibers-test
   (lambda ()
     (let ((start-reader! (@@ (guixmacs repl cli) repl-start-stdin-reader!))
           (fd0-flags-before (false-if-exception (fcntl 0 F_GETFL))))
       ;; 1. Pipe port distinct from FD 0
       (let* ((pp (pipe))
              (rport (car pp))
              (wport (cdr pp))
              (line-chan (make-channel))
              (stop-cond (make-condition))
              (stop-box (make-atomic-box #f)))
         (with-exception-handler
           (lambda (ex)
             (false-if-exception (close-port rport))
             (false-if-exception (close-port wport))
             (raise-exception ex))
           (lambda ()
             (let ((restore!
                    (parameterize ((current-input-port rport))
                      (start-reader! line-chan stop-cond stop-box))))
               (display "alpha-f13\nbeta-f13\n" wport)
               (force-output wport)
               (close-port wport)
               (let ((m1 (get-message line-chan))
                     (m2 (get-message line-chan))
                     (m3 (get-message line-chan)))
                 (restore!)
                 (close-port rport)
                 (test-equal "F-13 pipe current-input-port line 1" '(line . "alpha-f13") m1)
                 (test-equal "F-13 pipe current-input-port line 2" '(line . "beta-f13") m2)
                 (test-equal "F-13 pipe current-input-port eof" 'eof m3)
                 (test-equal "F-13 pipe reader left FD 0 flags untouched"
                             fd0-flags-before (false-if-exception (fcntl 0 F_GETFL))))))
           #:unwind? #t))

       ;; 2. Non-file string port (fileno = #f)
       (let* ((sport (open-input-string "gamma-f13\n"))
              (line-chan (make-channel))
              (stop-cond (make-condition))
              (stop-box (make-atomic-box #f))
              (restore!
               (parameterize ((current-input-port sport))
                 (start-reader! line-chan stop-cond stop-box)))
              (m1 (get-message line-chan))
              (m2 (get-message line-chan)))
         (restore!)
         (close-port sport)
         (test-equal "F-13 string current-input-port line 1" '(line . "gamma-f13") m1)
         (test-equal "F-13 string current-input-port eof" 'eof m2)
         (test-equal "F-13 string port reader left FD 0 flags untouched"
                     fd0-flags-before (false-if-exception (fcntl 0 F_GETFL))))))))

;;; -------------------------------------------------------------------------
;;; Group 9: Extensible RPC method & notification registry
;;; -------------------------------------------------------------------------

(test-group "extensible-rpc-registry"
  (define (raises-assertion? thunk)
    (with-exception-handler
      (lambda (ex) (assertion-failure? ex))
      (lambda () (thunk) #f)
      #:unwind? #t))

  ;; 9.1 Pure registry semantics, isolation, ordering & INV-E2 contracts
  (let* ((empty-reg (make-rpc-registry))
         (def-reg (default-rpc-registry))
         (builtin-reg (make-builtin-rpc-registry))
         (copy-reg (copy-rpc-registry def-reg)))
    (test-assert "make-rpc-registry returns rpc-registry" (rpc-registry? empty-reg))
    (test-equal "empty registry has no methods" '() (registered-rpc-methods #:registry empty-reg))
    (test-equal "empty registry has no notifications" '() (registered-rpc-notifications #:registry empty-reg))
    (test-equal "empty registry has no capabilities" '() (rpc-registry-capabilities #:registry empty-reg))
    (test-assert "default registry has builtin methods"
                 (and (memq 'session/hello (registered-rpc-methods #:registry def-reg))
                      (memq 'rpc/ping (registered-rpc-methods #:registry def-reg))
                      (memq 'rpc/describe (registered-rpc-methods #:registry def-reg))
                      (memq 'eval/region (registered-rpc-methods #:registry def-reg))
                      #t))
    (test-assert "default registry has rpc/cancel notification"
                 (and (memq 'rpc/cancel (registered-rpc-notifications #:registry def-reg)) #t))
    (test-equal "make-builtin-rpc-registry matches default method set"
                (registered-rpc-methods #:registry def-reg)
                (registered-rpc-methods #:registry builtin-reg))
    (test-equal "copy-rpc-registry matches default method set"
                (registered-rpc-methods #:registry def-reg)
                (registered-rpc-methods #:registry copy-reg))

    ;; Isolation: mutating copy does not affect default
    (register-rpc-method! 'demo/only-copy (lambda (_ctx _params) (ok #t)) #:registry copy-reg)
    (test-assert "copy mutation visible in copy"
                 (and (lookup-rpc-method 'demo/only-copy #:registry copy-reg) #t))
    (test-assert "copy mutation does not leak to default"
                 (not (lookup-rpc-method 'demo/only-copy #:registry def-reg)))
    (test-assert "copy mutation does not leak to builtin"
                 (not (lookup-rpc-method 'demo/only-copy #:registry builtin-reg)))

    ;; Re-export parity between (guixmacs rpc) and (guixmacs repl)
    (test-assert "re-export parity register-rpc-method!"
                 (eq? (@ (guixmacs rpc) register-rpc-method!)
                      (@ (guixmacs repl) register-rpc-method!)))
    (test-assert "re-export parity rpc-error?"
                 (eq? (@ (guixmacs rpc) rpc-error?)
                      (@ (guixmacs repl) rpc-error?)))
    (test-assert "re-export parity rpc-registry?"
                 (eq? (@ (guixmacs rpc) rpc-registry?)
                      (@ (guixmacs repl) rpc-registry?)))

    ;; INV-E2 contract rejections
    (test-assert "reject non-registry in register-rpc-method!"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/a (lambda (_c _p) (ok 1)) #:registry 'not-a-reg))))
    (test-assert "reject non-registry in lookup-rpc-method"
                 (raises-assertion? (lambda () (lookup-rpc-method 'demo/a #:registry 42))))
    (test-assert "reject non-registry in copy-rpc-registry"
                 (raises-assertion? (lambda () (copy-rpc-registry #f))))
    (for-each
     (lambda (bad-name)
       (test-assert (format #f "reject invalid method name ~s" bad-name)
                    (raises-assertion?
                     (lambda ()
                       (register-rpc-method! bad-name (lambda (_c _p) (ok 1)) #:registry empty-reg)))))
     '(bad a/b/c "foo/bar" 123 foo/ /bar |foo bar/baz|))
    (test-assert "reject non-procedure handler"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/np 123 #:registry empty-reg))))
    (test-assert "reject 0-arg handler"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/a0 (lambda () (ok 1)) #:registry empty-reg))))
    (test-assert "reject 1-arg handler"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/a1 (lambda (a) (ok a)) #:registry empty-reg))))
    (test-assert "reject 3-arg handler"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/a3 (lambda (a b c) (ok a)) #:registry empty-reg))))
    (test-assert "reject invalid mode"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/m (lambda (_c _p) (ok 1))
                                                   #:registry empty-reg
                                                   #:mode 'bogus))))
    (test-assert "reject raw mode on public register-rpc-method!"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/raw (lambda (_c _p) (ok 1))
                                                   #:registry empty-reg
                                                   #:mode 'raw))))
    (test-assert "reject non-string doc"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/d (lambda (_c _p) (ok 1))
                                                   #:registry empty-reg
                                                   #:doc 99))))
    (test-assert "reject NUL in doc"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/dn (lambda (_c _p) (ok 1))
                                                   #:registry empty-reg
                                                   #:doc "bad\x00doc"))))
    (test-assert "reject invalid params spec"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/p (lambda (_c _p) (ok 1))
                                                   #:registry empty-reg
                                                   #:params '((123 #t "bad"))))))
    (test-assert "reject NUL in param doc"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/pd (lambda (_c _p) (ok 1))
                                                   #:registry empty-reg
                                                   #:params '((x #t "bad\x00"))))))
    (test-assert "reject wrong-arity enabled?"
                 (raises-assertion?
                  (lambda () (register-rpc-method! 'demo/e (lambda (_c _p) (ok 1))
                                                   #:registry empty-reg
                                                   #:enabled? (lambda () #t)))))
    (test-assert "reject wrong-arity notification handler"
                 (raises-assertion?
                  (lambda () (register-rpc-notification! 'demo/n (lambda (_c) #t)
                                                         #:registry empty-reg))))

    ;; Multi-arity case-lambda, lambda*, and rest-arg handlers accepted
    (let ((reg (make-rpc-registry)))
      (register-rpc-method! 'demo/case
                            (case-lambda
                              ((_c) (ok 'one))
                              ((_c _p) (ok 'two)))
                            #:registry reg)
      (register-rpc-method! 'demo/star
                            (lambda* (_c _p #:optional (extra 0)) (ok extra))
                            #:registry reg)
      (register-rpc-method! 'demo/rest
                            (lambda args (ok (length args)))
                            #:registry reg)
      (test-equal "lexicographical method order"
                  '(demo/case demo/rest demo/star)
                  (registered-rpc-methods #:registry reg))
      (test-equal "lexicographical capabilities order"
                  '(demo/case demo/rest demo/star)
                  (rpc-registry-capabilities #:registry reg))

      ;; Hot-reload replacement & unregister return values
      (let ((h1 (lambda (_c _p) (ok 'v1)))
            (h2 (lambda (_c _p) (ok 'v2))))
        (register-rpc-method! 'demo/hot h1 #:registry reg #:doc "v1")
        (test-equal "initial doc v1" "v1"
                    (rpc-method-entry-doc (lookup-rpc-method 'demo/hot #:registry reg)))
        (register-rpc-method! 'demo/hot h2 #:registry reg #:doc "v2")
        (test-equal "replaced doc v2" "v2"
                    (rpc-method-entry-doc (lookup-rpc-method 'demo/hot #:registry reg)))
        (test-equal "unregister method returns #t" #t (unregister-rpc-method! 'demo/hot #:registry reg))
        (test-equal "unregister missing method returns #f" #f (unregister-rpc-method! 'demo/hot #:registry reg)))

      ;; Notifications ordering, replacement, unregister
      (register-rpc-notification! 'demo/zb (lambda (_c _p) #t) #:registry reg)
      (register-rpc-notification! 'demo/za (lambda (_c _p) #t) #:registry reg)
      (test-equal "lexicographical notification order"
                  '(demo/za demo/zb)
                  (registered-rpc-notifications #:registry reg))
      (test-equal "unregister notification returns #t" #t
                  (unregister-rpc-notification! 'demo/za #:registry reg))
      (test-equal "unregister missing notification returns #f" #f
                  (unregister-rpc-notification! 'demo/za #:registry reg))

      ;; Wire-bounding of long doc / param doc in rpc-registry-describe
      (let* ((long-doc (make-string 3000 #\a))
             (long-pdoc (make-string 800 #\b)))
        (register-rpc-method! 'demo/long (lambda (_c _p) (ok #t))
                              #:registry reg
                              #:doc long-doc
                              #:params `((x #t ,long-pdoc)))
        (let* ((desc (rpc-registry-describe #:registry reg))
               (m-entry (find (lambda (m) (eq? (assq-ref m 'name) 'demo/long))
                              (assq-ref desc 'methods)))
               (ddoc (assq-ref m-entry 'doc))
               (pdoc (assq-ref (car (assq-ref m-entry 'params)) 'doc)))
          (test-assert "described method doc truncated <= 2048"
                       (and (string? ddoc) (<= (string-length ddoc) 2048)
                            (string-suffix? "..." ddoc)))
          (test-assert "described param doc truncated <= 512"
                       (and (string? pdoc) (<= (string-length pdoc) 512)
                            (string-suffix? "..." pdoc))))))

    ;; Custom describer for <rpc-registry>
    (let ((d (describe (make-live-image) def-reg)))
      (test-assert "describe <rpc-registry> returns description" (description? d))
      (test-equal "describe <rpc-registry> kind is rpc-registry" 'rpc-registry (description-kind d))))

  ;; 9.2 - 9.4 Live Fibers tests: dynamic registration, cancellation, notifications & isolation
  (run-fibers-test
   (lambda ()
     ;; 9.2 Live dynamic registration, capabilities, rpc/describe, hot-replace & unregister
     (let ((reg (make-builtin-rpc-registry))
           (sock (string-append %fibers-tmp-root "/reg-live.sock")))
       (call-with-repl-server
        (lambda (srv)
          (test-assert "repl-server-registry returns configured registry"
                       (eq? reg (repl-server-registry srv)))
          (register-rpc-method!
           'demo/add
           (lambda (_ctx params)
             (let ((a (assq-ref params 'a))
                   (b (assq-ref params 'b)))
               (if (and (integer? a) (integer? b))
                   (ok `((sum . ,(+ a b))))
                   (err (make-rpc-error RPC_ERR_INVALID_PARAMS "need integers a and b")))))
           #:registry reg
           #:mode 'async
           #:doc "Add two integers."
           #:params '((a #t "First operand")
                      (b #t "Second operand")))
          (register-rpc-method!
           'demo/version
           (lambda (_ctx _params) (ok '((v . 1))))
           #:registry reg
           #:mode 'sync
           #:doc "Return demo API version.")

          (call-with-repl-client
           (lambda (c)
             (let* ((info (repl-client-server-info c))
                    (caps (assq-ref info 'capabilities)))
               (test-assert "hello capabilities include demo/add"
                            (and (memq 'demo/add caps) #t))
               (test-assert "hello capabilities include demo/version"
                            (and (memq 'demo/version caps) #t))
               (test-assert "hello capabilities include rpc/describe"
                            (and (memq 'rpc/describe caps) #t)))
             (let ((dres (repl-client-rpc-describe c)))
               (test-assert "rpc/describe returns ok" (ok? dres))
               (let* ((methods (assq-ref (ok-value dres) 'methods))
                      (notifs (assq-ref (ok-value dres) 'notifications))
                      (add-m (find (lambda (m) (eq? (assq-ref m 'name) 'demo/add)) methods))
                      (ver-m (find (lambda (m) (eq? (assq-ref m 'name) 'demo/version)) methods)))
                 (test-assert "rpc/describe lists demo/add" (and add-m #t))
                 (test-equal "demo/add mode is async" 'async (assq-ref add-m 'mode))
                 (test-equal "demo/add doc preserved" "Add two integers." (assq-ref add-m 'doc))
                 (test-equal "demo/add has 2 params" 2 (length (assq-ref add-m 'params)))
                 (test-assert "rpc/describe lists demo/version" (and ver-m #t))
                 (test-equal "demo/version mode is sync" 'sync (assq-ref ver-m 'mode))
                 (test-assert "rpc/describe lists rpc/cancel notification"
                              (and (find (lambda (n) (eq? (assq-ref n 'name) 'rpc/cancel)) notifs) #t))))

             (let ((r1 (repl-client-request c 'demo/add '((a . 17) (b . 25)))))
               (test-assert "demo/add v1 ok" (ok? r1))
               (test-equal "demo/add v1 sum 42" 42 (assq-ref (ok-value r1) 'sum)))
             (let ((rv (repl-client-request c 'demo/version '())))
               (test-assert "demo/version ok" (ok? rv))
               (test-equal "demo/version is 1" 1 (assq-ref (ok-value rv) 'v)))

             ;; Hot-replace while running
             (register-rpc-method!
              'demo/add
              (lambda (_ctx params)
                (ok `((sum . ,(+ (assq-ref params 'a) (assq-ref params 'b) 100)))))
              #:registry reg
              #:mode 'async)
             (let ((r2 (repl-client-request c 'demo/add '((a . 17) (b . 25)))))
               (test-assert "demo/add v2 ok after hot-replace" (ok? r2))
               (test-equal "demo/add v2 sum 142" 142 (assq-ref (ok-value r2) 'sum)))

             ;; Unregister while running
             (unregister-rpc-method! 'demo/add #:registry reg)
             (let ((r3 (repl-client-request c 'demo/add '((a . 1) (b . 2)))))
               (test-assert "unregistered demo/add returns err" (err? r3))
               (test-equal "unregistered demo/add code -32601"
                           RPC_ERR_METHOD_NOT_FOUND
                           (rpc-error-code (err-error r3)))))
           sock))
        #:socket-path sock
        #:registry reg))

     ;; allow-shutdown? #f omits rpc/shutdown from capabilities & rpc/describe and rejects calls
     (let ((reg (make-builtin-rpc-registry))
           (sock (string-append %fibers-tmp-root "/reg-noshut.sock")))
       (call-with-repl-server
        (lambda (_srv)
          (call-with-repl-client
           (lambda (c)
             (let ((caps (assq-ref (repl-client-server-info c) 'capabilities))
                   (desc (ok-value (repl-client-rpc-describe c))))
               (test-assert "allow-shutdown? #f omits rpc/shutdown from hello capabilities"
                            (not (memq 'rpc/shutdown caps)))
               (test-assert "allow-shutdown? #f omits rpc/shutdown from rpc/describe"
                            (not (find (lambda (m) (eq? (assq-ref m 'name) 'rpc/shutdown))
                                       (assq-ref desc 'methods))))
               (let ((sres (repl-client-shutdown! c)))
                 (test-assert "rpc/shutdown rejected when disabled" (err? sres))
                 (test-equal "disabled rpc/shutdown code -32601"
                             RPC_ERR_METHOD_NOT_FOUND
                             (rpc-error-code (err-error sres)))
                 (test-equal "disabled rpc/shutdown message"
                             "rpc/shutdown disabled"
                             (rpc-error-message (err-error sres))))))
           sock))
        #:socket-path sock
        #:allow-shutdown? #f
        #:registry reg))

     ;; 9.3 Universal rpc/cancel, disconnect cleanup & push notifications
     (let ((reg (make-builtin-rpc-registry))
           (sock (string-append %fibers-tmp-root "/reg-cancel-notify.sock"))
           (started-cancel-cond (make-condition))
           (cancel-observed-box (make-atomic-box #f))
           (started-disc-cond (make-condition))
           (disc-done-cond (make-condition))
           (disc-closed-box (make-atomic-box #f))
           (client-notif-cond (make-condition))
           (client-notif-box (make-atomic-box #f)))
       (register-rpc-method!
        'demo/wait-cancel
        (lambda (ctx _params)
          (signal-condition! started-cancel-cond)
          (let ((ev (perform-operation
                     (choice-operation
                      (wrap-operation (rpc-context-cancel-operation ctx) (lambda () 'cancelled))
                      (wrap-operation (sleep-operation 60) (lambda () 'timeout))))))
            (if (eq? ev 'cancelled)
                (begin
                  (atomic-box-set! cancel-observed-box (rpc-context-cancelled? ctx))
                  (err (make-rpc-error RPC_ERR_CANCELLED "custom handler cancelled")))
                (ok '((status . timeout))))))
        #:registry reg
        #:mode 'async)

       (register-rpc-method!
        'demo/wait-disconnect
        (lambda (ctx _params)
          (signal-condition! started-disc-cond)
          (let ((ev (perform-operation
                     (choice-operation
                      (wrap-operation (rpc-context-closed-operation ctx) (lambda () 'closed))
                      (wrap-operation (sleep-operation 60) (lambda () 'timeout))))))
            (atomic-box-set! disc-closed-box (and (eq? ev 'closed) (rpc-context-closed? ctx)))
            (signal-condition! disc-done-cond)
            (ok `((ev . ,ev)))))
        #:registry reg
        #:mode 'async)

       (register-rpc-method!
        'demo/progress-work
        (lambda (ctx _params)
          (rpc-context-notify! ctx 'demo/progress '((pct . 50)))
          (rpc-context-notify! ctx 'demo/progress '((pct . 100)))
          (ok '((done . #t))))
        #:registry reg
        #:mode 'async)

       (register-rpc-notification!
        'demo/client-event
        (lambda (_ctx params)
          (atomic-box-set! client-notif-box params)
          (signal-condition! client-notif-cond))
        #:registry reg
        #:mode 'async)

       (call-with-repl-server
        (lambda (_srv)
          ;; 9.3a Universal rpc/cancel on custom async handler
          (call-with-repl-client
           (lambda (c)
             (let ((cancel-cond (make-condition))
                   (t0 #f))
               (spawn-fiber
                (lambda ()
                  (perform-operation (wait-operation started-cancel-cond))
                  (set! t0 (gm-monotonic-ns))
                  (signal-condition! cancel-cond)))
               (let* ((res (repl-client-request c 'demo/wait-cancel '()
                                                #:cancel-operation (wait-operation cancel-cond)))
                      (dt-ms (if t0 (/ (- (gm-monotonic-ns) t0) 1000000.0) 9999.0)))
                 (test-assert "custom async handler cancelled returns err" (err? res))
                 (test-equal "custom async cancel code 1301"
                             RPC_ERR_CANCELLED
                             (rpc-error-code (err-error res)))
                 (test-assert "rpc-context-cancelled? was #t"
                              (atomic-box-ref cancel-observed-box))
                 (test-assert "custom async cancel completed quickly (<500ms)"
                              (< dt-ms 500.0)))))
           sock)

          ;; 9.3b Disconnect cleanup on custom async handler
          (let ((c-res (repl-connect sock)))
            (test-assert "disconnect test client connected" (ok? c-res))
            (let ((c (ok-value c-res)))
              (spawn-fiber (lambda () (repl-client-request c 'demo/wait-disconnect '())))
              (perform-operation (wait-operation started-disc-cond))
              (repl-client-close! c)
              (let ((ev (perform-operation
                         (choice-operation
                          (wrap-operation (wait-operation disc-done-cond) (lambda () 'done))
                          (wrap-operation (sleep-operation 1.0) (lambda () 'timeout))))))
                (test-equal "handler woke on client disconnect" 'done ev)
                (test-assert "rpc-context-closed? became #t"
                             (atomic-box-ref disc-closed-box)))))

          ;; 9.3c Push notifications (server -> client #:on-notification) & client -> server notification
          (let ((received '()))
            (call-with-repl-client
             (lambda (c)
               (let ((res (repl-client-request c 'demo/progress-work '())))
                 (test-assert "demo/progress-work ok" (ok? res))
                 (test-equal "demo/progress-work reply" #t (assq-ref (ok-value res) 'done))
                 (test-equal "on-notification received both progress events before reply"
                             '((demo/progress . ((pct . 50)))
                               (demo/progress . ((pct . 100))))
                             (reverse received)))
               (let ((nres (repl-client-notify! c 'demo/client-event '((tag . hi)))))
                 (test-assert "client notify ok" (ok? nres))
                 (let ((ev (perform-operation
                            (choice-operation
                             (wrap-operation (wait-operation client-notif-cond) (lambda () 'got))
                             (wrap-operation (sleep-operation 1.0) (lambda () 'timeout))))))
                   (test-equal "server received custom client notification" 'got ev)
                   (test-equal "custom notification payload preserved"
                               '((tag . hi))
                               (atomic-box-ref client-notif-box)))))
             sock
             #:on-notification
             (lambda (method params)
               (set! received (cons (cons method params) received))))))
        #:socket-path sock
        #:registry reg))

     ;; 9.4 Adversarial & error isolation, max-inflight-requests & minimal server
     (let ((reg (make-builtin-rpc-registry))
           (sock (string-append %fibers-tmp-root "/reg-adv.sock"))
           (gate-cond (make-condition))
           (entered-chan (make-channel)))
       (register-rpc-method!
        'demo/throw-async
        (lambda (_ctx _params) (error "boom-async"))
        #:registry reg
        #:mode 'async)
       (register-rpc-method!
        'demo/throw-sync
        (lambda (_ctx _params) (error "boom-sync"))
        #:registry reg
        #:mode 'sync)
       (register-rpc-method!
        'demo/bad-return
        (lambda (_ctx _params) 42)
        #:registry reg
        #:mode 'sync)
       (register-rpc-method!
        'demo/custom-err
        (lambda (_ctx _params)
          (err (make-rpc-error 2999 "custom" #:data '((k . 1)))))
        #:registry reg
        #:mode 'sync)
       (register-rpc-method!
        'demo/cyclic-ok
        (lambda (_ctx _params)
          (let ((p (list 1)))
            (set-cdr! p p)
            (ok p)))
        #:registry reg
        #:mode 'sync)
       (register-rpc-notification!
        'demo/throw-notif
        (lambda (_ctx _params) (error "boom-notif"))
        #:registry reg
        #:mode 'sync)
       (register-rpc-method!
        'demo/hold
        (lambda (_ctx params)
          (when (assq-ref params 'hold?)
            (put-message entered-chan 'in)
            (perform-operation (wait-operation gate-cond)))
          (ok '((released . #t))))
        #:registry reg
        #:mode 'async)

       ;; Invalid server/client kwargs raise &assertion-failure
       (test-assert "start-repl-server rejects non-registry"
                    (raises-assertion?
                     (lambda () (start-repl-server #:socket-path sock #:registry 'bad))))
       (test-assert "start-repl-server rejects max-inflight-requests 0"
                    (raises-assertion?
                     (lambda () (start-repl-server #:socket-path sock #:max-inflight-requests 0))))
       (test-assert "start-repl-server rejects negative max-inflight-requests"
                    (raises-assertion?
                     (lambda () (start-repl-server #:socket-path sock #:max-inflight-requests -2))))
       (test-assert "repl-connect rejects non-proc on-notification"
                    (raises-assertion?
                     (lambda () (repl-connect sock #:on-notification 42))))

       (call-with-repl-server
        (lambda (_srv)
          (call-with-repl-client
           (lambda (c)
             ;; Uncaught async exception -> -32603, session stays alive
             (let ((r (repl-client-request c 'demo/throw-async '())))
               (test-assert "throw-async returns err" (err? r))
               (test-equal "throw-async code -32603" RPC_ERR_INTERNAL (rpc-error-code (err-error r))))
             ;; Uncaught sync exception -> -32603, session stays alive
             (let ((r (repl-client-request c 'demo/throw-sync '())))
               (test-assert "throw-sync returns err" (err? r))
               (test-equal "throw-sync code -32603" RPC_ERR_INTERNAL (rpc-error-code (err-error r))))
             ;; Non-<result> return -> -32603
             (let ((r (repl-client-request c 'demo/bad-return '())))
               (test-assert "non-result return gives err" (err? r))
               (test-equal "non-result code -32603" RPC_ERR_INTERNAL (rpc-error-code (err-error r))))
             ;; Custom rpc-error preserves code, message, data
             (let ((r (repl-client-request c 'demo/custom-err '())))
               (test-assert "custom-err gives err" (err? r))
               (test-equal "custom-err code 2999" 2999 (rpc-error-code (err-error r)))
               (test-equal "custom-err message" "custom" (rpc-error-message (err-error r)))
               (test-equal "custom-err data" '((k . 1)) (rpc-error-data (err-error r))))
             ;; Cyclic unserializable ok falls back cleanly to -32603
             (let ((r (repl-client-request c 'demo/cyclic-ok '())))
               (test-assert "cyclic-ok gives err" (err? r))
               (test-equal "cyclic-ok code -32603" RPC_ERR_INTERNAL (rpc-error-code (err-error r))))
             ;; Throwing notification handler does not tear down session
             (test-assert "send throw-notif ok" (ok? (repl-client-notify! c 'demo/throw-notif '())))
             (let ((p (repl-client-ping c #:nonce 99)))
               (test-assert "session survives all handler errors" (ok? p))
               (test-equal "ping after errors echoes 99" 99 (assq-ref (ok-value p) 'nonce)))

             ;; max-inflight-requests 2 rejects 3rd concurrent async request with 1401
             (let ((r1-ch (make-channel))
                   (r2-ch (make-channel)))
               (spawn-fiber (lambda () (put-message r1-ch (repl-client-request c 'demo/hold '((hold? . #t))))))
               (spawn-fiber (lambda () (put-message r2-ch (repl-client-request c 'demo/hold '((hold? . #t))))))
               (get-message entered-chan)
               (get-message entered-chan)
               (let ((r3 (repl-client-request c 'demo/hold '((hold? . #t)))))
                 (test-assert "3rd concurrent async request rejected" (err? r3))
                 (test-equal "overloaded code 1401"
                             RPC_ERR_OVERLOADED
                             (rpc-error-code (err-error r3)))
                 (test-equal "overloaded reason max-inflight-requests"
                             'max-inflight-requests
                             (assq-ref (rpc-error-data (err-error r3)) 'reason)))
               (signal-condition! gate-cond)
               (test-assert "held request 1 succeeded after release" (ok? (get-message r1-ch)))
               (test-assert "held request 2 succeeded after release" (ok? (get-message r2-ch)))
               (test-assert "recovers after inflight drain" (ok? (repl-client-request c 'demo/hold '((hold? . #f)))))))
           sock))
        #:socket-path sock
        #:registry reg
        #:max-inflight-requests 2))

     ;; Isolated minimal server (only core + demo/only, no eval/region)
     (let ((min-reg (make-rpc-registry))
           (sock (string-append %fibers-tmp-root "/reg-minimal.sock")))
       (register-core-rpc-handlers! min-reg)
       (register-rpc-method! 'demo/only (lambda (_ctx _params) (ok '((only . #t)))) #:registry min-reg)
       (call-with-repl-server
        (lambda (_srv)
          (call-with-repl-client
           (lambda (c)
             (let ((r1 (repl-client-request c 'demo/only '()))
                   (r2 (repl-client-eval-region c "(+ 1 2)")))
               (test-assert "minimal server serves demo/only" (ok? r1))
               (test-equal "minimal server demo/only value" #t (assq-ref (ok-value r1) 'only))
               (test-assert "minimal server rejects eval/region" (err? r2))
               (test-equal "minimal server eval/region code -32601"
                           RPC_ERR_METHOD_NOT_FOUND
                           (rpc-error-code (err-error r2)))))
           sock))
        #:socket-path sock
        #:registry min-reg)))))

;;; -------------------------------------------------------------------------
;;; Group 10: Ordered eval lanes, whole-unit compilation & RLIMIT_RTTIME guard
;;; -------------------------------------------------------------------------

(test-group "ordered-eval-lanes-compile-units-and-rttime"
  (run-fibers-test
   (lambda ()
     (define (wait-until pred max-ms)
       (let ((deadline (+ (gm-monotonic-ns) (* max-ms 1000000))))
         (let loop ()
           (if (pred)
               #t
               (if (>= (gm-monotonic-ns) deadline)
                   #f
                   (begin
                     (perform-operation (sleep-operation 0.01))
                     (loop)))))))

     (define (read-msg raw dec)
       (let ((f (raw-read-one-frame raw dec)))
         (and (ok? f)
              (bytevector? (ok-value f))
              (let ((m (decode-rpc-message (ok-value f))))
                (and (ok? m) (ok-value m))))))

     (define (eval-val-repr res)
       (and (ok? res)
            (assq-ref (car (assq-ref (ok-value res) 'values)) 'repr)))

     ;; 10.1 Pipelined causal FIFO ordering (define -> use chain) under max-active-evals = 1
     (let ((sock (string-append %fibers-tmp-root "/lane-causal.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock)
                ;; Pipeline slow define + dependent defines + 10-step chain in a single write
                (let* ((frames
                        (append
                         (list
                          (ok-value (encode-rpc-frame
                                     (make-rpc-request 1 'eval/region
                                                       '((code . "(use-modules (fibers)) (sleep 0.05) (define causal-x 10)")))))
                          (ok-value (encode-rpc-frame
                                     (make-rpc-request 2 'eval/region
                                                       '((code . "(define causal-y (+ causal-x 5))")))))
                          (ok-value (encode-rpc-frame
                                     (make-rpc-request 3 'eval/region
                                                       '((code . "(define causal-acc (+ causal-y 27)) causal-acc"))))))
                         (let lp ((k 4) (acc '()))
                           (if (> k 13)
                               (reverse acc)
                               (lp (+ k 1)
                                   (cons (ok-value (encode-rpc-frame
                                                    (make-rpc-request
                                                     k 'eval/region
                                                     '((code . "(set! causal-acc (+ causal-acc 1)) causal-acc")))))
                                         acc)))))))
                  (raw-send-all raw (apply bv-concat frames))
                  (let ((replies
                         (let lp ((k 0) (acc '()))
                           (if (>= k 13)
                               (reverse acc)
                               (lp (+ k 1) (cons (read-msg raw dec) acc))))))
                    (test-equal "causal chain: all 13 replies ok in strict FIFO id order"
                                '(1 2 3 4 5 6 7 8 9 10 11 12 13)
                                (map (lambda (m) (and (eq? (car m) 'response-ok) (assq-ref (cdr m) 'id)))
                                     replies))
                    (let* ((r3 (list-ref replies 2))
                           (r13 (list-ref replies 12))
                           (v3 (assq-ref (car (assq-ref (assq-ref (cdr r3) 'result) 'values)) 'repr))
                           (v13 (assq-ref (car (assq-ref (assq-ref (cdr r13) 'result) 'values)) 'repr)))
                      (test-equal "causal chain: step 3 value is 42" "42" v3)
                      (test-equal "causal chain: step 13 value is 52" "52" v13))))

                ;; 10.2 Pipelined module/set -> eval/region define -> eval/region read
                (raw-send-all
                 raw
                 (bv-concat
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 20 'module/set '((module . (gm-pipe-mod))))))
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 21 'eval/region '((code . "(define pm-v 19)")))))
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 22 'eval/region '((code . "(+ pm-v 23)")))))))
                (let ((m20 (read-msg raw dec))
                      (m21 (read-msg raw dec))
                      (m22 (read-msg raw dec)))
                  (test-equal "pipelined module/set id 20 ok" 'response-ok (car m20))
                  (test-equal "pipelined module/set target"
                              '(gm-pipe-mod) (assq-ref (assq-ref (cdr m20) 'result) 'module))
                  (test-equal "pipelined eval define id 21 ok" 'response-ok (car m21))
                  (test-equal "pipelined eval read id 22 ok" 'response-ok (car m22))
                  (test-equal "pipelined eval read value 42" "42"
                              (assq-ref (car (assq-ref (assq-ref (cdr m22) 'result) 'values)) 'repr))
                  (test-equal "pipelined eval ran in (gm-pipe-mod)" '(gm-pipe-mod)
                              (assq-ref (assq-ref (cdr m22) 'result) 'module)))
                ((@ (guile) close-port) raw))
              #:unwind? #t)))
        #:image img
        #:socket-path sock
        #:max-active-evals 1))

     ;; 10.3 Pipelined file/load -> eval/region and module/reload -> eval/region + whole-unit warnings
     (let* ((sock (string-append %fibers-tmp-root "/lane-file-reload.sock"))
            (img (make-live-image))
            (mod-dir (string-append %fibers-tmp-root "/lane-mods"))
            (load-file (string-append mod-dir "/lane-load.scm"))
            (mod-file (string-append mod-dir "/gmtest-lane-rel.scm"))
            (orig-load-path %load-path))
       (mkdir mod-dir #o700)
       (write-text-file
        load-file
        "(use-modules (fibers))\n(sleep 0.04)\n(define (fl-top) (fl-bot))\n(define (fl-bot) 314)\n(fl-top)\n")
       (write-text-file
        mod-file
        "(define-module (gmtest-lane-rel) #:export (lr-a lr-b))\n(define (lr-a) (lr-b))\n(define (lr-b) 'v1)\n")
       (set! %load-path (cons mod-dir %load-path))
       (with-exception-handler
         (lambda (ex)
           (set! %load-path orig-load-path)
           (raise-exception ex))
         (lambda ()
           (call-with-repl-server
            (lambda (_srv)
              ;; Raw pipelining: file/load into (gm-fl-mod) -> eval/region reading (fl-top)
              (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                    (dec (make-frame-decoder)))
                (with-exception-handler
                  (lambda (ex)
                    (false-if-exception ((@ (guile) close-port) raw))
                    (raise-exception ex))
                  (lambda ()
                    (connect raw AF_UNIX sock)
                    (raw-send-all
                     raw
                     (bv-concat
                      (ok-value (encode-rpc-frame
                                 (make-rpc-request 1 'file/load
                                                   `((path . ,load-file)
                                                     (module . (gm-fl-mod))))))
                      (ok-value (encode-rpc-frame
                                 (make-rpc-request 2 'eval/region
                                                   '((code . "(+ (fl-top) 1)")
                                                     (module . (gm-fl-mod))))))))
                    (let ((m1 (read-msg raw dec))
                          (m2 (read-msg raw dec)))
                      (test-equal "pipelined file/load id 1 ok" 'response-ok (car m1))
                      (test-equal "file/load forward ref zero warnings" ""
                                  (assq-ref (assq-ref (cdr m1) 'result) 'warnings))
                      (test-equal "pipelined eval after file/load id 2 ok" 'response-ok (car m2))
                      (test-equal "pipelined eval after file/load = 315" "315"
                                  (assq-ref (car (assq-ref (assq-ref (cdr m2) 'result) 'values)) 'repr)))

                    ;; Initial load of module, update with slow reload + new forward ref, then pipeline reload -> eval
                    (raw-send-all
                     raw
                     (ok-value (encode-rpc-frame
                                (make-rpc-request 3 'eval/region
                                                  '((code . "(use-modules (gmtest-lane-rel)) (lr-a)"))))))
                    (let ((m3 (read-msg raw dec)))
                      (test-equal "initial lr-a ok" 'response-ok (car m3)))
                    (write-text-file
                     mod-file
                     "(define-module (gmtest-lane-rel) #:export (lr-a lr-b lr-c))\n(use-modules (fibers))\n(sleep 0.04)\n(define (lr-a) (list (lr-b) (lr-c)))\n(define (lr-b) 'v2)\n(define (lr-c) 'fwd-ok)\n")
                    (raw-send-all
                     raw
                     (bv-concat
                      (ok-value (encode-rpc-frame
                                 (make-rpc-request 4 'module/reload '((module . (gmtest-lane-rel))))))
                      (ok-value (encode-rpc-frame
                                 (make-rpc-request 5 'eval/region '((code . "(lr-a)")))))))
                    (let ((m4 (read-msg raw dec))
                          (m5 (read-msg raw dec)))
                      (test-equal "pipelined module/reload id 4 ok" 'response-ok (car m4))
                      (test-equal "module/reload forward ref zero warnings" ""
                                  (assq-ref (assq-ref (cdr m4) 'result) 'warnings))
                      (test-equal "pipelined eval after module/reload id 5 ok" 'response-ok (car m5))
                      (test-equal "pipelined eval after module/reload sees (v2 fwd-ok)" "(v2 fwd-ok)"
                                  (assq-ref (car (assq-ref (assq-ref (cdr m5) 'result) 'values)) 'repr)))
                    ((@ (guile) close-port) raw))
                  #:unwind? #t))

              ;; Client-wrapper whole-unit? and optimization-level checks
              (call-with-repl-client
               (lambda (c)
                 (let ((rw (repl-client-eval-region
                            c "(define (r-a) (r-b))\n(define (r-b) 88)\n(r-a)\n"
                            #:whole-unit? #t
                            #:optimization-level 0)))
                   (test-assert "eval/region #:whole-unit? #t ok" (ok? rw))
                   (test-equal "eval/region #:whole-unit? #t value 88" "88" (eval-val-repr rw))
                   (test-equal "eval/region #:whole-unit? #t zero warnings" ""
                               (assq-ref (ok-value rw) 'warnings)))
                 (for-each
                  (lambda (bad-opt)
                    (let ((r (repl-client-request c 'eval/region
                                                  `((code . "1") (optimization-level . ,bad-opt)))))
                      (test-assert (format #f "rejects bad optimization-level ~s" bad-opt) (err? r))
                      (test-equal (format #f "bad optimization-level ~s code -32602" bad-opt)
                                  RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error r)))))
                  '(4 -1 "0"))
                 (let ((r (repl-client-request c 'eval/region '((code . "1") (whole-unit? . 123)))))
                   (test-assert "rejects non-boolean whole-unit?" (err? r))
                   (test-equal "non-boolean whole-unit? code -32602"
                               RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error r)))))
               sock))
            #:image img
            #:socket-path sock)
           (set! %load-path orig-load-path))
         #:unwind? #t))

     ;; 10.4 - 10.6 Non-eval concurrency, opt-in concurrent?/custom lanes, queued cancel, error recovery & disconnect
     (let ((sock (string-append %fibers-tmp-root "/lane-conc-cancel.sock"))
           (img (make-live-image)))
       (call-with-repl-server
        (lambda (_srv)
          (call-with-repl-client
           (lambda (c)
             ;; Start a blocking eval on default lane
             (let ((c1-cond (make-condition))
                   (r1-ch (make-channel))
                   (r2-ch (make-channel))
                   (r3-ch (make-channel))
                   (c2-cond (make-condition)))
               (spawn-fiber
                (lambda ()
                  (put-message r1-ch
                               (repl-client-eval-region
                                c "(use-modules (fibers)) (sleep 60)"
                                #:cancel-operation (wait-operation c1-cond)))))
               (test-assert "blocking default-lane eval active"
                            (wait-until (lambda () (= (length (image-active-evals img)) 1)) 2000))

               ;; Non-eval RPCs stay fully concurrent (< 150ms)
               (let ((t0 (gm-monotonic-ns)))
                 (test-assert "rpc/ping concurrent with blocked lane" (ok? (repl-client-ping c #:nonce 7)))
                 (test-assert "eval/list concurrent with blocked lane" (ok? (repl-client-eval-list c)))
                 (test-assert "rpc/describe concurrent with blocked lane" (ok? (repl-client-rpc-describe c)))
                 (test-assert "inspect/describe concurrent with blocked lane"
                              (ok? (repl-client-describe c #:target 'image)))
                 (let ((ms (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                   (test-assert "all non-eval RPCs completed < 150ms" (< ms 150.0))))

               ;; Opt-in #:concurrent? #t and separate #:lane 'tooling bypass blocked 'default lane
               (let* ((t0 (gm-monotonic-ns))
                      (rc (repl-client-eval-region c "(+ 10 32)" #:concurrent? #t))
                      (rt (repl-client-eval-region c "(+ 1 2)" #:lane 'tooling))
                      (ms (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                 (test-equal "concurrent? #t bypasses blocked default lane" "42" (eval-val-repr rc))
                 (test-equal "separate lane 'tooling bypasses blocked default lane" "3" (eval-val-repr rt))
                 (test-assert "bypass requests completed < 150ms" (< ms 150.0)))

               ;; Two pipelined requests on the same custom lane 'tooling serialize strictly FIFO
               (let ((t-ch1 (make-channel))
                     (t-ch2 (make-channel)))
                 (spawn-fiber
                  (lambda ()
                    (put-message t-ch1
                                 (repl-client-eval-region
                                  c "(use-modules (fibers)) (sleep 0.04) (define lt-val 7)"
                                  #:lane 'tooling))))
                 (perform-operation (sleep-operation 0.01))
                 (spawn-fiber
                  (lambda ()
                    (put-message t-ch2
                                 (repl-client-eval-region c "(+ lt-val 3)" #:lane 'tooling))))
                 (test-assert "tooling lane step 1 ok" (ok? (get-message t-ch1)))
                 (test-equal "tooling lane step 2 sees lt-val=7 -> 10" "10" (eval-val-repr (get-message t-ch2))))

               ;; Validation errors for concurrent? / lane
               (for-each
                (lambda (bad-params)
                  (let ((r (repl-client-request c 'eval/region bad-params)))
                    (test-assert (format #f "rejects bad lane opts ~s" bad-params) (err? r))
                    (test-equal (format #f "bad lane opts ~s code -32602" bad-params)
                                RPC_ERR_INVALID_PARAMS (rpc-error-code (err-error r)))))
                `(((code . "1") (concurrent? . yes))
                  ((code . "1") (lane . ""))
                  ((code . "1") (lane . "bad\x00lane"))
                  ((code . "1") (lane . ,(make-string 129 #\a)))
                  ((code . "1") (lane . 42))
                  ((code . "1") (concurrent? . #t) (lane . tooling))))

               ;; Queued #2 cancelled immediately (< 150ms) without disturbing running #1; #3 proceeds after #1 cancels
               (spawn-fiber
                (lambda ()
                  (put-message r2-ch
                               (repl-client-eval-region
                                c "(+ 1 2)"
                                #:cancel-operation (wait-operation c2-cond)))))
               (spawn-fiber
                (lambda ()
                  (put-message r3-ch
                               (repl-client-eval-region c "(+ 20 22)"))))
               (perform-operation (sleep-operation 0.02))
               (let ((t0 (gm-monotonic-ns)))
                 (signal-condition! c2-cond)
                 (let* ((res2 (get-message r2-ch))
                        (ms2 (/ (- (gm-monotonic-ns) t0) 1000000.0)))
                   (test-assert "queued #2 cancelled returns err" (err? res2))
                   (test-equal "queued #2 cancel code 1301" RPC_ERR_CANCELLED
                               (rpc-error-code (err-error res2)))
                   (test-equal "queued #2 cancel data queued? #t" #t
                               (assq-ref (rpc-error-data (err-error res2)) 'queued?))
                   (test-assert "queued #2 cancelled < 150ms" (< ms2 150.0))))
               (test-equal "running #1 still active after cancelling queued #2"
                           1 (length (image-active-evals img)))
               (signal-condition! c1-cond)
               (let ((res1 (get-message r1-ch))
                     (res3 (get-message r3-ch)))
                 (test-assert "running #1 cancelled ok" (err? res1))
                 (test-equal "running #1 cancel code 1301" RPC_ERR_CANCELLED
                             (rpc-error-code (err-error res1)))
                 (test-equal "queued #3 ran after #1 cancelled -> 42" "42" (eval-val-repr res3))))

             ;; Runtime error on #1 does not stall queued #2
             (let ((e1-ch (make-channel))
                   (e2-ch (make-channel)))
               (spawn-fiber
                (lambda ()
                  (put-message e1-ch
                               (repl-client-eval-region c "(use-modules (fibers)) (sleep 0.02) (error \"lane-boom\")"))))
               (perform-operation (sleep-operation 0.005))
               (spawn-fiber
                (lambda ()
                  (put-message e2-ch
                               (repl-client-eval-region c "(+ 90 9)"))))
               (let ((er1 (get-message e1-ch))
                     (er2 (get-message e2-ch)))
                 (test-assert "lane error #1 returns err" (err? er1))
                 (test-equal "lane error #1 code 2003" RPC_ERR_EVAL_RUNTIME
                             (rpc-error-code (err-error er1)))
                 (test-equal "queued #2 runs cleanly after #1 error -> 99" "99" (eval-val-repr er2)))))
           sock)

          ;; Queued ID reuse + abrupt disconnect cleanup with running #1 and queued #2/#3
          (let ((raw (socket PF_UNIX (logior SOCK_STREAM SOCK_NONBLOCK SOCK_CLOEXEC) 0))
                (dec (make-frame-decoder)))
            (with-exception-handler
              (lambda (ex)
                (false-if-exception ((@ (guile) close-port) raw))
                (raise-exception ex))
              (lambda ()
                (connect raw AF_UNIX sock)
                (raw-send-all
                 raw
                 (bv-concat
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 1 'eval/region '((code . "(use-modules (fibers)) (sleep 60)")))))
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 2 'eval/region '((code . "(+ 1 1)")))))
                  (ok-value (encode-rpc-frame
                             (make-rpc-notification 'rpc/cancel '((id . 2)))))))
                (let ((c2 (read-msg raw dec)))
                  (test-equal "raw queued cancel id 2 code 1301" RPC_ERR_CANCELLED (assq-ref (cdr c2) 'code)))
                ;; Immediately reuse id=2 while #1 is still running, plus queue id=3, then disconnect abruptly
                (raw-send-all
                 raw
                 (bv-concat
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 2 'eval/region '((code . "(+ 2 2)")))))
                  (ok-value (encode-rpc-frame
                             (make-rpc-request 3 'eval/region '((code . "(+ 3 3)")))))))
                (test-assert "disconnect test: #1 active"
                             (wait-until (lambda () (= (length (image-active-evals img)) 1)) 1000))
                ((@ (guile) close-port) raw)
                (test-assert "abrupt disconnect drains running + queued evals cleanly"
                             (wait-until (lambda () (null? (image-active-evals img))) 1000)))
              #:unwind? #t)))
        #:image img
        #:socket-path sock))))

  ;; 10.7 Subprocess --repl with real RLIMIT_RTTIME=0 flushes startup warning to stderr before run-fibers
  (let* ((pp (pipe))
         (rport (car pp))
         (wport (cdr pp))
         (pid (primitive-fork)))
    (if (= pid 0)
        (begin
          (close-port rport)
          (dup2 (port->fdes wport) 2)
          (close-port wport)
          (let ((devnull (open-fdes "/dev/null" O_RDONLY)))
            (dup2 devnull 0)
            (close-fdes devnull))
          (setrlimit 15 0 0)
          (execl %guixmacs-bin %guixmacs-bin "--repl")
          (primitive-exit 127))
        (begin
          (close-port wport)
          (let ((err-out (get-string-all rport)))
            (close-port rport)
            (waitpid pid)
            (test-assert "--repl under RLIMIT_RTTIME=0 emits startup warning to stderr"
                         (and (string? err-out)
                              (string-contains-sub? err-out "RLIMIT_RTTIME")))))))

  ;; 10.8 H1: repl-client-notify! + immediate repl-client-close! flush barrier (0 dropped frames)
  (let* ((sock (string-append %fibers-tmp-root "/h1-flush.sock"))
         (img (make-live-image))
         (reg (make-builtin-rpc-registry))
         (seen (make-atomic-box 0)))
    (register-rpc-notification!
     'h1/ping-note
     (lambda (_ctx _params)
       (let lp ()
         (let ((v (atomic-box-ref seen)))
           (unless (= (atomic-box-compare-and-swap! seen v (+ v 1)) v)
             (lp)))))
     #:registry reg
     #:mode 'sync)
    (run-fibers
     (lambda ()
       (call-with-repl-server
        (lambda (_srv)
          (do ((i 0 (+ i 1))) ((>= i 30))
            (let ((r (call-with-repl-client
                      (lambda (c)
                        (repl-client-notify! c 'h1/ping-note `((n . ,i))))
                      sock)))
              (unless (ok? r)
                (error "notify failed" r))))
          (let wait ((k 0))
            (when (and (< k 400) (< (atomic-box-ref seen) 30))
              (perform-operation (sleep-operation 0.005))
              (wait (+ k 1))))
          (test-equal "H1 repl-client-close! flushed all 30/30 notifications"
            30 (atomic-box-ref seen)))
        #:image img
        #:registry reg
        #:socket-path sock))
     #:drain? #f))

  ;; 10.9 H1: Built-in one-shot CLI `--rpc' and `--connect --eval'
  (let* ((sock (string-append %fibers-tmp-root "/h1-cli.sock"))
         (pid (primitive-fork)))
    (if (= pid 0)
        (begin
          (execl %guixmacs-bin %guixmacs-bin "--daemon" (string-append "--socket=" sock))
          (primitive-exit 127))
        (with-exception-handler
          (lambda (ex)
            (false-if-exception (kill pid SIGTERM))
            (false-if-exception (waitpid pid))
            (raise-exception ex))
          (lambda ()
            (let wait-sock ((k 0))
              (when (and (< k 500) (not (file-exists? sock)))
                (usleep 10000)
                (wait-sock (+ k 1))))
            (test-assert "H1 CLI daemon socket ready" (file-exists? sock))
            ;; 1. --rpc rpc/ping
            (let* ((r (run-shell-capture
                       (string-append (shell-quote %guixmacs-bin)
                                      " --rpc rpc/ping --socket=" (shell-quote sock))))
                   (datum (and (= (car r) 0)
                               (false-if-exception (call-with-input-string (cdr r) read)))))
              (test-equal "H1 --rpc rpc/ping exit 0" 0 (car r))
              (test-assert "H1 --rpc rpc/ping returns pong alist"
                (and (list? datum) (eq? (assq-ref datum 'pong) #t))))
            ;; 2. --rpc unknown/method -> exit 1
            (let ((r (run-shell-capture
                      (string-append (shell-quote %guixmacs-bin)
                                     " --rpc unknown/method --socket=" (shell-quote sock) " 2>&1"))))
              (test-equal "H1 --rpc unknown/method exits 1" 1 (car r)))
            ;; 3. Malformed --rpc args -> exit 2
            (let ((r1 (run-shell-capture
                       (string-append (shell-quote %guixmacs-bin) " --rpc badmethod 2>&1")))
                  (r2 (run-shell-capture
                       (string-append (shell-quote %guixmacs-bin) " --rpc rpc/ping '(unclosed' 2>&1")))
                  (r3 (run-shell-capture
                       (string-append (shell-quote %guixmacs-bin) " --connect --sexp 2>&1"))))
              (test-equal "H1 --rpc badmethod exits 2" 2 (car r1))
              (test-equal "H1 --rpc unclosed params exits 2" 2 (car r2))
              (test-equal "H1 --connect --sexp without --eval exits 2" 2 (car r3)))
            ;; 4. --connect --eval (human + --sexp)
            (let* ((r-hum (run-shell-capture
                           (string-append (shell-quote %guixmacs-bin)
                                          " --connect --socket=" (shell-quote sock)
                                          " --eval '(+ 20 22)'")))
                   (r-sexp (run-shell-capture
                            (string-append (shell-quote %guixmacs-bin)
                                           " --connect=" (shell-quote sock)
                                           " --eval '(+ 20 22)' --sexp")))
                   (sdatum (and (= (car r-sexp) 0)
                                (false-if-exception (call-with-input-string (cdr r-sexp) read)))))
              (test-equal "H1 --connect --eval exit 0" 0 (car r-hum))
              (test-assert "H1 --connect --eval prints 42"
                (string-contains-sub? (cdr r-hum) "42"))
              (test-equal "H1 --connect=SOCK --eval --sexp exit 0" 0 (car r-sexp))
              (test-assert "H1 --connect=SOCK --eval --sexp returns canonical alist"
                (and (list? sdatum) (pair? (assq-ref sdatum 'values)))))
            ;; 5. --connect --eval runtime error writes to stderr (not stdout) and exits 1
            (let* ((err-file (string-append %fibers-tmp-root "/h1-cli-err.txt"))
                   (r-err (run-shell-capture
                           (string-append (shell-quote %guixmacs-bin)
                                          " --connect --socket=" (shell-quote sock)
                                          " --eval '(error \"h1-cli-boom\")' 2>"
                                          (shell-quote err-file))))
                   (err-txt (if (file-exists? err-file)
                                (call-with-input-file err-file get-string-all)
                                "")))
              (test-equal "H1 --connect --eval runtime error exits 1" 1 (car r-err))
              (test-equal "H1 --connect --eval runtime error stdout empty" "" (cdr r-err))
              (test-assert "H1 --connect --eval runtime error printed to stderr"
                (string-contains-sub? err-txt "ERROR")))
            ;; 6. Clean shutdown via --rpc rpc/shutdown
            (let ((r-sd (run-shell-capture
                         (string-append (shell-quote %guixmacs-bin)
                                        " --rpc rpc/shutdown --socket=" (shell-quote sock)))))
              (test-equal "H1 --rpc rpc/shutdown exits 0" 0 (car r-sd)))
            (waitpid pid))
          #:unwind? #t))))

;;; --- Cleanup & Exit ---

(rm-rf-temp! %fibers-tmp-root)

(finish-test-suite! "guixmacs-repl")
