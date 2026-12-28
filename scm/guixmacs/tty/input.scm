;;; guixmacs --- Streaming Terminal Protocol & Input Parser (M2C-1)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Parses across arbitrary 1-byte / multi-byte chunk boundaries over M0 <utf8-decoder>:
;;;   - UTF-8 printable text (lossy mode: invalid bytes yield U+FFFD, never crash)
;;;   - Kitty keyboard / CSI-u (CSI key ; mods : event u)
;;;   - xterm cursor / function keys (CSI 1 ; mods A..Z, CSI num ; mods ~) & SS3
;;;   - C0 control chords (Ctrl-A..Z, RET, TAB, BS, ESC) & Alt+<utf8-char>
;;;   - Lone ESC disambiguation via tty-input-flush-timeout!
;;;   - Bracketed paste (CSI 200 ~ ... CSI 201 ~, safe against embedded ESC prefixes!)
;;;   - SGR 1006 mouse events (CSI < btn ; col ; row M/m)
;;;   - Focus events (CSI I / CSI O)
;;;   - Capability replies: DA1, DA2, DECRPM (Mode 2026), Kitty kbd flags, XTVERSION

(define-module (guixmacs tty input)
  #:use-module (rnrs bytevectors)
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:export (;; Modifier bitmasks
            MOD_NONE
            MOD_SHIFT
            MOD_ALT
            MOD_CTRL
            MOD_SUPER
            ;; Event records
            <key-event>
            key-event?
            make-key-event
            key-event-key
            key-event-mods
            key-event-kind
            <paste-event>
            paste-event?
            make-paste-event
            paste-event-text
            <mouse-event>
            mouse-event?
            make-mouse-event
            mouse-event-kind
            mouse-event-button
            mouse-event-row
            mouse-event-col
            mouse-event-mods
            <focus-event>
            focus-event?
            make-focus-event
            focus-event-focused?
            <capability-event>
            capability-event?
            make-capability-event
            capability-event-kind
            capability-event-value
            ;; Streaming parser
            <tty-input-parser>
            tty-input-parser?
            make-tty-input-parser
            tty-input-parser-state
            tty-input-pending-escape?
            tty-input-feed!
            tty-input-flush-timeout!))

;;; ============================================================================
;;; 1. Constants & Event Records
;;; ============================================================================

(define MOD_NONE  0)
(define MOD_SHIFT 1)
(define MOD_ALT   2)
(define MOD_CTRL  4)
(define MOD_SUPER 8)

(define %max-seq-bytes 256)
(define %max-osc-bytes 4096)
(define %default-max-paste-bytes (* 4 1024 1024))
(define %paste-end-bytes #vu8(27 91 50 48 49 126)) ;; "\x1b[201~"

(define %kitty-fn-keys
  #(f1  f2  f3  f4  f5  f6  f7  f8  f9  f10 f11 f12
    f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
    f25 f26 f27 f28 f29 f30 f31 f32 f33 f34 f35))

(define-hot-record-type <key-event>
  (%make-key-event key mods kind)
  key-event?
  (key  key-event-key)   ;; char or symbol (e.g. 'enter, 'up, 'escape, 'f1)
  (mods key-event-mods)  ;; MOD_* bitmask
  (kind key-event-kind)) ;; 'press | 'repeat | 'release

(define* (make-key-event key #:optional (mods MOD_NONE) (kind 'press))
  (%make-key-event key mods kind))

(define-hot-record-type <paste-event>
  (make-paste-event text)
  paste-event?
  (text paste-event-text))

(define-hot-record-type <mouse-event>
  (make-mouse-event kind button row col mods)
  mouse-event?
  (kind   mouse-event-kind)   ;; 'press | 'release | 'drag | 'move | 'wheel-up | 'wheel-down | 'wheel-left | 'wheel-right
  (button mouse-event-button) ;; 'left | 'middle | 'right | 'none
  (row    mouse-event-row)    ;; 0-based
  (col    mouse-event-col)    ;; 0-based
  (mods   mouse-event-mods))

(define-hot-record-type <focus-event>
  (make-focus-event focused?)
  focus-event?
  (focused? focus-event-focused?))

(define-hot-record-type <capability-event>
  (make-capability-event kind value)
  capability-event?
  (kind  capability-event-kind)  ;; 'da1 | 'da2 | 'decrpm | 'kitty-kbd | 'xtversion
  (value capability-event-value))

(define-hot-record-type <tty-input-parser>
  (%make-tty-input-parser state utf8-dec one-bv seq-buf seq-len dcs-esc?
                          paste-buf paste-len paste-match-pos max-paste-bytes)
  tty-input-parser?
  (state           tty-input-parser-state set-tip-state!)
  (utf8-dec        tip-utf8-dec           set-tip-utf8-dec!)
  (one-bv          tip-one-bv)
  (seq-buf         tip-seq-buf)
  (seq-len         tip-seq-len            set-tip-seq-len!)
  (dcs-esc?        tip-dcs-esc?           set-tip-dcs-esc?!)
  (paste-buf       tip-paste-buf          set-tip-paste-buf!)
  (paste-len       tip-paste-len          set-tip-paste-len!)
  (paste-match-pos tip-paste-match-pos    set-tip-paste-match-pos!)
  (max-paste-bytes tip-max-paste-bytes))

(define* (make-tty-input-parser #:key (max-paste-bytes %default-max-paste-bytes))
  (unless (and (integer? max-paste-bytes) (exact? max-paste-bytes) (> max-paste-bytes 0))
    (raise-assertion-error 'make-tty-input-parser
                           (format #f "max-paste-bytes must be positive exact integer, got ~s"
                                   max-paste-bytes)))
  (%make-tty-input-parser 'ground
                          (make-utf8-decoder #:mode 'lossy)
                          (make-bytevector 1 0)
                          (make-bytevector %max-seq-bytes 0)
                          0
                          #f
                          (make-bytevector (min 256 max-paste-bytes) 0)
                          0
                          0
                          max-paste-bytes))

(define (tty-input-pending-escape? parser)
  (unless (tty-input-parser? parser)
    (raise-assertion-error 'tty-input-pending-escape?
                           (format #f "expected <tty-input-parser>, got ~s" parser)))
  (let ((st (tty-input-parser-state parser)))
    (or (eq? st 'esc) (eq? st 'esc-utf8))))

;;; ============================================================================
;;; 2. Internal Buffer & Decode Helpers
;;; ============================================================================

(define (tip-seq-push! p b)
  (let ((len (tip-seq-len p)))
    (if (< len %max-seq-bytes)
        (begin
          (bytevector-u8-set! (tip-seq-buf p) len b)
          (set-tip-seq-len! p (+ len 1))
          #t)
        #f)))

(define (tip-seq-string p)
  (let* ((len (tip-seq-len p))
         (sub (make-bytevector len)))
    (bytevector-copy! (tip-seq-buf p) 0 sub 0 len)
    (utf8->string-lossy sub)))

(define (tip-paste-ensure! p need)
  (let* ((buf (tip-paste-buf p))
         (len (tip-paste-len p))
         (cap (bytevector-length buf))
         (maxb (tip-max-paste-bytes p)))
    (when (and (> (+ len need) cap) (< cap maxb))
      (let* ((min-cap (min maxb (+ len need)))
             (new-cap (let lp ((c (* cap 2)))
                        (cond
                         ((>= c maxb) maxb)
                         ((>= c min-cap) c)
                         (else (lp (* c 2))))))
             (nbuf (make-bytevector new-cap 0)))
        (bytevector-copy! buf 0 nbuf 0 len)
        (set-tip-paste-buf! p nbuf)))))

(define (tip-paste-push-byte! p b)
  (let ((len (tip-paste-len p)))
    (when (< len (tip-max-paste-bytes p))
      (tip-paste-ensure! p 1)
      (bytevector-u8-set! (tip-paste-buf p) len b)
      (set-tip-paste-len! p (+ len 1)))))

(define (tip-paste-flush-match! p)
  ;; When a partial "\x1b[201~" prefix fails to complete, append those matched prefix bytes.
  (let ((mp (tip-paste-match-pos p)))
    (when (> mp 0)
      (do ((i 0 (+ i 1))) ((>= i mp))
        (tip-paste-push-byte! p (bytevector-u8-ref %paste-end-bytes i)))
      (set-tip-paste-match-pos! p 0))))

(define (tip-decode-utf8-byte! p b alt?)
  (let ((one (tip-one-bv p)))
    (bytevector-u8-set! one 0 b)
    (let ((res (utf8-decoder-feed! (tip-utf8-dec p) one)))
      (let ((s (result-unwrap! res)))
        (let ((len (string-length s)))
          (if (= len 0)
              '()
              (let ((mods (if alt? MOD_ALT MOD_NONE)))
                (let loop ((i 0) (acc '()))
                  (if (>= i len)
                      acc
                      (loop (+ i 1)
                            (cons (%make-key-event (string-ref s i) mods 'press) acc)))))))))))

(define (tip-reset-utf8! p)
  (set-tip-utf8-dec! p (make-utf8-decoder #:mode 'lossy)))

(define (tip-flush-pending-utf8! p alt?)
  (let ((dec (tip-utf8-dec p)))
    (if (= (utf8-decoder-pending-count dec) 0)
        '()
        (let* ((s (result-unwrap! (utf8-decoder-finish! dec)))
               (len (string-length s))
               (mods (if alt? MOD_ALT MOD_NONE)))
          (tip-reset-utf8! p)
          (let loop ((i 0) (acc '()))
            (if (>= i len)
                (reverse acc)
                (loop (+ i 1)
                      (cons (%make-key-event (string-ref s i) mods 'press) acc))))))))

(define (parse-nonneg-int s)
  (if (or (not (string? s)) (= (string-length s) 0))
      #f
      (let ((n (string->number s 10)))
        (and (integer? n) (exact? n) (>= n 0) n))))

(define (split-char str ch)
  (let ((len (string-length str)))
    (let loop ((i 0) (start 0) (acc '()))
      (cond
       ((>= i len) (reverse (cons (substring str start len) acc)))
       ((char=? (string-ref str i) ch)
        (loop (+ i 1) (+ i 1) (cons (substring str start i) acc)))
       (else (loop (+ i 1) start acc))))))

(define (decode-term-mods raw-mod)
  ;; Terminal 1-based modifier mask: bit0=Shift, bit1=Alt, bit2=Ctrl, bit3=Super.
  (let ((m (max 0 (- (or raw-mod 1) 1))))
    (logand m 15)))

(define (decode-event-kind ev-num)
  (case ev-num
    ((2) 'repeat)
    ((3) 'release)
    (else 'press)))

(define (kitty-codepoint->key cp)
  (cond
   ((= cp 8)     'backspace)
   ((= cp 9)     'tab)
   ((= cp 13)    'enter)
   ((= cp 27)    'escape)
   ((= cp 127)   'backspace)
   ((= cp 57348) 'insert)
   ((= cp 57349) 'delete)
   ((= cp 57350) 'left)
   ((= cp 57351) 'right)
   ((= cp 57352) 'up)
   ((= cp 57353) 'down)
   ((= cp 57354) 'page-up)
   ((= cp 57355) 'page-down)
   ((= cp 57356) 'home)
   ((= cp 57357) 'end)
   ((= cp 57361) 'print-screen)
   ((= cp 57362) 'pause)
   ((= cp 57363) 'menu)
   ((and (>= cp 57364) (<= cp 57398))
    (vector-ref %kitty-fn-keys (- cp 57364)))
   ((and (>= cp 57399) (<= cp 57408))
    (integer->char (+ 48 (- cp 57399))))
   ((= cp 57409) #\.)
   ((= cp 57410) #\/)
   ((= cp 57411) #\*)
   ((= cp 57412) #\-)
   ((= cp 57413) #\+)
   ((= cp 57414) 'enter)
   ((= cp 57415) #\=)
   ((= cp 57416) #\,)
   ((= cp 57417) 'left)
   ((= cp 57418) 'right)
   ((= cp 57419) 'up)
   ((= cp 57420) 'down)
   ((= cp 57421) 'page-up)
   ((= cp 57422) 'page-down)
   ((= cp 57423) 'home)
   ((= cp 57424) 'end)
   ((= cp 57425) 'insert)
   ((= cp 57426) 'delete)
   ((= cp 57427) 'kp-begin)
   ;; Never leak remaining Kitty PUA (lock/media/modifier-only) or Unicode PUA as typed text.
   ((and (>= cp #xe000) (<= cp #xf8ff)) #f)
   ((and (>= cp 0) (<= cp #x10ffff) (not (and (>= cp #xd800) (<= cp #xdfff))))
    (integer->char cp))
   (else #f)))

(define (decode-c0-key b alt?)
  (let ((base-alt (if alt? MOD_ALT MOD_NONE)))
    (cond
     ((= b 0)   (%make-key-event #\space (logior base-alt MOD_CTRL) 'press))
     ((= b 9)   (%make-key-event 'tab base-alt 'press))
     ((= b 13)  (%make-key-event 'enter base-alt 'press))
     ((= b 127) (%make-key-event 'backspace base-alt 'press))
     ((and (>= b 1) (<= b 26))
      (%make-key-event (integer->char (+ 96 b)) (logior base-alt MOD_CTRL) 'press))
     ((= b 28) (%make-key-event #\\ (logior base-alt MOD_CTRL) 'press))
     ((= b 29) (%make-key-event #\] (logior base-alt MOD_CTRL) 'press))
     ((= b 30) (%make-key-event #\^ (logior base-alt MOD_CTRL) 'press))
     ((= b 31) (%make-key-event #\_ (logior base-alt MOD_CTRL) 'press))
     (else #f))))

(define (dispatch-ss3 b)
  (let ((k (case (integer->char b)
             ((#\A) 'up)    ((#\B) 'down)  ((#\C) 'right) ((#\D) 'left)
             ((#\H) 'home)  ((#\F) 'end)
             ((#\P) 'f1)    ((#\Q) 'f2)    ((#\R) 'f3)    ((#\S) 'f4)
             (else #f))))
    (and k (%make-key-event k MOD_NONE 'press))))

(define (dispatch-csi-mouse body final-ch)
  ;; body is "<btn;col;row" (1-based col/row).
  (let* ((parts (split-char (substring body 1 (string-length body)) #\;)))
    (and (= (length parts) 3)
         (let ((btn-raw (parse-nonneg-int (car parts)))
               (col-raw (parse-nonneg-int (cadr parts)))
               (row-raw (parse-nonneg-int (caddr parts))))
           (and btn-raw col-raw row-raw
                (let* ((mods (logior (if (not (= (logand btn-raw 4) 0))  MOD_SHIFT 0)
                                     (if (not (= (logand btn-raw 8) 0))  MOD_ALT   0)
                                     (if (not (= (logand btn-raw 16) 0)) MOD_CTRL  0)))
                       (motion? (not (= (logand btn-raw 32) 0)))
                       (wheel?  (not (= (logand btn-raw 64) 0)))
                       (code    (logand btn-raw 3))
                       (col     (max 0 (- col-raw 1)))
                       (row     (max 0 (- row-raw 1))))
                  (cond
                   (wheel?
                    (let ((wk (case code
                                ((0) 'wheel-up)
                                ((1) 'wheel-down)
                                ((2) 'wheel-left)
                                (else 'wheel-right))))
                      (make-mouse-event wk 'none row col mods)))
                   (else
                    (let ((btn (case code
                                 ((0) 'left)
                                 ((1) 'middle)
                                 ((2) 'right)
                                 (else 'none)))
                          (kind (cond
                                 ((char=? final-ch #\m) 'release)
                                 (motion? (if (= code 3) 'move 'drag))
                                 (else 'press))))
                      (make-mouse-event kind btn row col mods))))))))))

(define (dispatch-csi-tilde body)
  (let* ((parts (split-char body #\;))
         (num (parse-nonneg-int (car (split-char (car parts) #\:))))
         (mod-ev (if (>= (length parts) 2) (split-char (cadr parts) #\:) '()))
         (mods (decode-term-mods (and (pair? mod-ev) (parse-nonneg-int (car mod-ev)))))
         (kind (decode-event-kind (and (>= (length mod-ev) 2) (parse-nonneg-int (cadr mod-ev))))))
    (cond
     ((eqv? num 200) 'begin-paste)
     ((eqv? num 201) #f)
     ((and (eqv? num 27) (>= (length parts) 3))
      ;; xterm / tmux / VTE modifyOtherKeys: CSI 27 ; mods ; cp ~
      (let* ((cp (parse-nonneg-int (car (split-char (caddr parts) #\:))))
             (raw-k (and cp (kitty-codepoint->key cp)))
             (k (if (and (char? raw-k)
                         (char-upper-case? raw-k)
                         (not (= (logand mods MOD_CTRL) 0)))
                    (char-downcase raw-k)
                    raw-k)))
        (and k (%make-key-event k mods kind))))
     (else
      (let ((k (case num
                 ((1 7)  'home)
                 ((2)    'insert)
                 ((3)    'delete)
                 ((4 8)  'end)
                 ((5)    'page-up)
                 ((6)    'page-down)
                 ((11) 'f1)  ((12) 'f2)  ((13) 'f3)  ((14) 'f4)
                 ((15) 'f5)  ((17) 'f6)  ((18) 'f7)  ((19) 'f8)
                 ((20) 'f9)  ((21) 'f10) ((23) 'f11) ((24) 'f12)
                 (else #f))))
        (and k (%make-key-event k mods kind)))))))

(define (dispatch-csi-u body)
  ;; Kitty / CSI-u: key[:shifted[:base]] [; mods[:event]] u
  (let* ((parts (split-char body #\;))
         (key-parts (split-char (car parts) #\:))
         (cp (parse-nonneg-int (car key-parts)))
         (mod-parts (if (>= (length parts) 2) (split-char (cadr parts) #\:) '()))
         (mods (decode-term-mods (and (pair? mod-parts) (parse-nonneg-int (car mod-parts)))))
         (kind (decode-event-kind (and (>= (length mod-parts) 2) (parse-nonneg-int (cadr mod-parts))))))
    (cond
     ((and (string-prefix? "?" body))
      ;; Kitty keyboard flags query reply: CSI ? flags u
      (let ((flags (parse-nonneg-int (substring body 1 (string-length body)))))
        (make-capability-event 'kitty-kbd (or flags 0))))
     (cp
      (let ((k (kitty-codepoint->key cp)))
        (and k (%make-key-event k mods kind))))
     (else #f))))

(define (dispatch-csi body final-byte)
  (let ((final-ch (integer->char final-byte)))
    (cond
     ;; SGR 1006 mouse
     ((and (string-prefix? "<" body) (or (char=? final-ch #\M) (char=? final-ch #\m)))
      (dispatch-csi-mouse body final-ch))
     ;; DA1 reply: CSI ? ... c
     ((and (string-prefix? "?" body) (char=? final-ch #\c))
      (let ((nums (filter-map parse-nonneg-int
                              (split-char (substring body 1 (string-length body)) #\;))))
        (make-capability-event 'da1 nums)))
     ;; DA2 reply: CSI > ... c
     ((and (string-prefix? ">" body) (char=? final-ch #\c))
      (let ((nums (filter-map parse-nonneg-int
                              (split-char (substring body 1 (string-length body)) #\;))))
        (make-capability-event 'da2 nums)))
     ;; DECRPM reply: CSI ? Pd ; Ps $ y
     ((and (string-prefix? "?" body) (string-suffix? "$" body) (char=? final-ch #\y))
      (let* ((inner (substring body 1 (- (string-length body) 1)))
             (parts (split-char inner #\;)))
        (and (= (length parts) 2)
             (let ((pd (parse-nonneg-int (car parts)))
                   (ps (parse-nonneg-int (cadr parts))))
               (and pd ps (make-capability-event 'decrpm (cons pd ps)))))))
     ;; Focus in / out
     ((and (= (string-length body) 0) (char=? final-ch #\I))
      (make-focus-event #t))
     ((and (= (string-length body) 0) (char=? final-ch #\O))
      (make-focus-event #f))
     ;; Kitty keyboard / CSI-u
     ((char=? final-ch #\u)
      (dispatch-csi-u body))
     ;; Tilde sequences (including bracketed paste start 200~)
     ((char=? final-ch #\~)
      (dispatch-csi-tilde body))
     ;; Modified cursor/home/end/function keys
     (else
      (let ((k (case final-ch
                 ((#\A) 'up)    ((#\B) 'down)  ((#\C) 'right) ((#\D) 'left)
                 ((#\H) 'home)  ((#\F) 'end)
                 ((#\P) 'f1)    ((#\Q) 'f2)    ((#\R) 'f3)    ((#\S) 'f4)
                 ((#\Z) 'tab)
                 (else #f))))
        (and k
             (let* ((parts (split-char body #\;))
                    (mod-parts (if (>= (length parts) 2) (split-char (cadr parts) #\:) '()))
                    (mods (let ((base (decode-term-mods
                                       (and (pair? mod-parts) (parse-nonneg-int (car mod-parts))))))
                            (if (char=? final-ch #\Z) (logior base MOD_SHIFT) base)))
                    (kind (decode-event-kind
                           (and (>= (length mod-parts) 2) (parse-nonneg-int (cadr mod-parts))))))
               (%make-key-event k mods kind))))))))

(define (filter-map f xs)
  (let loop ((rest xs) (acc '()))
    (if (null? rest)
        (reverse acc)
        (let ((v (f (car rest))))
          (loop (cdr rest) (if v (cons v acc) acc))))))

(define (dispatch-dcs body)
  ;; XTVERSION reply: DCS > | <name> ST
  (if (string-prefix? ">|" body)
      (make-capability-event 'xtversion (substring body 2 (string-length body)))
      #f))

;;; ============================================================================
;;; 3. Public Streaming Entry Points
;;; ============================================================================

(define* (tty-input-feed! parser bv #:optional (start 0) (count #f))
  (unless (tty-input-parser? parser)
    (raise-assertion-error 'tty-input-feed!
                           (format #f "expected <tty-input-parser>, got ~s" parser)))
  (let ((len (validate-bv-slice 'tty-input-feed! bv start count))
        (events-rev '()))
    (define (emit! ev)
      (when ev
        (set! events-rev (cons ev events-rev))))
    (define (emit-all! evs)
      (for-each emit! evs))
    (define (step-byte! b)
      (let ((st (tty-input-parser-state parser)))
        (cond
         ;; --- Ground state ---
         ((eq? st 'ground)
          (cond
           ((= b 27) ;; ESC
            (emit-all! (tip-flush-pending-utf8! parser #f))
            (set-tip-state! parser 'esc))
           ((or (< b 32) (= b 127))
            (emit-all! (tip-flush-pending-utf8! parser #f))
            (emit! (decode-c0-key b #f)))
           (else
            (emit-all! (reverse (tip-decode-utf8-byte! parser b #f))))))

         ;; --- After ESC ---
         ((eq? st 'esc)
          (cond
           ((= b 91) ;; '[' -> CSI
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'csi))
           ((= b 79) ;; 'O' -> SS3
            (set-tip-state! parser 'ss3))
           ((= b 80) ;; 'P' -> DCS
            (set-tip-seq-len! parser 0)
            (set-tip-dcs-esc?! parser #f)
            (set-tip-state! parser 'dcs))
           ((= b 93) ;; ']' -> OSC (consume & ignore until BEL or ST)
            (set-tip-seq-len! parser 0)
            (set-tip-dcs-esc?! parser #f)
            (set-tip-state! parser 'osc))
           ((= b 27) ;; Double ESC: emit first as 'escape, stay in 'esc
            (emit! (%make-key-event 'escape MOD_NONE 'press)))
           ((or (< b 32) (= b 127))
            (set-tip-state! parser 'ground)
            (emit! (decode-c0-key b #t)))
           (else
            ;; Alt+<utf8-char>
            (tip-reset-utf8! parser)
            (let ((evs (tip-decode-utf8-byte! parser b #t)))
              (if (null? evs)
                  (set-tip-state! parser 'esc-utf8)
                  (begin
                    (set-tip-state! parser 'ground)
                    (emit-all! (reverse evs))))))))

         ;; --- Multi-byte UTF-8 following ESC ---
         ((eq? st 'esc-utf8)
          (if (and (>= b #x80) (<= b #xbf))
              (let ((evs (tip-decode-utf8-byte! parser b #t)))
                (unless (null? evs)
                  (set-tip-state! parser 'ground)
                  (emit-all! (reverse evs))))
              (begin
                (emit-all! (tip-flush-pending-utf8! parser #t))
                (set-tip-state! parser 'ground)
                (step-byte! b))))

         ;; --- SS3 ---
         ((eq? st 'ss3)
          (set-tip-state! parser 'ground)
          (emit! (dispatch-ss3 b)))

         ;; --- CSI ---
         ((eq? st 'csi)
          (cond
           ((or (= b #x18) (= b #x1a)) ;; CAN / SUB aborts CSI
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'ground))
           ((= b 27)
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'esc))
           ((and (= (tip-seq-len parser) 0) (= b 91))
            ;; Linux virtual console F1..F5: CSI [ A..E
            (set-tip-state! parser 'csi-linux-fn))
           ((and (>= b #x40) (<= b #x7e))
            (let* ((body (tip-seq-string parser))
                   (ev (dispatch-csi body b)))
              (set-tip-seq-len! parser 0)
              (if (eq? ev 'begin-paste)
                  (begin
                    (set-tip-paste-len! parser 0)
                    (set-tip-paste-match-pos! parser 0)
                    (set-tip-state! parser 'paste))
                  (begin
                    (set-tip-state! parser 'ground)
                    (emit! ev)))))
           ((and (>= b #x20) (<= b #x3f))
            (unless (tip-seq-push! parser b)
              (set-tip-seq-len! parser 0)
              (set-tip-state! parser 'ground)))
           (else
            ;; Malformed control byte aborts CSI cleanly.
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'ground))))

         ;; --- Linux console CSI [ A..E ---
         ((eq? st 'csi-linux-fn)
          (set-tip-state! parser 'ground)
          (let ((k (case (integer->char b)
                     ((#\A) 'f1) ((#\B) 'f2) ((#\C) 'f3) ((#\D) 'f4) ((#\E) 'f5)
                     (else #f))))
            (cond
             (k (emit! (%make-key-event k MOD_NONE 'press)))
             ((or (= b 27) (< b 32) (= b 127))
              (step-byte! b)))))

         ;; --- DCS (XTVERSION, terminated by ST = ESC \) ---
         ((eq? st 'dcs)
          (cond
           ((tip-dcs-esc? parser)
            (set-tip-dcs-esc?! parser #f)
            (if (= b 92) ;; '\' -> ST
                (let ((body (tip-seq-string parser)))
                  (set-tip-seq-len! parser 0)
                  (set-tip-state! parser 'ground)
                  (emit! (dispatch-dcs body)))
                (begin
                  (set-tip-seq-len! parser 0)
                  (set-tip-state! parser 'esc)
                  (step-byte! b))))
           ((= b 27)
            (set-tip-dcs-esc?! parser #t))
           ((or (= b #x18) (= b #x1a))
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'ground))
           ((< b #x20)
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'ground)
            (step-byte! b))
           (else
            (unless (tip-seq-push! parser b)
              (set-tip-seq-len! parser 0)
              (set-tip-state! parser 'ground)))))

         ;; --- OSC (terminated by BEL or ST) ---
         ((eq? st 'osc)
          (cond
           ((tip-dcs-esc? parser)
            (set-tip-dcs-esc?! parser #f)
            (set-tip-seq-len! parser 0)
            (if (= b 92) ;; '\' -> ST
                (set-tip-state! parser 'ground)
                (begin
                  (set-tip-state! parser 'esc)
                  (step-byte! b))))
           ((= b 7) ;; BEL
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'ground))
           ((= b 27)
            (set-tip-dcs-esc?! parser #t))
           ((or (= b #x18) (= b #x1a))
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'ground))
           ((< b #x20)
            (set-tip-seq-len! parser 0)
            (set-tip-state! parser 'ground)
            (step-byte! b))
           (else
            (let ((next-len (+ (tip-seq-len parser) 1)))
              (if (> next-len %max-osc-bytes)
                  (begin
                    (set-tip-seq-len! parser 0)
                    (set-tip-state! parser 'ground))
                  (set-tip-seq-len! parser next-len))))))

         ;; --- Bracketed Paste (match exact "\x1b[201~" end marker) ---
         ((eq? st 'paste)
          (let* ((mp (tip-paste-match-pos parser))
                 (exp (bytevector-u8-ref %paste-end-bytes mp)))
            (cond
             ((= b exp)
              (if (= (+ mp 1) (bytevector-length %paste-end-bytes))
                  (let* ((plen (tip-paste-len parser))
                         (pbv (make-bytevector plen)))
                    (bytevector-copy! (tip-paste-buf parser) 0 pbv 0 plen)
                    (set-tip-paste-len! parser 0)
                    (set-tip-paste-match-pos! parser 0)
                    (set-tip-state! parser 'ground)
                    (emit! (make-paste-event (utf8->string-lossy pbv))))
                  (set-tip-paste-match-pos! parser (+ mp 1))))
             (else
              (tip-paste-flush-match! parser)
              (if (= b (bytevector-u8-ref %paste-end-bytes 0))
                  (set-tip-paste-match-pos! parser 1)
                  (tip-paste-push-byte! parser b)))))))))
    (let ((end (+ start len)))
      (do ((i start (+ i 1))) ((>= i end))
        (step-byte! (bytevector-u8-ref bv i))))
    (reverse events-rev)))

(define (tty-input-flush-timeout! parser)
  ;; Flushes pending lone ESC, truncated UTF-8 carry, or stalled control/paste state.
  (unless (tty-input-parser? parser)
    (raise-assertion-error 'tty-input-flush-timeout!
                           (format #f "expected <tty-input-parser>, got ~s" parser)))
  (let ((st (tty-input-parser-state parser)))
    (cond
     ((eq? st 'ground)
      (tip-flush-pending-utf8! parser #f))
     ((eq? st 'esc)
      (set-tip-state! parser 'ground)
      (list (%make-key-event 'escape MOD_NONE 'press)))
     ((eq? st 'esc-utf8)
      (set-tip-state! parser 'ground)
      (let ((evs (tip-flush-pending-utf8! parser #t)))
        (if (null? evs)
            (list (%make-key-event 'escape MOD_NONE 'press))
            evs)))
     ((or (eq? st 'csi) (eq? st 'csi-linux-fn) (eq? st 'dcs) (eq? st 'osc))
      (let ((had-esc? (tip-dcs-esc? parser)))
        (set-tip-dcs-esc?! parser #f)
        (set-tip-seq-len! parser 0)
        (set-tip-state! parser 'ground)
        (if had-esc?
            (list (%make-key-event 'escape MOD_NONE 'press))
            '())))
     ((eq? st 'paste)
      (tip-paste-flush-match! parser)
      (let* ((plen (tip-paste-len parser))
             (pbv (make-bytevector plen)))
        (bytevector-copy! (tip-paste-buf parser) 0 pbv 0 plen)
        (set-tip-paste-len! parser 0)
        (set-tip-paste-match-pos! parser 0)
        (set-tip-state! parser 'ground)
        (list (make-paste-event (utf8->string-lossy pbv)))))
     (else '()))))
