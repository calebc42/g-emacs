;;; guixmacs --- DEC Mode 2026 Synchronized ANSI Delta Encoder (M2C-1)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers
;;;   - INV-TTY3: Single growable bytevector emission wrapped in DEC 2026 sync markers

(define-module (guixmacs tty ansi)
  #:use-module (srfi srfi-4)
  #:use-module (rnrs bytevectors)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs ui design)
  #:use-module (guixmacs tty surface)
  #:export (<ansi-encoder>
            ansi-encoder?
            make-ansi-encoder
            ansi-encoder-color-mode
            set-ansi-encoder-color-mode!
            ansi-encoder-sync-output?
            set-ansi-encoder-sync-output?!
            ansi-encoder-last-byte-count
            ansi-enter-session-bytes
            ansi-leave-session-bytes
            ansi-present-surface!))

;;; ============================================================================
;;; 1. Constants & Growable Bytevector Writer
;;; ============================================================================

(define %esc-sync-begin (string->utf8 "\x1b[?2026h"))
(define %esc-sync-end   (string->utf8 "\x1b[?2026l"))
(define %esc-sgr-reset  (string->utf8 "\x1b[0m"))
(define %esc-clear-home (string->utf8 "\x1b[0m\x1b[H\x1b[2J"))
(define %esc-cur-hide   (string->utf8 "\x1b[?25l"))
(define %esc-cur-show   (string->utf8 "\x1b[?25h"))
(define %esc-shape-blk  (string->utf8 "\x1b[2 q"))
(define %esc-shape-ul   (string->utf8 "\x1b[4 q"))
(define %esc-shape-bar  (string->utf8 "\x1b[6 q"))

(define %enter-session-bv
  (string->utf8
   (string-append
    "\x1b[?1049h"                 ;; Alternate screen
    "\x1b[?2004h"                 ;; Bracketed paste
    "\x1b[?1000;1002;1006h"       ;; SGR 1006 mouse tracking
    "\x1b[?1004h"                 ;; Focus reporting
    "\x1b[>1u"                    ;; Kitty keyboard protocol (disambiguate)
    "\x1b[?25l")))                ;; Hide cursor until first frame

(define %leave-session-bv
  (string->utf8
   (string-append
    "\x1b[?2026l"
    "\x1b[?2004l"
    "\x1b[?1006l"
    "\x1b[?1002l"
    "\x1b[?1000l"
    "\x1b[?1004l"
    "\x1b[<u"
    "\x1b[?25h"
    "\x1b[0m"
    "\x1b[?1049l")))

(define (ansi-enter-session-bytes)
  (bytevector-copy %enter-session-bv))

(define (ansi-leave-session-bytes)
  (bytevector-copy %leave-session-bv))

(define-hot-record-type <ansi-encoder>
  (%make-ansi-encoder buf pos color-mode presented-color-mode sync-output? last-byte-count dirty-rows)
  ansi-encoder?
  (buf                  ae-buf                    set-ae-buf!)
  (pos                  ae-pos                    set-ae-pos!)
  (color-mode           ansi-encoder-color-mode   %set-ae-color-mode!)
  (presented-color-mode ae-presented-color-mode   set-ae-presented-color-mode!)
  (sync-output?         ansi-encoder-sync-output? set-ansi-encoder-sync-output?!)
  (last-byte-count      ansi-encoder-last-byte-count set-ae-last-byte-count!)
  (dirty-rows           ae-dirty-rows             set-ae-dirty-rows!))

(define (assert-color-mode who color-mode)
  (unless (memq color-mode '(truecolor ansi256 ansi16 no-color))
    (raise-assertion-error who
                           (format #f "invalid color-mode ~s" color-mode))))

(define (set-ansi-encoder-color-mode! enc color-mode)
  (unless (ansi-encoder? enc)
    (raise-assertion-error 'set-ansi-encoder-color-mode!
                           (format #f "expected <ansi-encoder>, got ~s" enc)))
  (assert-color-mode 'set-ansi-encoder-color-mode! color-mode)
  (%set-ae-color-mode! enc color-mode))

(define* (make-ansi-encoder #:key (color-mode 'truecolor)
                                  (sync-output? #t)
                                  (initial-capacity 16384))
  (assert-color-mode 'make-ansi-encoder color-mode)
  (unless (and (integer? initial-capacity) (exact? initial-capacity) (>= initial-capacity 64))
    (raise-assertion-error 'make-ansi-encoder
                           "initial-capacity must be an exact integer >= 64"))
  (%make-ansi-encoder (make-bytevector initial-capacity) 0 color-mode #f (and sync-output? #t) 0
                      (make-u8vector 128 0)))

(define (ae-ensure-dirty-rows! enc rows)
  (let* ((v (ae-dirty-rows enc))
         (cap (u8vector-length v)))
    (if (>= cap rows)
        v
        (let* ((new-cap (let lp ((c (* cap 2))) (if (>= c rows) c (lp (* c 2)))))
               (nv (make-u8vector new-cap 0)))
          (set-ae-dirty-rows! enc nv)
          nv))))

(define (ae-ensure! enc need)
  (let* ((buf (ae-buf enc))
         (pos (ae-pos enc))
         (cap (bytevector-length buf)))
    (when (> (+ pos need) cap)
      (let* ((min-cap (+ pos need))
             (new-cap (let lp ((c (* cap 2))) (if (>= c min-cap) c (lp (* c 2)))))
             (nbuf (make-bytevector new-cap)))
        (bytevector-copy! buf 0 nbuf 0 pos)
        (set-ae-buf! enc nbuf)))))

(define (ae-write-u8! enc b)
  (ae-ensure! enc 1)
  (let ((pos (ae-pos enc)))
    (bytevector-u8-set! (ae-buf enc) pos b)
    (set-ae-pos! enc (+ pos 1))))

(define (ae-write-bv! enc bv)
  (let ((n (bytevector-length bv)))
    (when (> n 0)
      (ae-ensure! enc n)
      (let ((pos (ae-pos enc)))
        (bytevector-copy! bv 0 (ae-buf enc) pos n)
        (set-ae-pos! enc (+ pos n))))))

(define (ae-write-uint! enc n)
  ;; Zero-allocation base-10 non-negative integer formatter (n <= 999999).
  (cond
   ((< n 10)
    (ae-write-u8! enc (+ 48 n)))
   ((< n 100)
    (ae-ensure! enc 2)
    (let ((buf (ae-buf enc)) (p (ae-pos enc)))
      (bytevector-u8-set! buf p       (+ 48 (quotient n 10)))
      (bytevector-u8-set! buf (+ p 1) (+ 48 (remainder n 10)))
      (set-ae-pos! enc (+ p 2))))
   ((< n 1000)
    (ae-ensure! enc 3)
    (let ((buf (ae-buf enc)) (p (ae-pos enc)) (q (quotient n 100)))
      (bytevector-u8-set! buf p       (+ 48 q))
      (bytevector-u8-set! buf (+ p 1) (+ 48 (quotient (remainder n 100) 10)))
      (bytevector-u8-set! buf (+ p 2) (+ 48 (remainder n 10)))
      (set-ae-pos! enc (+ p 3))))
   (else
    (ae-write-bv! enc (string->utf8 (number->string n))))))

(define (ae-write-cp! enc cp)
  (let ((safe (if (or (< cp #x20)
                      (and (>= cp #x7f) (<= cp #x9f))
                      (> cp #x10ffff)
                      (and (>= cp #xd800) (<= cp #xdfff)))
                  32
                  cp)))
    (cond
     ((<= safe #x7f)
      (ae-write-u8! enc safe))
     ((<= safe #x7ff)
      (ae-ensure! enc 2)
      (let ((buf (ae-buf enc)) (p (ae-pos enc)))
        (bytevector-u8-set! buf p       (logior #xc0 (ash safe -6)))
        (bytevector-u8-set! buf (+ p 1) (logior #x80 (logand safe #x3f)))
        (set-ae-pos! enc (+ p 2))))
     ((<= safe #xffff)
      (ae-ensure! enc 3)
      (let ((buf (ae-buf enc)) (p (ae-pos enc)))
        (bytevector-u8-set! buf p       (logior #xe0 (ash safe -12)))
        (bytevector-u8-set! buf (+ p 1) (logior #x80 (logand (ash safe -6) #x3f)))
        (bytevector-u8-set! buf (+ p 2) (logior #x80 (logand safe #x3f)))
        (set-ae-pos! enc (+ p 3))))
     (else
      (ae-ensure! enc 4)
      (let ((buf (ae-buf enc)) (p (ae-pos enc)))
        (bytevector-u8-set! buf p       (logior #xf0 (ash safe -18)))
        (bytevector-u8-set! buf (+ p 1) (logior #x80 (logand (ash safe -12) #x3f)))
        (bytevector-u8-set! buf (+ p 2) (logior #x80 (logand (ash safe -6) #x3f)))
        (bytevector-u8-set! buf (+ p 3) (logior #x80 (logand safe #x3f)))
        (set-ae-pos! enc (+ p 3 1)))))))

;;; ============================================================================
;;; 2. Cursor Motion & SGR Delta Encoding
;;; ============================================================================

(define (ae-emit-cup! enc tgt-r tgt-c)
  ;; Unconditional 1-based absolute CUP: CSI <row+1>;<col+1> H (or CSI H for 0,0).
  ;; Clears DECAWM pending-wrap state on all VT100/xterm terminals and never emits LF.
  (let ((r (max 0 tgt-r))
        (c (max 0 tgt-c)))
    (if (and (= r 0) (= c 0))
        (begin
          (ae-write-u8! enc 27)
          (ae-write-u8! enc 91)
          (ae-write-u8! enc 72))
        (begin
          (ae-write-u8! enc 27)
          (ae-write-u8! enc 91)
          (ae-write-uint! enc (+ r 1))
          (ae-write-u8! enc 59)
          (ae-write-uint! enc (+ c 1))
          (ae-write-u8! enc 72)))))

(define (ae-emit-sgr-param-sep! enc first-box)
  (if (vector-ref first-box 0)
      (begin
        (ae-write-u8! enc 27)
        (ae-write-u8! enc 91)
        (vector-set! first-box 0 #f))
      (ae-write-u8! enc 59))) ;; ';'

(define-inlinable (effective-ul-kind attrs)
  (cond
   ((not (= (logand attrs ATTR_CURLY_UL) 0)) 'curly)
   ((not (= (logand attrs ATTR_UNDERLINE) 0)) 'single)
   (else 'none)))

(define (ae-emit-color-sgr! enc fg? c first-box)
  (let ((tag (color-tag c))
        (payload (color-payload c)))
    (ae-emit-sgr-param-sep! enc first-box)
    (cond
     ((= tag %color-tag-default)
      (ae-write-uint! enc (if fg? 39 49)))
     ((= tag %color-tag-ansi16)
      (if fg?
          (ae-write-uint! enc (if (< payload 8) (+ 30 payload) (+ 82 payload)))
          (ae-write-uint! enc (if (< payload 8) (+ 40 payload) (+ 92 payload)))))
     ((= tag %color-tag-ansi256)
      (ae-write-uint! enc (if fg? 38 48))
      (ae-write-u8! enc 59)
      (ae-write-u8! enc 53) ;; '5'
      (ae-write-u8! enc 59)
      (ae-write-uint! enc payload))
     (else ;; truecolor RGB
      (let ((r (logand (ash payload -16) #xff))
            (g (logand (ash payload -8) #xff))
            (b (logand payload #xff)))
        (ae-write-uint! enc (if fg? 38 48))
        (ae-write-u8! enc 59)
        (ae-write-u8! enc 50) ;; '2'
        (ae-write-u8! enc 59)
        (ae-write-uint! enc r)
        (ae-write-u8! enc 59)
        (ae-write-uint! enc g)
        (ae-write-u8! enc 59)
        (ae-write-uint! enc b))))))

(define (ae-emit-style-delta! enc cur-st next-st)
  (unless (= cur-st next-st)
    (let* ((ca (style-attrs cur-st))
           (na (style-attrs next-st))
           (removed (logand ca (lognot na)))
           (added (logand na (lognot ca)))
           (cfg (style-fg cur-st)) (nfg (style-fg next-st))
           (cbg (style-bg cur-st)) (nbg (style-bg next-st))
           (first-box (vector #t)))
      (if (= next-st %default-style)
          (begin
            (ae-emit-sgr-param-sep! enc first-box)
            (ae-write-u8! enc 48)) ;; "0"
          (let* ((need-reset? (not (= (logand removed (logior ATTR_BOLD ATTR_DIM)) 0)))
                 (cur-ul (effective-ul-kind ca))
                 (next-ul (effective-ul-kind na)))
            ;; Note: bold and dim share SGR 22 reset, so emit 22 only when neither remains or re-add.
            (let ((rem-after (if need-reset?
                                 (begin
                                   (ae-emit-sgr-param-sep! enc first-box)
                                   (ae-write-uint! enc 22)
                                   (logand removed (lognot (logior ATTR_BOLD ATTR_DIM))))
                                 removed))
                  (add-after (if need-reset?
                                 (logior added (logand na (logior ATTR_BOLD ATTR_DIM)))
                                 added)))
              (when (not (= (logand rem-after ATTR_ITALIC) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 23))
              (when (and (not (eq? cur-ul next-ul)) (eq? next-ul 'none))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 24))
              (when (not (= (logand rem-after ATTR_BLINK) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 25))
              (when (not (= (logand rem-after ATTR_REVERSE) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 27))
              (when (not (= (logand rem-after ATTR_STRIKETHROUGH) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 29))
              (when (not (= (logand add-after ATTR_BOLD) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 1))
              (when (not (= (logand add-after ATTR_DIM) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 2))
              (when (not (= (logand add-after ATTR_ITALIC) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 3))
              (when (not (eq? cur-ul next-ul))
                (cond
                 ((eq? next-ul 'curly)
                  (ae-emit-sgr-param-sep! enc first-box)
                  (ae-write-u8! enc 52) (ae-write-u8! enc 58) (ae-write-u8! enc 51)) ;; 4:3
                 ((eq? next-ul 'single)
                  (when (eq? cur-ul 'curly)
                    (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 24))
                  (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 4))))
              (when (not (= (logand add-after ATTR_BLINK) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 5))
              (when (not (= (logand add-after ATTR_REVERSE) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 7))
              (when (not (= (logand add-after ATTR_STRIKETHROUGH) 0))
                (ae-emit-sgr-param-sep! enc first-box) (ae-write-uint! enc 9))
              (when (not (= cfg nfg))
                (ae-emit-color-sgr! enc #t nfg first-box))
              (when (not (= cbg nbg))
                (ae-emit-color-sgr! enc #f nbg first-box)))))
      (when (not (vector-ref first-box 0))
        (ae-write-u8! enc 109))))) ;; 'm'

(define (ae-emit-cursor-shape! enc shape)
  (case shape
    ((block)     (ae-write-bv! enc %esc-shape-blk))
    ((underline) (ae-write-bv! enc %esc-shape-ul))
    ((bar)       (ae-write-bv! enc %esc-shape-bar))))

;;; ============================================================================
;;; 3. Full & Incremental Frame Presentation
;;; ============================================================================

(define* (ansi-present-surface! enc surf #:key (full? #f))
  (unless (ansi-encoder? enc)
    (raise-assertion-error 'ansi-present-surface!
                           (format #f "expected <ansi-encoder>, got ~s" enc)))
  (unless (text-surface? surf)
    (raise-assertion-error 'ansi-present-surface!
                           (format #f "expected <text-surface>, got ~s" surf)))
  (let* ((rows (surface-rows surf))
         (cols (surface-cols surf))
         (back (surface-back surf))
         (front (surface-front surf))
         (cmode (ansi-encoder-color-mode enc))
         (do-full? (or full?
                       (not (surface-front-valid? surf))
                       (not (eq? cmode (ae-presented-color-mode enc)))))
         (sync? (ansi-encoder-sync-output? enc))
         (cur-row (surface-cursor-row surf))
         (cur-col (surface-cursor-col surf))
         (eff-cur-row (if (> rows 0) (max 0 (min (- rows 1) cur-row)) 0))
         (eff-cur-col (if (> cols 0) (max 0 (min (- cols 1) cur-col)) 0))
         (cur-vis? (surface-cursor-visible? surf))
         (cur-shape (surface-cursor-shape surf))
         (cursor-changed? (or do-full?
                              (not (= cur-row (surface-front-cursor-row surf)))
                              (not (= cur-col (surface-front-cursor-col surf)))
                              (not (eq? cur-vis? (surface-front-cursor-visible? surf)))
                              (not (eq? cur-shape (surface-front-cursor-shape surf)))))
         (dirty-rows (ae-ensure-dirty-rows! enc rows))
         (any-dirty? do-full?))
    ;; Single-pass zero-rehash dirty-row pre-scan!
    (unless do-full?
      (do ((r 0 (+ r 1))) ((>= r rows))
        (if (surface-rows-equal? front back r)
            (u8vector-set! dirty-rows r 0)
            (begin
              (u8vector-set! dirty-rows r 1)
              (set! any-dirty? #t)))))
    (if (and (not any-dirty?) (not cursor-changed?))
        (begin
          (set-ae-last-byte-count! enc 0)
          #vu8())
        (begin
          (set-ae-pos! enc 0)
          (when sync?
            (ae-write-bv! enc %esc-sync-begin))
          (when any-dirty?
            (when (or do-full? (surface-front-cursor-visible? surf))
              (ae-write-bv! enc %esc-cur-hide))
            (if do-full?
                (ae-write-bv! enc %esc-clear-home)
                (ae-write-bv! enc %esc-sgr-reset))
            (let ((term-st %default-style)
                  (bcps (sg-cps back))
                  (bsts (sg-styles back))
                  (bws (sg-widths back))
                  (bcl (sg-clusters back)))
              (do ((r 0 (+ r 1))) ((>= r rows))
                (let ((row-dirty? (or do-full? (= (u8vector-ref dirty-rows r) 1))))
                  (when row-dirty?
                    (let* ((base (* r cols))
                           ;; Find dirty [c0 .. c1) span (expand across any touched multi-column cluster).
                           (c0 (if do-full?
                                   0
                                   (let lp ((c 0))
                                     (cond
                                      ((>= c cols) cols)
                                      ((surface-cells-equal? front back (+ base c)) (lp (+ c 1)))
                                      ((= (u8vector-ref bws (+ base c)) 0)
                                       (let back-lp ((k c))
                                         (if (and (> k 0) (= (u8vector-ref bws (+ base k)) 0))
                                             (back-lp (- k 1))
                                             k)))
                                      (else c)))))
                           (c1 (if do-full?
                                   cols
                                   (let lp ((c (- cols 1)))
                                     (cond
                                      ((< c c0) c0)
                                      ((surface-cells-equal? front back (+ base c)) (lp (- c 1)))
                                      (else
                                       (let ((w (u8vector-ref bws (+ base c))))
                                         (cond
                                          ((>= w 2) (min cols (+ c w)))
                                          ((= w 0)
                                           (let* ((lead (let back-lp ((k c))
                                                          (if (and (> k 0) (= (u8vector-ref bws (+ base k)) 0))
                                                              (back-lp (- k 1))
                                                              k)))
                                                  (lw (max 1 (u8vector-ref bws (+ base lead)))))
                                             (min cols (+ lead lw))))
                                          (else (+ c 1))))))))))
                      (when (< c0 c1)
                        (ae-emit-cup! enc r c0)
                        (let clp ((c c0))
                          (when (< c c1)
                            (let* ((idx (+ base c))
                                   (w (u8vector-ref bws idx)))
                              (if (= w 0)
                                  (clp (+ c 1))
                                  (let* ((qst (quantize-style (u64vector-ref bsts idx) cmode))
                                         (cp (u32vector-ref bcps idx)))
                                    (when (not (= term-st qst))
                                      (ae-emit-style-delta! enc term-st qst)
                                      (set! term-st qst))
                                    (if (not (= (logand cp %cell-cluster-bit) 0))
                                        (ae-write-bv! enc (vector-ref bcl (logand cp %cell-cluster-mask)))
                                        (ae-write-cp! enc cp))
                                    (clp (+ c w))))))))))))
              (when (not (= term-st %default-style))
                (ae-write-bv! enc %esc-sgr-reset))
              (ae-emit-cup! enc eff-cur-row eff-cur-col)))
          ;; When only cursor changed (no cell writes), emit unconditional absolute CUP.
          (when (and (not any-dirty?)
                     (or (not (= cur-row (surface-front-cursor-row surf)))
                         (not (= cur-col (surface-front-cursor-col surf)))))
            (ae-emit-cup! enc eff-cur-row eff-cur-col))
          (when (or do-full? (not (eq? cur-shape (surface-front-cursor-shape surf))))
            (ae-emit-cursor-shape! enc cur-shape))
          (if cur-vis?
              (when (or any-dirty? do-full? (not (surface-front-cursor-visible? surf)))
                (ae-write-bv! enc %esc-cur-show))
              (when (or do-full? (surface-front-cursor-visible? surf))
                (ae-write-bv! enc %esc-cur-hide)))
          (when sync?
            (ae-write-bv! enc %esc-sync-end))
          (surface-commit-back-to-front! surf)
          (set-ae-presented-color-mode! enc cmode)
          (let* ((len (ae-pos enc))
                 (out (make-bytevector len)))
            (bytevector-copy! (ae-buf enc) 0 out 0 len)
            (set-ae-last-byte-count! enc len)
            out)))))
