;;; guixmacs --- 60-bit Fixnum Packed Styles, Color Quantization & Theme (M2C-1)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Unboxed 60-bit fixnum style layout (0 bytes allocated on Guile 3.0.11 & 4.0 Whippet):
;;;   Bits  0..25 : Foreground color (2-bit tag + 24-bit payload)
;;;   Bits 26..51 : Background color (2-bit tag + 24-bit payload)
;;;   Bits 52..59 : Attribute bitmask (8 bits)
;;;
;;; Color tags (bits 0..1 of a 26-bit color word):
;;;   0 = default terminal color (payload = 0)
;;;   1 = ANSI-16 color index (0..15)
;;;   2 = ANSI-256 color index (0..255)
;;;   3 = 24-bit TrueColor RGB ((r << 16) | (g << 8) | b)
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs ui design)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs compose runtime)
  #:export (;; Color tags & constructors
            %color-tag-default
            %color-tag-ansi16
            %color-tag-ansi256
            %color-tag-rgb
            %color-mask
            color-default
            color-ansi16
            color-ansi256
            color-rgb
            color-hex
            color-tag
            color-payload
            color-default?
            color-rgb-channels
            ;; Attribute bitmasks (8 bits, stored at style bits 52..59)
            ATTR_NONE
            ATTR_BOLD
            ATTR_DIM
            ATTR_ITALIC
            ATTR_UNDERLINE
            ATTR_CURLY_UL
            ATTR_BLINK
            ATTR_REVERSE
            ATTR_STRIKETHROUGH
            ;; 60-bit packed style API
            %default-style
            style?
            make-style
            style-fg
            style-bg
            style-attrs
            style-with-fg
            style-with-bg
            style-with-attrs
            style-clear-attrs
            style-has-attr?
            style-merge
            ;; Color mode detection & quantization
            detect-color-mode
            rgb->ansi256
            ansi256->ansi16
            rgb->ansi16
            quantize-color
            quantize-style
            ;; Semantic theme & CompositionLocal
            <ui-theme>
            ui-theme?
            make-ui-theme
            ui-theme-name
            ui-theme-face-names
            ui-theme-capture-names
            theme-face
            theme-capture-style
            %dark-theme
            %light-theme
            %local-theme))

;;; ============================================================================
;;; 1. 26-bit Colors & 60-bit Fixnum Styles
;;; ============================================================================

(define %color-tag-default 0)
(define %color-tag-ansi16  1)
(define %color-tag-ansi256 2)
(define %color-tag-rgb     3)
(define %color-mask        #x3ffffff) ;; 26 bits
(define %style-fg-shift    0)
(define %style-bg-shift    26)
(define %style-attr-shift  52)
(define %style-attr-mask   #xff)
(define %style-all-mask    #x0fffffffffffffff) ;; 60 bits

(define ATTR_NONE          #x00)
(define ATTR_BOLD          #x01)
(define ATTR_DIM           #x02)
(define ATTR_ITALIC        #x04)
(define ATTR_UNDERLINE     #x08)
(define ATTR_CURLY_UL      #x10)
(define ATTR_BLINK         #x20)
(define ATTR_REVERSE       #x40)
(define ATTR_STRIKETHROUGH #x80)

(define color-default 0)
(define %default-style 0)

(define (assert-byte who val)
  (unless (and (integer? val) (exact? val) (>= val 0) (<= val 255))
    (raise-assertion-error who (format #f "expected exact integer in [0, 255], got ~s" val))))

(define-inlinable (color-tag c)
  (logand c 3))

(define-inlinable (color-payload c)
  (ash (logand c %color-mask) -2))

(define-inlinable (color-default? c)
  (= (logand c 3) 0))

(define (color-ansi16 idx)
  (unless (and (integer? idx) (exact? idx) (>= idx 0) (<= idx 15))
    (raise-assertion-error 'color-ansi16
                           (format #f "expected ANSI-16 index in [0, 15], got ~s" idx)))
  (logior %color-tag-ansi16 (ash idx 2)))

(define (color-ansi256 idx)
  (assert-byte 'color-ansi256 idx)
  (logior %color-tag-ansi256 (ash idx 2)))

(define (color-rgb r g b)
  (assert-byte 'color-rgb r)
  (assert-byte 'color-rgb g)
  (assert-byte 'color-rgb b)
  (logior %color-tag-rgb
          (ash (logior (ash r 16) (ash g 8) b) 2)))

(define (color-hex rgb24)
  (unless (and (integer? rgb24) (exact? rgb24) (>= rgb24 0) (<= rgb24 #xffffff))
    (raise-assertion-error 'color-hex
                           (format #f "expected 24-bit RGB integer in [0, #xffffff], got ~s" rgb24)))
  (logior %color-tag-rgb (ash rgb24 2)))

(define (color-rgb-channels c)
  (let ((p (color-payload c)))
    (values (logand (ash p -16) #xff)
            (logand (ash p -8) #xff)
            (logand p #xff))))

(define-inlinable (style? x)
  (and (integer? x) (exact? x) (>= x 0) (<= x %style-all-mask)))

(define* (make-style #:key (fg color-default) (bg color-default) (attrs 0))
  (logior (logand fg %color-mask)
          (ash (logand bg %color-mask) %style-bg-shift)
          (ash (logand attrs %style-attr-mask) %style-attr-shift)))

(define-inlinable (style-fg st)
  (logand st %color-mask))

(define-inlinable (style-bg st)
  (logand (ash st (- %style-bg-shift)) %color-mask))

(define-inlinable (style-attrs st)
  (logand (ash st (- %style-attr-shift)) %style-attr-mask))

(define-inlinable (style-with-fg st fg)
  (logior (logand st (lognot %color-mask))
          (logand fg %color-mask)))

(define-inlinable (style-with-bg st bg)
  (let ((mask (ash %color-mask %style-bg-shift)))
    (logior (logand st (lognot mask))
            (ash (logand bg %color-mask) %style-bg-shift))))

(define-inlinable (style-with-attrs st attrs)
  (logior st (ash (logand attrs %style-attr-mask) %style-attr-shift)))

(define-inlinable (style-clear-attrs st attrs)
  (logand st (lognot (ash (logand attrs %style-attr-mask) %style-attr-shift))))

(define-inlinable (style-has-attr? st attr)
  (not (= (logand (style-attrs st) attr) 0)))

(define-inlinable (style-merge base overlay)
  ;; Non-default fg/bg in overlay override base; attributes OR together.
  (let* ((ofg (style-fg overlay))
         (obg (style-bg overlay))
         (fg (if (color-default? ofg) (style-fg base) ofg))
         (bg (if (color-default? obg) (style-bg base) obg))
         (attrs (logior (style-attrs base) (style-attrs overlay))))
    (logior fg
            (ash bg %style-bg-shift)
            (ash attrs %style-attr-shift))))

;;; ============================================================================
;;; 2. Color Capability Detection & Perceptual Quantization
;;; ============================================================================

(define %ansi16-palette
  ;; Standard xterm 16-color RGB table for Euclidean distance quantization.
  #(#(0   0   0)
    #(128 0   0)
    #(0   128 0)
    #(128 128 0)
    #(0   0   128)
    #(128 0   128)
    #(0   128 128)
    #(192 192 192)
    #(128 128 128)
    #(255 0   0)
    #(0   255 0)
    #(255 255 0)
    #(0   0   255)
    #(255 0   255)
    #(0   255 255)
    #(255 255 255)))

(define %cube-levels #(0 95 135 175 215 255))

(define (dist2 r1 g1 b1 r2 g2 b2)
  ;; Redmean-weighted squared perceptual RGB distance (exact integer arithmetic).
  (let* ((dr (- r1 r2))
         (dg (- g1 g2))
         (db (- b1 b2))
         (rm (ash (+ r1 r2) -1)))
    (+ (ash (* (+ 512 rm) dr dr) -8)
       (* 4 dg dg)
       (ash (* (- 767 rm) db db) -8))))

(define (nearest-cube-index v)
  (cond
   ((< v 48)  0)
   ((< v 115) 1)
   ((< v 155) 2)
   ((< v 195) 3)
   ((< v 235) 4)
   (else      5)))

(define (rgb->ansi256 r g b)
  (let* ((ri (nearest-cube-index r))
         (gi (nearest-cube-index g))
         (bi (nearest-cube-index b))
         (cr (vector-ref %cube-levels ri))
         (cg (vector-ref %cube-levels gi))
         (cb (vector-ref %cube-levels bi))
         (c-idx (+ 16 (* 36 ri) (* 6 gi) bi))
         (c-d2 (dist2 r g b cr cg cb))
         (avg (quotient (+ r g b) 3))
         (gk (max 0 (min 23 (quotient (+ (- avg 8) 5) 10))))
         (gv (+ 8 (* 10 gk)))
         (g-idx (+ 232 gk))
         (g-d2 (dist2 r g b gv gv gv)))
    (if (< g-d2 c-d2) g-idx c-idx)))

(define (ansi256->rgb idx)
  (cond
   ((< idx 16)
    (let ((v (vector-ref %ansi16-palette idx)))
      (values (vector-ref v 0) (vector-ref v 1) (vector-ref v 2))))
   ((< idx 232)
    (let* ((n (- idx 16))
           (ri (quotient n 36))
           (rem (remainder n 36))
           (gi (quotient rem 6))
           (bi (remainder rem 6)))
      (values (vector-ref %cube-levels ri)
              (vector-ref %cube-levels gi)
              (vector-ref %cube-levels bi))))
   (else
    (let ((gv (+ 8 (* 10 (- idx 232)))))
      (values gv gv gv)))))

(define (rgb->ansi16 r g b)
  (let loop ((i 1)
             (best 0)
             (best-d2 (let ((v (vector-ref %ansi16-palette 0)))
                        (dist2 r g b (vector-ref v 0) (vector-ref v 1) (vector-ref v 2)))))
    (if (>= i 16)
        best
        (let* ((v (vector-ref %ansi16-palette i))
               (d2 (dist2 r g b (vector-ref v 0) (vector-ref v 1) (vector-ref v 2))))
          (if (< d2 best-d2)
              (loop (+ i 1) i d2)
              (loop (+ i 1) best best-d2))))))

(define (ansi256->ansi16 idx)
  (if (< idx 16)
      idx
      (call-with-values (lambda () (ansi256->rgb idx))
        rgb->ansi16)))

(define (quantize-color c color-mode)
  (let ((tag (color-tag c)))
    (cond
     ((= tag %color-tag-default) color-default)
     ((eq? color-mode 'no-color) color-default)
     ((eq? color-mode 'truecolor) c)
     ((eq? color-mode 'ansi256)
      (if (= tag %color-tag-rgb)
          (call-with-values (lambda () (color-rgb-channels c))
            (lambda (r g b) (color-ansi256 (rgb->ansi256 r g b))))
          c))
     ((eq? color-mode 'ansi16)
      (cond
       ((= tag %color-tag-ansi16) c)
       ((= tag %color-tag-ansi256) (color-ansi16 (ansi256->ansi16 (color-payload c))))
       (else
        (call-with-values (lambda () (color-rgb-channels c))
          (lambda (r g b) (color-ansi16 (rgb->ansi16 r g b)))))))
     (else
      (raise-assertion-error 'quantize-color
                             (format #f "unknown color-mode ~s" color-mode))))))

(define (quantize-style st color-mode)
  (cond
   ((eq? color-mode 'truecolor) st)
   ((eq? color-mode 'no-color)
    ;; Strip fg/bg colors while preserving typographic attributes (bold, italic, underline, etc.).
    (ash (style-attrs st) %style-attr-shift))
   (else
    (let* ((fg (quantize-color (style-fg st) color-mode))
           (bg (quantize-color (style-bg st) color-mode))
           (attrs (if (eq? color-mode 'ansi16)
                      ;; Fold curly underline to regular underline on ANSI-16 terminals.
                      (let ((a (style-attrs st)))
                        (if (not (= (logand a ATTR_CURLY_UL) 0))
                            (logior (logand a (lognot ATTR_CURLY_UL)) ATTR_UNDERLINE)
                            a))
                      (style-attrs st))))
      (logior fg
              (ash bg %style-bg-shift)
              (ash attrs %style-attr-shift))))))

(define* (detect-color-mode #:key (env-lookup getenv))
  (let ((no-color (env-lookup "NO_COLOR")))
    (if (and (string? no-color) (> (string-length no-color) 0))
        'no-color
        (let* ((ct (env-lookup "COLORTERM"))
               (ct-lc (and (string? ct) (string-downcase ct)))
               (term (env-lookup "TERM"))
               (term-lc (and (string? term) (string-downcase term))))
          (cond
           ((and ct-lc (or (string=? ct-lc "truecolor")
                           (string=? ct-lc "24bit")))
            'truecolor)
           ((and term-lc (string=? term-lc "dumb"))
            'no-color)
           ((and term-lc
                 (or (string-contains term-lc "kitty")
                     (string-prefix? "foot" term-lc)
                     (string-contains term-lc "wezterm")
                     (string-contains term-lc "alacritty")
                     (string-contains term-lc "ghostty")))
            'truecolor)
           ((and term-lc (string-contains term-lc "256color"))
            'ansi256)
           (else 'ansi16))))))

;;; ============================================================================
;;; 3. Semantic <ui-theme>, Tree-Sitter Highlights & %local-theme
;;; ============================================================================

(define-hot-record-type <ui-theme>
  (%make-ui-theme name faces-ht captures-ht)
  ui-theme?
  (name        ui-theme-name)
  (faces-ht    ut-faces-ht)
  (captures-ht ut-captures-ht))

(define (make-ui-theme name faces-alist captures-alist)
  (unless (symbol? name)
    (raise-assertion-error 'make-ui-theme (format #f "expected symbol name, got ~s" name)))
  (let ((fht (make-hash-table 32))
        (cht (make-hash-table 32)))
    (for-each (lambda (p) (hashq-set! fht (car p) (cdr p))) faces-alist)
    (for-each (lambda (p) (hash-set! cht (car p) (cdr p))) captures-alist)
    (%make-ui-theme name fht cht)))

(define (ui-theme-face-names theme)
  (unless (ui-theme? theme)
    (raise-assertion-error 'ui-theme-face-names (format #f "expected <ui-theme>, got ~s" theme)))
  (sort (hash-map->list (lambda (k _v) k) (ut-faces-ht theme))
        (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))

(define (ui-theme-capture-names theme)
  (unless (ui-theme? theme)
    (raise-assertion-error 'ui-theme-capture-names (format #f "expected <ui-theme>, got ~s" theme)))
  (sort (hash-map->list (lambda (k _v) k) (ut-captures-ht theme)) string<?))

(define* (theme-face theme name #:optional (default %default-style))
  (unless (ui-theme? theme)
    (raise-assertion-error 'theme-face (format #f "expected <ui-theme>, got ~s" theme)))
  (or (hashq-ref (ut-faces-ht theme) name) default))

(define* (theme-capture-style theme capture-name #:optional (default %default-style))
  ;; Supports hierarchical dot-prefix fallback: "function.builtin" -> "function".
  (unless (ui-theme? theme)
    (raise-assertion-error 'theme-capture-style (format #f "expected <ui-theme>, got ~s" theme)))
  (let ((cht (ut-captures-ht theme)))
    (let loop ((name capture-name))
      (let ((hit (hash-ref cht name)))
        (cond
         (hit hit)
         (else
          (let ((dot (string-rindex name #\.)))
            (if (and dot (> dot 0))
                (loop (substring name 0 dot))
                default))))))))

(define-once %dark-theme
  (make-ui-theme
   'dark
   `((default           . ,(make-style #:fg (color-hex #xd8dee9) #:bg (color-hex #x1e222a)))
     (region            . ,(make-style #:bg (color-hex #x3b4252)))
     (cursor-line       . ,(make-style #:bg (color-hex #x282c34)))
     (status-active     . ,(make-style #:fg (color-hex #x1e222a) #:bg (color-hex #x88c0d0) #:attrs ATTR_BOLD))
     (status-inactive   . ,(make-style #:fg (color-hex #x9aa5b1) #:bg (color-hex #x2e3440)))
     (border            . ,(make-style #:fg (color-hex #x4c566a)))
     (border-focused    . ,(make-style #:fg (color-hex #x88c0d0) #:attrs ATTR_BOLD))
     (minibuffer-prompt . ,(make-style #:fg (color-hex #x81a1c1) #:attrs ATTR_BOLD))
     (line-number       . ,(make-style #:fg (color-hex #x4c566a)))
     (error             . ,(make-style #:fg (color-hex #xbf616a) #:attrs (logior ATTR_BOLD ATTR_CURLY_UL)))
     (warning           . ,(make-style #:fg (color-hex #xebcb8b) #:attrs ATTR_BOLD))
     (info              . ,(make-style #:fg (color-hex #x88c0d0)))
     (raw-byte-badge    . ,(make-style #:fg (color-hex #xebcb8b) #:bg (color-hex #x4c3743) #:attrs ATTR_BOLD)))
   `(("comment"            . ,(make-style #:fg (color-hex #x616e88) #:attrs ATTR_ITALIC))
     ("string"             . ,(make-style #:fg (color-hex #xa3be8c)))
     ("string.special"     . ,(make-style #:fg (color-hex #x8fbcbb)))
     ("number"             . ,(make-style #:fg (color-hex #xb48ead)))
     ("constant"           . ,(make-style #:fg (color-hex #xd08770)))
     ("constant.builtin"   . ,(make-style #:fg (color-hex #xd08770) #:attrs ATTR_BOLD))
     ("keyword"            . ,(make-style #:fg (color-hex #x81a1c1) #:attrs ATTR_BOLD))
     ("operator"           . ,(make-style #:fg (color-hex #x81a1c1)))
     ("function"           . ,(make-style #:fg (color-hex #x88c0d0)))
     ("function.builtin"   . ,(make-style #:fg (color-hex #x8fbcbb)))
     ("function.special"   . ,(make-style #:fg (color-hex #xb48ead)))
     ("type"               . ,(make-style #:fg (color-hex #xebcb8b)))
     ("variable"           . ,(make-style #:fg (color-hex #xd8dee9)))
     ("variable.parameter" . ,(make-style #:fg (color-hex #xe5e9f0) #:attrs ATTR_ITALIC))
     ("property"           . ,(make-style #:fg (color-hex #x8fbcbb)))
     ("punctuation"        . ,(make-style #:fg (color-hex #x9aa5b1)))
     ("punctuation.bracket" . ,(make-style #:fg (color-hex #x88c0d0)))
     ("delimiter"          . ,(make-style #:fg (color-hex #x9aa5b1)))
     ("escape"             . ,(make-style #:fg (color-hex #xebcb8b)))
     ("label"              . ,(make-style #:fg (color-hex #xd08770))))))

(define-once %light-theme
  (make-ui-theme
   'light
   `((default           . ,(make-style #:fg (color-hex #x2e3440) #:bg (color-hex #xfcfcfd)))
     (region            . ,(make-style #:bg (color-hex #xd8dee9)))
     (cursor-line       . ,(make-style #:bg (color-hex #xeff1f5)))
     (status-active     . ,(make-style #:fg (color-hex #xfcfcfd) #:bg (color-hex #x4c7899) #:attrs ATTR_BOLD))
     (status-inactive   . ,(make-style #:fg (color-hex #x4c566a) #:bg (color-hex #xe5e9f0)))
     (border            . ,(make-style #:fg (color-hex #xabb2bf)))
     (border-focused    . ,(make-style #:fg (color-hex #x4c7899) #:attrs ATTR_BOLD))
     (minibuffer-prompt . ,(make-style #:fg (color-hex #x4c7899) #:attrs ATTR_BOLD))
     (line-number       . ,(make-style #:fg (color-hex #x9aa5b1)))
     (error             . ,(make-style #:fg (color-hex #xbf3f4a) #:attrs (logior ATTR_BOLD ATTR_CURLY_UL)))
     (warning           . ,(make-style #:fg (color-hex #xa66d00) #:attrs ATTR_BOLD))
     (info              . ,(make-style #:fg (color-hex #x4c7899)))
     (raw-byte-badge    . ,(make-style #:fg (color-hex #x7a2e00) #:bg (color-hex #xffe8c2) #:attrs ATTR_BOLD)))
   `(("comment"            . ,(make-style #:fg (color-hex #x7a869a) #:attrs ATTR_ITALIC))
     ("string"             . ,(make-style #:fg (color-hex #x3d7a37)))
     ("number"             . ,(make-style #:fg (color-hex #x7b4e8d)))
     ("constant"           . ,(make-style #:fg (color-hex #xa6532a)))
     ("keyword"            . ,(make-style #:fg (color-hex #x3b5998) #:attrs ATTR_BOLD))
     ("operator"           . ,(make-style #:fg (color-hex #x3b5998)))
     ("function"           . ,(make-style #:fg (color-hex #x246b8e)))
     ("type"               . ,(make-style #:fg (color-hex #x8a6508)))
     ("variable"           . ,(make-style #:fg (color-hex #x2e3440)))
     ("punctuation"        . ,(make-style #:fg (color-hex #x667085)))
     ("escape"             . ,(make-style #:fg (color-hex #x8a6508))))))

(define-once %local-theme
  (make-composition-local (lambda () %dark-theme) #:name 'theme))
