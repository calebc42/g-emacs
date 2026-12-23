;;; guixmacs --- 5-Stage Incremental DisplayMap Pipeline (Inlay -> Fold -> Tab -> Wrap -> Block)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Milestone 1D + Slice H5 hardening over (guixmacs sumtree),
;;; (guixmacs rope), and (guixmacs buffer):
;;;   Stage 1: InlayMap  — virtual inline hints/annotations ('before / 'after)
;;;   Stage 2: FoldMap   — collapsible intra-line & multi-line regions (nested/overlap merging)
;;;   Stage 3: TabMap    — tab-stop expansion (buffer, inlays, fold placeholders, virtual blocks)
;;;   Stage 4: WrapMap   — soft-wrapping driven by pluggable measure-line-fn
;;;   Stage 5: BlockMap  — virtual 'above / 'below inter-line blocks
;;;
;;; Rows are stored as relative <raw-display-row> items in a persistent B+ SumTree
;;; summarized by an associative 6-slot relative monoid:
;;;   #(display-rows content-rows byte-span buf-row-span max-cols max-rel-upper-key)
;;; enabling O(log R + ΔL) incremental splicing on buffer edits via `buffer-deltas-since',
;;; O(log R) bidirectional buffer-byte/point <-> display-point translation (byte-exact
;;; even on raw 0x80..0xFF bytes), and O(log R + K) on-demand viewport materialization.
;;; INV-B5: zero eager (fibers ...) or (system repl ...) imports.

(define-module (guixmacs display-map)
  #:use-module (srfi srfi-1)
  #:use-module (srfi srfi-4)
  #:use-module (srfi srfi-9)
  #:use-module (srfi srfi-9 gnu)
  #:use-module (srfi srfi-11)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs sumtree)
  #:use-module (guixmacs rope)
  #:use-module (guixmacs buffer)
  #:export (;; Display coordinates
            <display-point>
            make-display-point
            display-point?
            display-point-row
            display-point-col
            display-point=?
            display-point<?
            ;; Stage 1: Inlays
            <inlay>
            inlay?
            inlay-id
            inlay-anchor
            inlay-text
            inlay-side
            inlay-kind
            display-map-add-inlay!
            display-map-remove-inlay!
            display-map-clear-inlays!
            display-map-inlays
            ;; Stage 2: Folds
            <fold-range>
            fold-range?
            fold-range-id
            fold-range-start-anchor
            fold-range-end-anchor
            fold-range-placeholder
            display-map-fold!
            display-map-unfold!
            display-map-clear-folds!
            display-map-folds
            ;; Stage 3 & 4: Tabs, Wraps & Pluggable Measurement
            default-terminal-char-width
            default-measure-line-fn
            display-map-tab-width
            display-map-set-tab-width!
            display-map-wrap-width
            display-map-set-wrap-width!
            display-map-measure-line-fn
            display-map-set-measure-line-fn!
            ;; Stage 5: Virtual Blocks
            <block-decoration>
            block-decoration?
            block-decoration-id
            block-decoration-anchor
            block-decoration-placement
            block-decoration-render-lines
            display-map-add-block!
            display-map-remove-block!
            display-map-clear-blocks!
            display-map-blocks
            ;; Segments, Rows, Snapshots & DisplayMap
            <display-segment>
            display-segment?
            display-segment-kind
            display-segment-text
            display-segment-buffer-start-byte
            display-segment-buffer-end-byte
            display-segment-display-start-col
            display-segment-display-end-col
            display-segment-meta
            <display-row>
            display-row?
            display-row-index
            display-row-kind
            display-row-buffer-row
            display-row-buffer-start-byte
            display-row-buffer-end-byte
            display-row-display-cols
            display-row-segments
            display-row-text
            <display-snapshot>
            display-snapshot?
            display-snapshot-buffer-snapshot
            display-snapshot-row-count
            display-snapshot-max-cols
            display-snapshot-tab-width
            display-snapshot-wrap-width
            display-snapshot-rows-sumtree
            display-snapshot-row-at
            display-snapshot-rows
            display-map-lines
            <display-map>
            display-map?
            make-display-map
            display-map-buffer
            display-map-snapshot
            ;; Bidirectional O(log R) coordinate transforms
            buffer-byte->display-point
            display-point->buffer-byte
            buffer-point->display-point
            display-point->buffer-point))

;;; ============================================================================
;;; 1. Validation, UTF-8 / Raw-Byte Offset Decoding & Pluggable Measurement
;;; ============================================================================

(define (assert-single-line-string who name s)
  "Validate that S is a single-line virtual text string free of NUL, newline,
carriage return, ESC, and all C0/C1 control characters (allowing `#\\tab')."
  (unless (string? s)
    (raise-assertion-error who (format #f "~a must be a string, got ~s" name s)))
  (let ((len (string-length s)))
    (let loop ((i 0))
      (when (< i len)
        (let ((cp (char->integer (string-ref s i))))
          (when (or (and (< cp #x20) (not (= cp #x09)))
                    (and (>= cp #x7F) (< cp #xA0)))
            (raise-assertion-error
             who
             (format #f "~a contains forbidden control character U+~a"
                     name (number->string cp 16))))
          (loop (+ i 1)))))))

(define (assert-non-neg-int who name v)
  (unless (and (integer? v) (exact? v) (>= v 0))
    (raise-assertion-error who (format #f "~a must be a non-negative exact integer, got ~s"
                                       name v))))

(define (assert-pos-int who name v)
  (unless (and (integer? v) (exact? v) (>= v 1))
    (raise-assertion-error who (format #f "~a must be a positive exact integer, got ~s"
                                       name v))))

(define (assert-anchor-belongs-to-dmap who dmap anc)
  (unless (anchor? anc)
    (raise-assertion-error who (format #f "expected <anchor>, got ~s" anc)))
  (let ((abid (anchor-buffer-id anc))
        (dbid (buffer-id (display-map-buffer dmap))))
    (when (and abid (not (= abid dbid)))
      (raise-assertion-error
       who
       (format #f "anchor belongs to buffer ~a, expected buffer ~a" abid dbid)))))

(define (char-utf8-byte-length ch)
  (let ((cp (char->integer ch)))
    (cond
     ((<= cp #x7F) 1)
     ((<= cp #x7FF) 2)
     ((<= cp #xFFFF) 3)
     (else 4))))

(define (string-prefix-utf8-bytes s char-count)
  (let loop ((i 0) (acc 0))
    (if (>= i char-count)
        acc
        (loop (+ i 1) (+ acc (char-utf8-byte-length (string-ref s i)))))))

(define (string-bytes->char-index s target-bytes)
  (let ((len (string-length s)))
    (let loop ((i 0) (acc 0))
      (if (or (>= i len) (>= acc target-bytes))
          i
          (let ((next (+ acc (char-utf8-byte-length (string-ref s i)))))
            (if (> next target-bytes)
                i
                (loop (+ i 1) next)))))))

;; Lossless RFC 3629 bytevector decoder matching chunk.c:307-321:
;;   - Valid 1..4-byte UTF-8 sequence -> 1 codepoint advancing step_len bytes.
;;   - Invalid raw byte (0x80..0xFF)  -> 1 U+FFFD advancing exactly 1 raw byte.
;; Returns (values decoded-string offsets-u32) where offsets-u32 has length
;; (+ (string-length decoded-string) 1) with offsets[0] = 0 and offsets[n] = bv-len.
(define (decode-bv-with-byte-offsets bv)
  (let* ((len (bytevector-length bv))
         (chars-rev '())
         (offs-rev '()))
    (let loop ((i 0) (nchars 0))
      (if (>= i len)
          (let* ((s (make-string nchars))
                 (offs (make-u32vector (+ nchars 1) 0)))
            (u32vector-set! offs nchars len)
            (let fill ((idx (- nchars 1)) (cs chars-rev) (os offs-rev))
              (when (>= idx 0)
                (string-set! s idx (car cs))
                (u32vector-set! offs idx (car os))
                (fill (- idx 1) (cdr cs) (cdr os))))
            (values s offs))
          (let ((b0 (bytevector-u8-ref bv i)))
            (cond
             ((< b0 #x80)
              (set! chars-rev (cons (integer->char b0) chars-rev))
              (set! offs-rev (cons i offs-rev))
              (loop (+ i 1) (+ nchars 1)))
             ((and (>= b0 #xC2) (<= b0 #xDF) (< (+ i 1) len))
              (let ((b1 (bytevector-u8-ref bv (+ i 1))))
                (if (= (logand b1 #xC0) #x80)
                    (let ((cp (logior (ash (logand b0 #x1F) 6) (logand b1 #x3F))))
                      (set! chars-rev (cons (integer->char cp) chars-rev))
                      (set! offs-rev (cons i offs-rev))
                      (loop (+ i 2) (+ nchars 1)))
                    (begin
                      (set! chars-rev (cons #\xFFFD chars-rev))
                      (set! offs-rev (cons i offs-rev))
                      (loop (+ i 1) (+ nchars 1))))))
             ((and (>= b0 #xE0) (<= b0 #xEF) (< (+ i 2) len))
              (let* ((b1 (bytevector-u8-ref bv (+ i 1)))
                     (b2 (bytevector-u8-ref bv (+ i 2)))
                     (lo1 (if (= b0 #xE0) #xA0 #x80))
                     (hi1 (if (= b0 #xED) #x9F #xBF)))
                (if (and (>= b1 lo1) (<= b1 hi1) (= (logand b2 #xC0) #x80))
                    (let ((cp (logior (ash (logand b0 #x0F) 12)
                                      (ash (logand b1 #x3F) 6)
                                      (logand b2 #x3F))))
                      (set! chars-rev (cons (integer->char cp) chars-rev))
                      (set! offs-rev (cons i offs-rev))
                      (loop (+ i 3) (+ nchars 1)))
                    (begin
                      (set! chars-rev (cons #\xFFFD chars-rev))
                      (set! offs-rev (cons i offs-rev))
                      (loop (+ i 1) (+ nchars 1))))))
             ((and (>= b0 #xF0) (<= b0 #xF4) (< (+ i 3) len))
              (let* ((b1 (bytevector-u8-ref bv (+ i 1)))
                     (b2 (bytevector-u8-ref bv (+ i 2)))
                     (b3 (bytevector-u8-ref bv (+ i 3)))
                     (lo1 (if (= b0 #xF0) #x90 #x80))
                     (hi1 (if (= b0 #xF4) #x8F #xBF)))
                (if (and (>= b1 lo1) (<= b1 hi1)
                         (= (logand b2 #xC0) #x80)
                         (= (logand b3 #xC0) #x80))
                    (let ((cp (logior (ash (logand b0 #x07) 18)
                                      (ash (logand b1 #x3F) 12)
                                      (ash (logand b2 #x3F) 6)
                                      (logand b3 #x3F))))
                      (set! chars-rev (cons (integer->char cp) chars-rev))
                      (set! offs-rev (cons i offs-rev))
                      (loop (+ i 4) (+ nchars 1)))
                    (begin
                      (set! chars-rev (cons #\xFFFD chars-rev))
                      (set! offs-rev (cons i offs-rev))
                      (loop (+ i 1) (+ nchars 1))))))
             (else
              (set! chars-rev (cons #\xFFFD chars-rev))
              (set! offs-rev (cons i offs-rev))
              (loop (+ i 1) (+ nchars 1)))))))))

(define (slice-raw-offsets offs start-char end-char)
  "Rebase raw-byte offsets u32vector slice `[START-CHAR .. END-CHAR]' to start at 0."
  (and offs
       (let* ((cnt (- end-char start-char))
              (base (u32vector-ref offs start-char))
              (out (make-u32vector (+ cnt 1) 0)))
         (do ((k 0 (+ k 1))) ((> k cnt) out)
           (u32vector-set! out k (- (u32vector-ref offs (+ start-char k)) base))))))

(define (raw-offsets-bytes->char-index offs target-rel-byte)
  "Binary search cumulative u32vector OFFS for the greatest char index `i` with
`offs[i] <= target-rel-byte` (clamped to `[0 .. nchars]`)."
  (let ((nchars (- (u32vector-length offs) 1)))
    (cond
     ((<= target-rel-byte 0) 0)
     ((>= target-rel-byte (u32vector-ref offs nchars)) nchars)
     (else
      (let loop ((lo 0) (hi nchars))
        (if (>= lo hi)
            lo
            (let* ((mid (ash (+ lo hi 1) -1))
                   (v (u32vector-ref offs mid)))
              (if (<= v target-rel-byte)
                  (loop mid hi)
                  (loop lo (- mid 1))))))))))

(define (slice-rope-text-and-offsets rope start-byte end-byte has-raw?)
  "Slice `[START-BYTE .. END-BYTE)' from ROPE. Returns `(values text raw-offsets-or-#f)'."
  (if has-raw?
      (decode-bv-with-byte-offsets (rope-slice->bytevector rope start-byte end-byte))
      (values (rope-slice->string rope start-byte end-byte #:lossy? #t) #f)))

(define (codepoint-terminal-width cp)
  (cond
   ;; NUL, C0/C1 controls
   ((or (= cp 0) (< cp #x20) (and (>= cp #x7F) (< cp #xA0))) 0)
   ;; Combining diacritical & zero-width marks
   ((or (and (>= cp #x0300) (<= cp #x036F))
        (and (>= cp #x1AB0) (<= cp #x1AFF))
        (and (>= cp #x1DC0) (<= cp #x1DFF))
        (and (>= cp #x200B) (<= cp #x200F))
        (and (>= cp #x20D0) (<= cp #x20FF))
        (and (>= cp #xFE00) (<= cp #xFE0F))
        (and (>= cp #xFE20) (<= cp #xFE2F)))
    0)
   ;; East Asian Wide / Fullwidth & Astral Emoji
   ((or (and (>= cp #x1100) (<= cp #x115F))
        (= cp #x2329) (= cp #x232A)
        (and (>= cp #x2E80) (<= cp #x303E))
        (and (>= cp #x3040) (<= cp #xA4CF))
        (and (>= cp #xAC00) (<= cp #xD7A3))
        (and (>= cp #xF900) (<= cp #xFAFF))
        (and (>= cp #xFE10) (<= cp #xFE19))
        (and (>= cp #xFE30) (<= cp #xFE6F))
        (and (>= cp #xFF00) (<= cp #xFF60))
        (and (>= cp #xFFE0) (<= cp #xFFE6))
        (and (>= cp #x1F000) (<= cp #x1FAFF))
        (and (>= cp #x20000) (<= cp #x3FFFD)))
    2)
   (else 1)))

(define (default-terminal-char-width ch)
  "Return terminal cell width (0, 1, or 2) for Unicode character CH."
  (codepoint-terminal-width (char->integer ch)))

(define (default-measure-line-fn text start-col max-width)
  "Default monospace/terminal `measure-line-fn'.
Returns `(values fit-char-count end-col)' for TEXT starting at START-COL under MAX-WIDTH
(`#f' means unlimited)."
  (let ((len (string-length text)))
    (if (not max-width)
        (let loop ((i 0) (col start-col))
          (if (>= i len)
              (values len col)
              (loop (+ i 1) (+ col (default-terminal-char-width (string-ref text i))))))
        (let loop ((i 0) (col start-col))
          (if (>= i len)
              (values len col)
              (let* ((w (default-terminal-char-width (string-ref text i)))
                     (next-col (+ col w)))
                (if (<= next-col max-width)
                    (loop (+ i 1) next-col)
                    (values i col))))))))

(define (measure-consume-one-grapheme measure-fn text start-col)
  "Consume at least 1 base character plus any trailing 0-width combining marks from TEXT
when `measure-fn' returned 0 fit chars at START-COL == 0 (anti-stall guarantee)."
  (let ((len (string-length text)))
    (if (= len 0)
        (values 0 start-col)
        (let* ((base-end
                (let loop ((i 1))
                  (if (and (< i len)
                           (= (default-terminal-char-width (string-ref text i)) 0))
                      (loop (+ i 1))
                      i)))
               (sub (substring text 0 base-end)))
          (call-with-values
            (lambda () (measure-fn sub start-col #f))
            (lambda (_n end-col)
              (values base-end end-col)))))))

;;; ============================================================================
;;; 2. Records (<display-point>, Decorations, <display-segment>, <display-row>)
;;; ============================================================================

(define-hot-record-type <display-point>
  (%make-display-point row col)
  display-point?
  (row display-point-row)
  (col display-point-col))

(set-record-type-printer!
 <display-point>
 (lambda (p port)
   (format port "#<display-point ~a:~a>"
           (display-point-row p)
           (display-point-col p))))

(define (make-display-point row col)
  (assert-non-neg-int 'make-display-point "row" row)
  (assert-non-neg-int 'make-display-point "col" col)
  (%make-display-point row col))

(define (display-point=? a b)
  (unless (and (display-point? a) (display-point? b))
    (raise-assertion-error 'display-point=? "expected two <display-point> values"))
  (and (= (display-point-row a) (display-point-row b))
       (= (display-point-col a) (display-point-col b))))

(define (display-point<? a b)
  (unless (and (display-point? a) (display-point? b))
    (raise-assertion-error 'display-point<? "expected two <display-point> values"))
  (let ((ra (display-point-row a))
        (rb (display-point-row b)))
    (or (< ra rb)
        (and (= ra rb)
             (< (display-point-col a) (display-point-col b))))))

(define-hot-record-type <inlay>
  (%make-inlay id anchor text side kind)
  inlay?
  (id inlay-id)
  (anchor inlay-anchor)
  (text inlay-text)
  (side inlay-side)
  (kind inlay-kind))

(set-record-type-printer!
 <inlay>
 (lambda (inl port)
   (format port "#<inlay id=~a ~a ~s>"
           (inlay-id inl)
           (inlay-side inl)
           (inlay-text inl))))

(define-hot-record-type <fold-range>
  (%make-fold-range id start-anchor end-anchor placeholder)
  fold-range?
  (id fold-range-id)
  (start-anchor fold-range-start-anchor)
  (end-anchor fold-range-end-anchor)
  (placeholder fold-range-placeholder))

(set-record-type-printer!
 <fold-range>
 (lambda (fr port)
   (format port "#<fold-range id=~a ~s>"
           (fold-range-id fr)
           (fold-range-placeholder fr))))

(define-hot-record-type <block-decoration>
  (%make-block-decoration id anchor placement render-lines)
  block-decoration?
  (id block-decoration-id)
  (anchor block-decoration-anchor)
  (placement block-decoration-placement)
  (render-lines block-decoration-render-lines))

(set-record-type-printer!
 <block-decoration>
 (lambda (blk port)
   (format port "#<block-decoration id=~a ~a>"
           (block-decoration-id blk)
           (block-decoration-placement blk))))

(define-hot-record-type <display-segment>
  (%make-display-segment kind text b-start b-end c-start c-end meta raw-offsets)
  display-segment?
  (kind display-segment-kind)
  (text display-segment-text)
  (b-start display-segment-buffer-start-byte)
  (b-end display-segment-buffer-end-byte)
  (c-start display-segment-display-start-col)
  (c-end display-segment-display-end-col)
  (meta display-segment-meta)
  (raw-offsets %display-segment-raw-offsets))

(set-record-type-printer!
 <display-segment>
 (lambda (s port)
   (format port "#<display-segment ~a [~a..~a) cols=[~a..~a) ~s>"
           (display-segment-kind s)
           (display-segment-buffer-start-byte s)
           (display-segment-buffer-end-byte s)
           (display-segment-display-start-col s)
           (display-segment-display-end-col s)
           (display-segment-text s))))

(define-hot-record-type <display-row>
  (%make-display-row index kind buffer-row b-start b-end display-cols segments)
  display-row?
  (index display-row-index)
  (kind display-row-kind)
  (buffer-row display-row-buffer-row)
  (b-start display-row-buffer-start-byte)
  (b-end display-row-buffer-end-byte)
  (display-cols display-row-display-cols)
  (segments display-row-segments))

(set-record-type-printer!
 <display-row>
 (lambda (r port)
   (format port "#<display-row #~a ~a buf-row=~a [~a..~a] cols=~a>"
           (display-row-index r)
           (display-row-kind r)
           (display-row-buffer-row r)
           (display-row-buffer-start-byte r)
           (display-row-buffer-end-byte r)
           (display-row-display-cols r))))

(define (display-row-text row)
  (unless (display-row? row)
    (raise-assertion-error 'display-row-text
                           (format #f "expected <display-row>, got ~s" row)))
  (apply string-append (map display-segment-text (display-row-segments row))))

;;; ============================================================================
;;; 3. Relative <raw-display-row> & Associative 6-Slot SumTree Monoid (D-02)
;;; ============================================================================

;; Stored in display-snapshot-rows-sumtree so unchanged prefix & suffix rows
;; require ZERO renumbering or text copying on incremental edits.
;;
;; raw-segs is either:
;;   - #f: compact plain single-segment 'buffer row [0 .. rel-b-end) cols [0 .. display-cols)
;;         (or empty line when rel-b-end == 0); materialized lazily from <rope>.
;;   - list of raw segment vectors: #(kind text-or-#f rel-b0 rel-b1 c0 c1 meta)
;;     where 'buffer segments store text-or-#f = #f (lazily sliced from <rope>).
(define-hot-record-type <raw-display-row>
  (%make-raw-display-row kind rel-buf-row rel-b-start rel-b-end
                         byte-advance buf-row-advance display-cols
                         raw-segs owns-end-inclusive?)
  raw-display-row?
  (kind raw-row-kind)
  (rel-buf-row raw-row-rel-buf-row)
  (rel-b-start raw-row-rel-b-start)
  (rel-b-end raw-row-rel-b-end)
  (byte-advance raw-row-byte-advance)
  (buf-row-advance raw-row-buf-row-advance)
  (display-cols raw-row-display-cols)
  (raw-segs raw-row-segs)
  (owns-end-inclusive? raw-row-owns-end-inclusive?))

;; Summary vector: #(display-rows content-rows byte-span buf-row-span max-cols max-rel-upper-key)
;; Identity:       #(0            0            0         0            0        -1)
(define %empty-row-summary (vector 0 0 0 0 0 -1))

(define (row-summary-add a b)
  (let* ((a-bspan (vector-ref a 2))
         (a-key (vector-ref a 5))
         (b-key (vector-ref b 5))
         (b-shifted (if (< b-key 0) -1 (+ b-key (* 2 a-bspan)))))
    (vector (+ (vector-ref a 0) (vector-ref b 0))
            (+ (vector-ref a 1) (vector-ref b 1))
            (+ a-bspan (vector-ref b 2))
            (+ (vector-ref a 3) (vector-ref b 3))
            (max (vector-ref a 4) (vector-ref b 4))
            (max a-key b-shifted))))

(define (row-item-summary raw)
  (let* ((kind (raw-row-kind raw))
         (is-block? (eq? kind 'block-line))
         (rel-end (raw-row-rel-b-end raw))
         (key (if is-block?
                  -1
                  (+ (* rel-end 2) (if (raw-row-owns-end-inclusive? raw) 1 0)))))
    (vector 1
            (if is-block? 0 1)
            (raw-row-byte-advance raw)
            (raw-row-buf-row-advance raw)
            (raw-row-display-cols raw)
            key)))

(define-once %display-row-sumtree-spec
  (make-sumtree-spec #:empty-summary %empty-row-summary
                     #:add-summary row-summary-add
                     #:item-summary row-item-summary))

(define (materialize-raw-row raw rope has-raw? abs-drow abs-byte abs-buf-row)
  "Materialize public `<display-row>' and `<display-segment>'s from RAW at
`(ABS-DROW, ABS-BYTE, ABS-BUF-ROW)'."
  (let* ((kind (raw-row-kind raw))
         (buf-row (+ abs-buf-row (raw-row-rel-buf-row raw)))
         (b-start (+ abs-byte (raw-row-rel-b-start raw)))
         (b-end (+ abs-byte (raw-row-rel-b-end raw)))
         (cols (raw-row-display-cols raw))
         (rsegs (raw-row-segs raw))
         (segs
          (cond
           ((not rsegs)
            (if (= b-start b-end)
                '()
                (let-values (((txt offs) (slice-rope-text-and-offsets rope b-start b-end has-raw?)))
                  (list (%make-display-segment 'buffer txt b-start b-end 0 cols #f offs)))))
           (else
            (map (lambda (rs)
                   (let* ((skind (vector-ref rs 0))
                          (stxt (vector-ref rs 1))
                          (sb0 (+ abs-byte (vector-ref rs 2)))
                          (sb1 (+ abs-byte (vector-ref rs 3)))
                          (sc0 (vector-ref rs 4))
                          (sc1 (vector-ref rs 5))
                          (smeta (vector-ref rs 6)))
                     (if (and (eq? skind 'buffer) (not stxt))
                         (let-values (((txt offs) (slice-rope-text-and-offsets rope sb0 sb1 has-raw?)))
                           (%make-display-segment 'buffer txt sb0 sb1 sc0 sc1 smeta offs))
                         (%make-display-segment skind (or stxt "") sb0 sb1 sc0 sc1 smeta #f))))
                 rsegs)))))
    (%make-display-row abs-drow kind buf-row b-start b-end cols segs)))

;;; ============================================================================
;;; 4. <display-snapshot> & <display-map> State
;;; ============================================================================

(define-hot-record-type <display-snapshot>
  (%make-display-snapshot buf-snap config-epoch tab-width wrap-width measure-fn
                          rows-tree max-cols)
  display-snapshot?
  (buf-snap display-snapshot-buffer-snapshot)
  (config-epoch %display-snapshot-config-epoch)
  (tab-width display-snapshot-tab-width)
  (wrap-width display-snapshot-wrap-width)
  (measure-fn %display-snapshot-measure-fn)
  (rows-tree display-snapshot-rows-sumtree)
  (max-cols display-snapshot-max-cols))

(set-record-type-printer!
 <display-snapshot>
 (lambda (ds port)
   (format port "#<display-snapshot v~a rows=~a max-cols=~a tab=~a wrap=~a>"
           (buffer-snapshot-version (display-snapshot-buffer-snapshot ds))
           (display-snapshot-row-count ds)
           (display-snapshot-max-cols ds)
           (display-snapshot-tab-width ds)
           (display-snapshot-wrap-width ds))))

(define (display-snapshot-row-count dsnap)
  (unless (display-snapshot? dsnap)
    (raise-assertion-error 'display-snapshot-row-count
                           (format #f "expected <display-snapshot>, got ~s" dsnap)))
  (vector-ref (sumtree-summary (display-snapshot-rows-sumtree dsnap)) 0))

;; Immutable config bundle stored inside atomic-box for lock-free updates
(define-hot-record-type <display-config>
  (%make-display-config epoch tab-width wrap-width measure-fn inlays folds blocks)
  display-config?
  (epoch cfg-epoch)
  (tab-width cfg-tab-width)
  (wrap-width cfg-wrap-width)
  (measure-fn cfg-measure-fn)
  (inlays cfg-inlays)
  (folds cfg-folds)
  (blocks cfg-blocks))

(define-hot-record-type <display-map>
  (%make-display-map buffer config-box next-id-box cache-box)
  display-map?
  (buffer display-map-buffer)
  (config-box %display-map-config-box)
  (next-id-box %display-map-next-id-box)
  (cache-box %display-map-cache-box))

(set-record-type-printer!
 <display-map>
 (lambda (dm port)
   (let ((cfg (atomic-box-ref (%display-map-config-box dm))))
     (format port "#<display-map buf=~s tab=~a wrap=~a inlays=~a folds=~a blocks=~a>"
             (buffer-name (display-map-buffer dm))
             (cfg-tab-width cfg)
             (cfg-wrap-width cfg)
             (length (cfg-inlays cfg))
             (length (cfg-folds cfg))
             (length (cfg-blocks cfg))))))

(define (assert-display-map who obj)
  (unless (display-map? obj)
    (raise-assertion-error who (format #f "expected <display-map>, got ~s" obj))))

(define (update-config! dmap fn)
  (let ((box (%display-map-config-box dmap)))
    (let loop ()
      (let* ((old (atomic-box-ref box))
             (new (fn old)))
        (if (eq? (atomic-box-compare-and-swap! box old new) old)
            new
            (loop))))))

(define* (make-display-map buffer
                           #:key
                           (tab-width 8)
                           (wrap-width #f)
                           (measure-line-fn default-measure-line-fn))
  "Create a 5-stage `<display-map>' bound to BUFFER."
  (unless (buffer? buffer)
    (raise-assertion-error 'make-display-map
                           (format #f "expected <buffer>, got ~s" buffer)))
  (assert-pos-int 'make-display-map "tab-width" tab-width)
  (when wrap-width
    (assert-pos-int 'make-display-map "wrap-width" wrap-width))
  (unless (procedure? measure-line-fn)
    (raise-assertion-error 'make-display-map
                           (format #f "measure-line-fn must be a procedure, got ~s"
                                   measure-line-fn)))
  (%make-display-map buffer
                     (make-atomic-box (%make-display-config 0 tab-width wrap-width
                                                            measure-line-fn '() '() '()))
                     (make-atomic-box 0)
                     (make-atomic-box #f)))

;;; --- Config accessors & mutators ---

(define (display-map-tab-width dmap)
  (assert-display-map 'display-map-tab-width dmap)
  (cfg-tab-width (atomic-box-ref (%display-map-config-box dmap))))

(define (display-map-set-tab-width! dmap width)
  (assert-display-map 'display-map-set-tab-width! dmap)
  (assert-pos-int 'display-map-set-tab-width! "tab-width" width)
  (update-config! dmap
    (lambda (c)
      (%make-display-config (+ (cfg-epoch c) 1) width (cfg-wrap-width c)
                            (cfg-measure-fn c) (cfg-inlays c) (cfg-folds c) (cfg-blocks c))))
  width)

(define (display-map-wrap-width dmap)
  (assert-display-map 'display-map-wrap-width dmap)
  (cfg-wrap-width (atomic-box-ref (%display-map-config-box dmap))))

(define (display-map-set-wrap-width! dmap width)
  (assert-display-map 'display-map-set-wrap-width! dmap)
  (when width
    (assert-pos-int 'display-map-set-wrap-width! "wrap-width" width))
  (update-config! dmap
    (lambda (c)
      (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) width
                            (cfg-measure-fn c) (cfg-inlays c) (cfg-folds c) (cfg-blocks c))))
  width)

(define (display-map-measure-line-fn dmap)
  (assert-display-map 'display-map-measure-line-fn dmap)
  (cfg-measure-fn (atomic-box-ref (%display-map-config-box dmap))))

(define (display-map-set-measure-line-fn! dmap fn)
  (assert-display-map 'display-map-set-measure-line-fn! dmap)
  (unless (procedure? fn)
    (raise-assertion-error 'display-map-set-measure-line-fn!
                           (format #f "measure-line-fn must be a procedure, got ~s" fn)))
  (update-config! dmap
    (lambda (c)
      (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                            fn (cfg-inlays c) (cfg-folds c) (cfg-blocks c))))
  fn)

;;; --- Stage 1: Inlay mutators ---

(define* (display-map-add-inlay! dmap anchor text
                                 #:key (side 'after) (kind 'hint))
  (assert-display-map 'display-map-add-inlay! dmap)
  (assert-anchor-belongs-to-dmap 'display-map-add-inlay! dmap anchor)
  (assert-single-line-string 'display-map-add-inlay! "inlay text" text)
  (unless (memq side '(before after))
    (raise-assertion-error 'display-map-add-inlay!
                           (format #f "side must be 'before or 'after, got ~s" side)))
  (unless (symbol? kind)
    (raise-assertion-error 'display-map-add-inlay!
                           (format #f "kind must be a symbol, got ~s" kind)))
  (let* ((id (atomic-next-id! (%display-map-next-id-box dmap)))
         (inl (%make-inlay id anchor text side kind)))
    (update-config! dmap
      (lambda (c)
        (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                              (cfg-measure-fn c)
                              (append (cfg-inlays c) (list inl))
                              (cfg-folds c)
                              (cfg-blocks c))))
    id))

(define (display-map-remove-inlay! dmap id)
  (assert-display-map 'display-map-remove-inlay! dmap)
  (let ((found? #f))
    (update-config! dmap
      (lambda (c)
        (let ((rem (filter (lambda (inl)
                             (if (equal? (inlay-id inl) id)
                                 (begin (set! found? #t) #f)
                                 #t))
                           (cfg-inlays c))))
          (if found?
              (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                                    (cfg-measure-fn c) rem (cfg-folds c) (cfg-blocks c))
              c))))
    found?))

(define (display-map-clear-inlays! dmap)
  (assert-display-map 'display-map-clear-inlays! dmap)
  (update-config! dmap
    (lambda (c)
      (if (null? (cfg-inlays c))
          c
          (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                                (cfg-measure-fn c) '() (cfg-folds c) (cfg-blocks c)))))
  #t)

(define (display-map-inlays dmap)
  (assert-display-map 'display-map-inlays dmap)
  (cfg-inlays (atomic-box-ref (%display-map-config-box dmap))))

;;; --- Stage 2: Fold mutators ---

(define* (display-map-fold! dmap start end #:key (placeholder "⋯"))
  "Add a collapsible fold over `[START .. END)'. Integer byte offsets default to
inward anchor biases (`start -> 'right`, `end -> 'left`) so edits at fold edges
stay visible outside the fold (D-06); explicit `<anchor>' values retain their bias."
  (assert-display-map 'display-map-fold! dmap)
  (assert-single-line-string 'display-map-fold! "fold placeholder" placeholder)
  (let* ((buf (display-map-buffer dmap))
         (snap (buffer-snapshot buf))
         (start-anc (cond
                     ((anchor? start)
                      (assert-anchor-belongs-to-dmap 'display-map-fold! dmap start)
                      start)
                     ((and (integer? start) (exact? start))
                      (buffer-anchor-at snap start 'right))
                     (else
                      (raise-assertion-error
                       'display-map-fold!
                       (format #f "start must be <anchor> or byte offset, got ~s" start)))))
         (end-anc (cond
                   ((anchor? end)
                    (assert-anchor-belongs-to-dmap 'display-map-fold! dmap end)
                    end)
                   ((and (integer? end) (exact? end))
                    (buffer-anchor-at snap end 'left))
                   (else
                    (raise-assertion-error
                     'display-map-fold!
                     (format #f "end must be <anchor> or byte offset, got ~s" end))))))
    (let ((sb (snapshot-resolve-anchor snap start-anc))
          (eb (snapshot-resolve-anchor snap end-anc)))
      (when (> sb eb)
        (raise-assertion-error
         'display-map-fold!
         (format #f "fold start (~a) must not exceed fold end (~a)" sb eb))))
    (let* ((id (atomic-next-id! (%display-map-next-id-box dmap)))
           (fr (%make-fold-range id start-anc end-anc placeholder)))
      (update-config! dmap
        (lambda (c)
          (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                                (cfg-measure-fn c) (cfg-inlays c)
                                (append (cfg-folds c) (list fr))
                                (cfg-blocks c))))
      id)))

(define (display-map-unfold! dmap id)
  (assert-display-map 'display-map-unfold! dmap)
  (let ((found? #f))
    (update-config! dmap
      (lambda (c)
        (let ((rem (filter (lambda (fr)
                             (if (equal? (fold-range-id fr) id)
                                 (begin (set! found? #t) #f)
                                 #t))
                           (cfg-folds c))))
          (if found?
              (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                                    (cfg-measure-fn c) (cfg-inlays c) rem (cfg-blocks c))
              c))))
    found?))

(define (display-map-clear-folds! dmap)
  (assert-display-map 'display-map-clear-folds! dmap)
  (update-config! dmap
    (lambda (c)
      (if (null? (cfg-folds c))
          c
          (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                                (cfg-measure-fn c) (cfg-inlays c) '() (cfg-blocks c)))))
  #t)

(define (display-map-folds dmap)
  (assert-display-map 'display-map-folds dmap)
  (cfg-folds (atomic-box-ref (%display-map-config-box dmap))))

;;; --- Stage 5: Block mutators ---

(define (validate-block-lines who lines)
  (unless (and (list? lines) (not (null? lines)))
    (raise-assertion-error who
                           (format #f "block render-lines must be a non-empty list of strings, got ~s"
                                   lines)))
  (for-each (lambda (s) (assert-single-line-string who "block line" s)) lines)
  lines)

(define (validate-dynamic-block-lines who raw-lines)
  (cond
   ((or (not raw-lines) (null? raw-lines)) '())
   ((list? raw-lines)
    (for-each (lambda (s) (assert-single-line-string who "block line" s)) raw-lines)
    raw-lines)
   (else
    (raise-assertion-error
     who
     (format #f "dynamic block render-lines must return #f or a list of strings, got ~s"
             raw-lines)))))

(define (display-map-add-block! dmap anchor placement render-lines)
  (assert-display-map 'display-map-add-block! dmap)
  (assert-anchor-belongs-to-dmap 'display-map-add-block! dmap anchor)
  (unless (memq placement '(above below))
    (raise-assertion-error 'display-map-add-block!
                           (format #f "placement must be 'above or 'below, got ~s" placement)))
  (unless (or (procedure? render-lines)
              (and (list? render-lines) (not (null? render-lines))))
    (raise-assertion-error
     'display-map-add-block!
     (format #f "render-lines must be a non-empty list of strings or a procedure, got ~s"
             render-lines)))
  (when (list? render-lines)
    (validate-block-lines 'display-map-add-block! render-lines))
  (let* ((id (atomic-next-id! (%display-map-next-id-box dmap)))
         (blk (%make-block-decoration id anchor placement render-lines)))
    (update-config! dmap
      (lambda (c)
        (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                              (cfg-measure-fn c) (cfg-inlays c) (cfg-folds c)
                              (append (cfg-blocks c) (list blk)))))
    id))

(define (display-map-remove-block! dmap id)
  (assert-display-map 'display-map-remove-block! dmap)
  (let ((found? #f))
    (update-config! dmap
      (lambda (c)
        (let ((rem (filter (lambda (blk)
                             (if (equal? (block-decoration-id blk) id)
                                 (begin (set! found? #t) #f)
                                 #t))
                           (cfg-blocks c))))
          (if found?
              (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                                    (cfg-measure-fn c) (cfg-inlays c) (cfg-folds c) rem)
              c))))
    found?))

(define (display-map-clear-blocks! dmap)
  (assert-display-map 'display-map-clear-blocks! dmap)
  (update-config! dmap
    (lambda (c)
      (if (null? (cfg-blocks c))
          c
          (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                                (cfg-measure-fn c) (cfg-inlays c) (cfg-folds c) '()))))
  #t)

(define (display-map-blocks dmap)
  (assert-display-map 'display-map-blocks dmap)
  (cfg-blocks (atomic-box-ref (%display-map-config-box dmap))))

;;; ============================================================================
;;; 5. 5-Stage Projection Pipeline (Inlay -> Fold -> Tab -> Wrap -> Block)
;;; ============================================================================

;; Resolved fold: #(start-byte end-byte fold-range)
(define (resolve-and-merge-folds snap folds)
  (if (null? folds)
      '()
      (let* ((resolved
              (filter-map
               (lambda (fr)
                 (let ((sb (snapshot-resolve-anchor snap (fold-range-start-anchor fr)))
                       (eb (snapshot-resolve-anchor snap (fold-range-end-anchor fr))))
                   (and (< sb eb) (vector sb eb fr))))
               folds))
             (sorted
              (sort resolved
                    (lambda (a b)
                      (let ((sa (vector-ref a 0))
                            (sb (vector-ref b 0)))
                        (or (< sa sb)
                            (and (= sa sb)
                                 (> (vector-ref a 1) (vector-ref b 1)))))))))
        (if (null? sorted)
            '()
            (let loop ((rest (cdr sorted)) (cur (car sorted)) (acc '()))
              (if (null? rest)
                  (reverse (cons cur acc))
                  (let* ((nxt (car rest))
                         (ns (vector-ref nxt 0))
                         (ne (vector-ref nxt 1))
                         (ce (vector-ref cur 1)))
                    (if (< ns ce)
                        ;; Overlapping or nested fold -> merge into outer fold
                        (let ((merged (if (> ne ce)
                                          (vector (vector-ref cur 0) ne (vector-ref cur 2))
                                          cur)))
                          (loop (cdr rest) merged acc))
                        (loop (cdr rest) nxt (cons cur acc))))))))))

(define (byte-inside-fold? b folds)
  "Return `#t' if B is strictly inside any merged fold `(start < b < end)'."
  (let loop ((fs folds))
    (cond
     ((null? fs) #f)
     ((<= b (vector-ref (car fs) 0)) #f)
     ((< b (vector-ref (car fs) 1)) #t)
     (else (loop (cdr fs))))))

(define (inlay-hidden-by-folds? b side folds)
  "Inlays inside `(s, e)`, or `'after` at `s`, or `'before` at `e` are hidden by fold `[s..e)`."
  (let loop ((fs folds))
    (if (null? fs)
        #f
        (let ((s (vector-ref (car fs) 0))
              (e (vector-ref (car fs) 1)))
          (cond
           ((< b s) #f)
           ((and (= b s) (eq? side 'after)) #t)
           ((and (> b s) (< b e)) #t)
           ((and (= b e) (eq? side 'before)) #t)
           (else (loop (cdr fs))))))))

;; Resolved inlay: #(byte side order inlay)
(define (resolve-visible-inlays snap inlays merged-folds)
  (if (null? inlays)
      '()
      (let ((resolved
             (let loop ((rest inlays) (idx 0) (acc '()))
               (if (null? rest)
                   (reverse acc)
                   (let* ((inl (car rest))
                          (b (snapshot-resolve-anchor snap (inlay-anchor inl)))
                          (side (inlay-side inl)))
                     (if (inlay-hidden-by-folds? b side merged-folds)
                         (loop (cdr rest) (+ idx 1) acc)
                         (loop (cdr rest) (+ idx 1)
                               (cons (vector b side idx inl) acc))))))))
        (sort resolved
              (lambda (a b)
                (let ((ba (vector-ref a 0))
                      (bb (vector-ref b 0)))
                  (cond
                   ((< ba bb) #t)
                   ((> ba bb) #f)
                   (else
                    ;; 'before always precedes 'after at the same byte offset
                    (let ((sa (vector-ref a 1))
                          (sb (vector-ref b 1)))
                      (cond
                       ((and (eq? sa 'before) (eq? sb 'after)) #t)
                       ((and (eq? sa 'after) (eq? sb 'before)) #f)
                       (else (< (vector-ref a 2) (vector-ref b 2)))))))))))))

;; Resolved blocks keyed by buffer-row in two hash tables: above-tbl and below-tbl.
;; Each entry is list of (block . rendered-string-list) in insertion order.
(define (resolve-visible-blocks snap blocks merged-folds)
  (let ((above-tbl (make-hash-table 16))
        (below-tbl (make-hash-table 16)))
    (for-each
     (lambda (blk)
       (let* ((b (snapshot-resolve-anchor snap (block-decoration-anchor blk))))
         (unless (byte-inside-fold? b merged-folds)
           (let* ((pt (snapshot-resolve-anchor-point snap (block-decoration-anchor blk)))
                  (row (car pt))
                  (rl (block-decoration-render-lines blk))
                  (lines (if (procedure? rl)
                             (validate-dynamic-block-lines 'display-map-snapshot (rl snap))
                             (validate-block-lines 'display-map-snapshot rl))))
             (when (pair? lines)
               (let* ((tbl (if (eq? (block-decoration-placement blk) 'above)
                               above-tbl
                               below-tbl))
                      (prev (hashv-ref tbl row '())))
                 (hashv-set! tbl row (append prev (list (cons blk lines))))))))))
     blocks)
    (values above-tbl below-tbl)))

;; Stage 1 + 2: Build pre-tab tokens for a single fused logical line.
;; A raw token is #(kind text b-start b-end meta raw-offsets-or-#f)
;; where kind is 'buffer | 'inlay | 'fold-placeholder.
(define (collect-inlays-at byte inlays)
  (let loop ((rest inlays) (acc '()))
    (if (and (pair? rest) (= (vector-ref (car rest) 0) byte))
        (let* ((entry (car rest))
               (inl (vector-ref entry 3)))
          (loop (cdr rest)
                (cons (vector 'inlay (inlay-text inl) byte byte inl #f) acc)))
        (values (reverse acc) rest))))

(define (collect-inlays-at-side byte side inlays)
  (let loop ((rest inlays) (acc '()))
    (if (and (pair? rest)
             (= (vector-ref (car rest) 0) byte)
             (eq? (vector-ref (car rest) 1) side))
        (let* ((entry (car rest))
               (inl (vector-ref entry 3)))
          (loop (cdr rest)
                (cons (vector 'inlay (inlay-text inl) byte byte inl #f) acc)))
        (values (reverse acc) rest))))

(define (drop-inlays-before byte inlays)
  (let loop ((rest inlays))
    (if (and (pair? rest) (< (vector-ref (car rest) 0) byte))
        (loop (cdr rest))
        rest)))

(define (drop-folds-before byte folds)
  (let loop ((rest folds))
    (if (and (pair? rest) (<= (vector-ref (car rest) 1) byte))
        (loop (cdr rest))
        rest)))

(define (make-buffer-token rope s e has-raw?)
  (let-values (((txt offs) (slice-rope-text-and-offsets rope s e has-raw?)))
    (vector 'buffer txt s e #f offs)))

(define (build-fused-line-tokens rope has-raw? cur-row max-row inlays folds)
  "Build raw tokens for the fused logical line starting at CUR-ROW.
Returns `(values start-buf-row end-buf-row line-start-byte line-end-byte tokens next-inlays next-folds)'."
  (let-values (((init-s init-e) (rope-line-byte-range rope cur-row)))
    (let loop ((row cur-row)
               (seg-start init-s)
               (row-end init-e)
               (inls (drop-inlays-before init-s inlays))
               (flds (drop-folds-before init-s folds))
               (acc '()))
      (let* ((next-fold (and (pair? flds)
                             (<= (vector-ref (car flds) 0) row-end)
                             (car flds)))
             (next-fold-start (and next-fold (vector-ref next-fold 0)))
             (next-inl (and (pair? inls)
                            (<= (vector-ref (car inls) 0) row-end)
                            (car inls)))
             (next-inl-byte (and next-inl (vector-ref next-inl 0))))
        (cond
         ;; Case A: An inlay occurs strictly before any fold (or at fold-start with side='before)
         ((and next-inl
               (or (not next-fold)
                   (< next-inl-byte next-fold-start)
                   (and (= next-inl-byte next-fold-start)
                        (eq? (vector-ref next-inl 1) 'before))))
          (let* ((acc1 (if (> next-inl-byte seg-start)
                           (cons (make-buffer-token rope seg-start next-inl-byte has-raw?) acc)
                           acc)))
            (if (and next-fold (= next-inl-byte next-fold-start))
                (let-values (((toks rest-inls) (collect-inlays-at-side next-inl-byte 'before inls)))
                  (loop row next-inl-byte row-end rest-inls flds
                        (append (reverse toks) acc1)))
                (let-values (((toks rest-inls) (collect-inlays-at next-inl-byte inls)))
                  (loop row next-inl-byte row-end rest-inls flds
                        (append (reverse toks) acc1))))))

         ;; Case B: A fold starts at or before row-end
         (next-fold
          (let* ((fs next-fold-start)
                 (fe (vector-ref next-fold 1))
                 (fr (vector-ref next-fold 2))
                 (acc1 (if (> fs seg-start)
                           (cons (make-buffer-token rope seg-start fs has-raw?) acc)
                           acc))
                 (fold-tok (vector 'fold-placeholder (fold-range-placeholder fr) fs fe fr #f))
                 (acc2 (cons fold-tok acc1))
                 (rest-flds (cdr flds))
                 (rest-inls (drop-inlays-before fe inls)))
            (if (<= fe row-end)
                (loop row fe row-end rest-inls rest-flds acc2)
                ;; Multi-line fold: jump to the buffer row containing FE and keep fusing
                (call-with-values
                  (lambda () (rope-byte->point rope fe))
                  (lambda (fe-row _fe-col)
                    (let ((clamped-row (min fe-row max-row)))
                      (let-values (((_ns new-row-end) (rope-line-byte-range rope clamped-row)))
                        (loop clamped-row fe new-row-end rest-inls rest-flds acc2))))))))

         ;; Case C: Trailing buffer slice
         (else
          (let* ((acc1 (if (> row-end seg-start)
                           (cons (make-buffer-token rope seg-start row-end has-raw?) acc)
                           acc)))
            (values cur-row row init-s row-end (reverse acc1) inls flds))))))))

;; Stage 3 (TabMap) + Stage 4 (WrapMap) in a single left-to-right pass.
(define (split-on-first-tab s)
  (let ((len (string-length s)))
    (let loop ((i 0))
      (cond
       ((>= i len) #f)
       ((char=? (string-ref s i) #\tab) i)
       (else (loop (+ i 1)))))))

(define (expand-tabs-in-token tok)
  "Split a raw token containing `#\\tab' into alternating non-tab and tab sub-tokens.
Buffer tabs become `'tab-raw` -> `'tab-spaces`; inlay & fold-placeholder tabs become
`'virtual-tab` preserving original kind & metadata (D-04). Preserves byte-exact
raw-offsets slices on `'buffer` sub-tokens (D-01)."
  (let* ((kind (vector-ref tok 0))
         (text (vector-ref tok 1))
         (b0 (vector-ref tok 2))
         (b1 (vector-ref tok 3))
         (meta (vector-ref tok 4))
         (offs (vector-ref tok 5)))
    (if (not (split-on-first-tab text))
        (list tok)
        (let loop ((s text) (cur-b b0) (cur-offs offs) (acc '()))
          (let ((idx (split-on-first-tab s)))
            (if (not idx)
                (reverse (if (string-null? s)
                             acc
                             (cons (vector kind s cur-b b1 meta cur-offs) acc)))
                (let* ((pre (substring s 0 idx))
                       (pre-bytes (cond
                                   ((not (eq? kind 'buffer)) 0)
                                   (cur-offs (u32vector-ref cur-offs idx))
                                   (else (string-prefix-utf8-bytes pre idx))))
                       (pre-offs (and (eq? kind 'buffer) (> idx 0)
                                      (slice-raw-offsets cur-offs 0 idx)))
                       (tab-b (if (eq? kind 'buffer) (+ cur-b pre-bytes) b0))
                       (tab-end-b (if (eq? kind 'buffer) (min b1 (+ tab-b 1)) b1))
                       (acc1 (if (> idx 0)
                                 (cons (vector kind pre cur-b tab-b meta pre-offs) acc)
                                 acc))
                       (tab-tok (if (eq? kind 'buffer)
                                    (vector 'tab-raw "\t" tab-b tab-end-b meta #f)
                                    (vector 'virtual-tab "\t" b0 b1 (cons kind meta) #f)))
                       (rest (substring s (+ idx 1)))
                       (rest-offs (and (eq? kind 'buffer) cur-offs
                                       (slice-raw-offsets cur-offs (+ idx 1) (string-length s)))))
                  (loop rest tab-end-b rest-offs (cons tab-tok acc1)))))))))

(define (raw-segs-have-after-inlay-at? rsegs row-b-start target-b)
  (any (lambda (rs)
         (and (eq? (vector-ref rs 0) 'inlay)
              (= (+ row-b-start (vector-ref rs 2)) target-b)
              (eq? (inlay-side (vector-ref rs 6)) 'after)))
       rsegs))

(define (make-raw-content-row is-wrap? r-start r-end cols rsegs wraps-after?
                              byte-adv buf-row-adv)
  (let* ((owns-end-inclusive?
          (or (not wraps-after?)
              (raw-segs-have-after-inlay-at? rsegs r-start r-end)))
         (rel-end (- r-end r-start))
         ;; Compact single-segment plain buffer row -> raw-segs = #f
         (compact-segs
          (cond
           ((null? rsegs) #f)
           ((and (null? (cdr rsegs))
                 (eq? (vector-ref (car rsegs) 0) 'buffer)
                 (= (vector-ref (car rsegs) 2) 0)
                 (= (vector-ref (car rsegs) 3) rel-end)
                 (= (vector-ref (car rsegs) 4) 0)
                 (= (vector-ref (car rsegs) 5) cols))
            #f)
           (else rsegs))))
    (%make-raw-display-row (if is-wrap? 'soft-wrap 'buffer-line)
                           0 0 rel-end
                           byte-adv buf-row-adv cols
                           compact-segs owns-end-inclusive?)))

(define (tab-and-wrap-line line-start-byte line-end-byte
                           raw-tokens tab-width wrap-width measure-fn
                           final-byte-extra final-buf-row-adv)
  "Apply Stage 3 (`TabMap') and Stage 4 (`WrapMap') to a fused logical line,
returning a list of relative `<raw-display-row>'s.
FINAL-BYTE-EXTRA is `1` when the final content row also advances past the trailing
newline (i.e. interior line with no below-blocks), else `0`."
  (let ((tokens (append-map expand-tabs-in-token raw-tokens)))
    (if (null? tokens)
        (let ((span (- line-end-byte line-start-byte)))
          (list (make-raw-content-row #f line-start-byte line-end-byte 0 '() #f
                                      (+ span final-byte-extra) final-buf-row-adv)))
        (let loop ((toks tokens)
                   (is-wrap? #f)
                   (cur-col 0)
                   (cur-segs '())
                   (cur-row-start line-start-byte)
                   (cur-row-end line-start-byte)
                   (rows-acc '()))
          (if (null? toks)
              (let* ((segs (reverse cur-segs))
                     (span (- line-end-byte cur-row-start))
                     (final-row (make-raw-content-row is-wrap? cur-row-start line-end-byte
                                                      cur-col segs #f
                                                      (+ span final-byte-extra)
                                                      final-buf-row-adv)))
                (reverse (cons final-row rows-acc)))
              (let* ((tok (car toks))
                     (raw-kind (vector-ref tok 0))
                     (b0 (vector-ref tok 2))
                     (b1 (vector-ref tok 3))
                     (raw-meta (vector-ref tok 4))
                     (offs (vector-ref tok 5))
                     (kind (cond
                            ((eq? raw-kind 'tab-raw) 'tab-spaces)
                            ((eq? raw-kind 'virtual-tab) (car raw-meta))
                            (else raw-kind)))
                     (meta (if (eq? raw-kind 'virtual-tab) (cdr raw-meta) raw-meta))
                     (text (if (or (eq? raw-kind 'tab-raw) (eq? raw-kind 'virtual-tab))
                               (let ((n (- tab-width (modulo cur-col tab-width))))
                                 (make-string n #\space))
                               (vector-ref tok 1)))
                     (tlen (string-length text)))
                (if (= tlen 0)
                    (loop (cdr toks) is-wrap? cur-col cur-segs
                          cur-row-start (max cur-row-end b1) rows-acc)
                    (let-values (((fit-n end-col) (measure-fn text cur-col wrap-width)))
                      (cond
                       ;; Fits completely on current display row
                       ((= fit-n tlen)
                        (let ((seg (vector kind
                                           (if (eq? kind 'buffer) #f text)
                                           (- b0 cur-row-start)
                                           (- b1 cur-row-start)
                                           cur-col end-col meta)))
                          (loop (cdr toks) is-wrap? end-col
                                (cons seg cur-segs)
                                cur-row-start (max cur-row-end b1)
                                rows-acc)))

                       ;; Zero chars fit and we already have content on this row -> wrap row first
                       ((and (= fit-n 0) (> cur-col 0))
                        (let* ((segs (reverse cur-segs))
                               (wrap-byte (max cur-row-end b0))
                               (row (make-raw-content-row is-wrap? cur-row-start wrap-byte
                                                          cur-col segs #t
                                                          (- wrap-byte cur-row-start) 0)))
                          (loop toks #t 0 '()
                                wrap-byte wrap-byte
                                (cons row rows-acc))))

                       ;; Partial fit (or cur-col == 0 with fit-n == 0 -> anti-stall 1 grapheme)
                       (else
                        (let-values (((take-n take-end-col)
                                      (if (> fit-n 0)
                                          (values fit-n end-col)
                                          (measure-consume-one-grapheme measure-fn text cur-col))))
                          (let* ((left-txt (substring text 0 take-n))
                                 (right-txt (substring text take-n)))
                            (if (string-null? right-txt)
                                ;; Consumed entire token via anti-stall grapheme
                                (let ((seg (vector kind
                                                   (if (eq? kind 'buffer) #f left-txt)
                                                   (- b0 cur-row-start)
                                                   (- b1 cur-row-start)
                                                   cur-col take-end-col meta)))
                                  (loop (cdr toks) is-wrap? take-end-col
                                        (cons seg cur-segs)
                                        cur-row-start (max cur-row-end b1)
                                        rows-acc))
                                ;; Split token across wrap boundary.
                                ;; For 'buffer: exact byte split (raw-offsets or UTF-8) (D-01).
                                ;; For non-buffer: keep split-b = b0 so bounds stay monotonic (D-04).
                                (let* ((split-b
                                        (cond
                                         ((not (eq? kind 'buffer)) b0)
                                         (offs (min b1 (+ b0 (u32vector-ref offs take-n))))
                                         (else (min b1 (+ b0 (string-prefix-utf8-bytes left-txt take-n))))))
                                       (right-offs (and (eq? kind 'buffer) offs
                                                        (slice-raw-offsets offs take-n tlen)))
                                       (left-seg (vector kind
                                                         (if (eq? kind 'buffer) #f left-txt)
                                                         (- b0 cur-row-start)
                                                         (- split-b cur-row-start)
                                                         cur-col take-end-col meta))
                                       (segs (reverse (cons left-seg cur-segs)))
                                       (row-end-b (max cur-row-end split-b))
                                       (row (make-raw-content-row is-wrap? cur-row-start row-end-b
                                                                  take-end-col segs #t
                                                                  (- row-end-b cur-row-start) 0))
                                       (next-tok (if (eq? kind 'buffer)
                                                     (vector 'buffer right-txt split-b b1 meta right-offs)
                                                     (vector kind right-txt b0 b1 meta #f))))
                                  (loop (cons next-tok (cdr toks))
                                        #t 0 '()
                                        row-end-b row-end-b
                                        (cons row rows-acc))))))))))))))))

(define (expand-tabs-in-block-line txt tab-width measure-fn)
  "Expand any `#\\tab' characters in virtual block line TXT using TAB-WIDTH (D-04)."
  (if (not (split-on-first-tab txt))
      txt
      (let loop ((s txt) (col 0) (parts-rev '()))
        (let ((idx (split-on-first-tab s)))
          (if (not idx)
              (apply string-append (reverse (if (string-null? s) parts-rev (cons s parts-rev))))
              (let* ((pre (substring s 0 idx))
                     (col1 (if (= idx 0)
                               col
                               (call-with-values
                                 (lambda () (measure-fn pre col #f))
                                 (lambda (_n ec) ec))))
                     (nspaces (- tab-width (modulo col1 tab-width)))
                     (sp (make-string nspaces #\space))
                     (col2 (call-with-values
                             (lambda () (measure-fn sp col1 #f))
                             (lambda (_n ec) ec)))
                     (acc1 (if (> idx 0) (cons pre parts-rev) parts-rev)))
                (loop (substring s (+ idx 1)) col2 (cons sp acc1))))))))

(define (make-raw-block-rows entries-with-loc base-buf-row base-byte
                             tab-width measure-fn last-byte-adv last-buf-row-adv)
  "Emit relative `'block-line` `<raw-display-row>`s for ENTRIES-WITH-LOC, where each
element is `(vector row attach-byte blk lines)`. The very last emitted block row
carries LAST-BYTE-ADV and LAST-BUF-ROW-ADV."
  (let ((flat-rev '()))
    (for-each
     (lambda (item)
       (let ((r (vector-ref item 0))
             (attach-b (vector-ref item 1))
             (blk (vector-ref item 2))
             (lines (vector-ref item 3)))
         (for-each
          (lambda (raw-txt)
            (let ((txt (expand-tabs-in-block-line raw-txt tab-width measure-fn)))
              (let-values (((_n end-col) (measure-fn txt 0 #f)))
                (let* ((rel-r (- r base-buf-row))
                       (rel-b (- attach-b base-byte))
                       (seg (vector 'block txt rel-b rel-b 0 end-col blk)))
                  (set! flat-rev (cons (vector rel-r rel-b end-col (list seg)) flat-rev))))))
          lines)))
     entries-with-loc)
    (if (null? flat-rev)
        '()
        (let* ((last-item (car flat-rev))
               (last-row (%make-raw-display-row 'block-line
                                                (vector-ref last-item 0)
                                                (vector-ref last-item 1)
                                                (vector-ref last-item 1)
                                                last-byte-adv
                                                last-buf-row-adv
                                                (vector-ref last-item 2)
                                                (vector-ref last-item 3)
                                                #f)))
          (let build ((rest (cdr flat-rev)) (acc (list last-row)))
            (if (null? rest)
                acc
                (let ((it (car rest)))
                  (build (cdr rest)
                         (cons (%make-raw-display-row 'block-line
                                                      (vector-ref it 0)
                                                      (vector-ref it 1)
                                                      (vector-ref it 1)
                                                      0 0
                                                      (vector-ref it 2)
                                                      (vector-ref it 3)
                                                      #f)
                               acc)))))))))

(define (collect-fused-block-entries tbl rope start-r end-r above?)
  "Collect visible blocks across ALL buffer rows `r ∈ [START-R .. END-R]` (D-03)."
  (if (= (hash-count (const #t) tbl) 0)
      '()
      (let loop ((r start-r) (acc-rev '()))
        (if (> r end-r)
            (reverse acc-rev)
            (let ((ents (hashv-ref tbl r '())))
              (if (null? ents)
                  (loop (+ r 1) acc-rev)
                  (let-values (((rs re) (rope-line-byte-range rope r)))
                    (let ((ab (if above? rs re)))
                      (loop (+ r 1)
                            (fold (lambda (e a)
                                    (cons (vector r ab (car e) (cdr e)) a))
                                  acc-rev
                                  ents))))))))))

(define (project-row-range rope has-raw? start-row end-row max-row
                           vis-inlays merged-folds above-tbl below-tbl
                           tab-width wrap-width measure-fn)
  "Project buffer rows `[START-ROW .. END-ROW]` (must start & end on fused-line
boundaries) into a vector of relative `<raw-display-row>`s."
  (let* ((init-inls (if (or (null? vis-inlays) (= start-row 0))
                        vis-inlays
                        (let-values (((s _e) (rope-line-byte-range rope start-row)))
                          (drop-inlays-before s vis-inlays))))
         (init-flds (if (or (null? merged-folds) (= start-row 0))
                        merged-folds
                        (let-values (((s _e) (rope-line-byte-range rope start-row)))
                          (drop-folds-before s merged-folds)))))
    (let loop ((row start-row)
               (inls init-inls)
               (flds init-flds)
               (all-rows-rev '()))
      (if (> row end-row)
          (list->vector (reverse all-rows-rev))
          (let-values (((start-r end-r line-s line-e toks next-inls next-flds)
                        (build-fused-line-tokens rope has-raw? row max-row inls flds)))
            (let* ((has-nl? (< end-r max-row))
                   (nl-byte (if has-nl? 1 0))
                   (above-ents (collect-fused-block-entries above-tbl rope start-r end-r #t))
                   (below-ents (collect-fused-block-entries below-tbl rope start-r end-r #f))
                   (has-below? (pair? below-ents))
                   (above-rows (if (null? above-ents)
                                   '()
                                   (make-raw-block-rows above-ents start-r line-s
                                                        tab-width measure-fn 0 0)))
                   (content-rows (tab-and-wrap-line line-s line-e toks
                                                    tab-width wrap-width measure-fn
                                                    (if has-below? 0 nl-byte)
                                                    (if has-below?
                                                        (- end-r start-r)
                                                        (+ (- end-r start-r) 1))))
                   (below-rows (if (not has-below?)
                                   '()
                                   (make-raw-block-rows below-ents end-r line-e
                                                        tab-width measure-fn
                                                        nl-byte 1)))
                   (acc1 (append (reverse above-rows) all-rows-rev))
                   (acc2 (append (reverse content-rows) acc1))
                   (acc3 (append (reverse below-rows) acc2)))
              (loop (+ end-r 1) next-inls next-flds acc3)))))))

;; Fast O(N) chunk-streaming projection for clean buffers (no inlays/folds/blocks,
;; wrap-width=#f, default-measure-line-fn, no raw bytes, no tabs).
;; Zero per-line rope descents and zero duplicated file strings in RAM.
(define (project-clean-rope-fast rope)
  (let* ((line-count (rope-line-count rope))
         (rows-vec (make-vector line-count))
         (r-idx 0)
         (line-bytes 0)
         (line-cols 0))
    (sumtree-for-each
     (lambda (chunk)
       (let* ((bv (chunk-bytes chunk))
              (len (bytevector-length bv)))
         (let loop ((i 0))
           (when (< i len)
             (let ((b0 (bytevector-u8-ref bv i)))
               (cond
                ((= b0 10) ; #\newline
                 (vector-set! rows-vec r-idx
                              (%make-raw-display-row 'buffer-line 0 0 line-bytes
                                                     (+ line-bytes 1) 1 line-cols #f #t))
                 (set! r-idx (+ r-idx 1))
                 (set! line-bytes 0)
                 (set! line-cols 0)
                 (loop (+ i 1)))
                ((< b0 #x80)
                 (set! line-bytes (+ line-bytes 1))
                 (when (and (>= b0 #x20) (< b0 #x7F))
                   (set! line-cols (+ line-cols 1)))
                 (loop (+ i 1)))
                ;; Valid 2/3/4-byte UTF-8 (INV-R1: never crosses chunk boundary)
                ((<= b0 #xDF)
                 (let ((cp (logior (ash (logand b0 #x1F) 6)
                                   (logand (bytevector-u8-ref bv (+ i 1)) #x3F))))
                   (set! line-bytes (+ line-bytes 2))
                   (set! line-cols (+ line-cols (codepoint-terminal-width cp)))
                   (loop (+ i 2))))
                ((<= b0 #xEF)
                 (let ((cp (logior (ash (logand b0 #x0F) 12)
                                   (ash (logand (bytevector-u8-ref bv (+ i 1)) #x3F) 6)
                                   (logand (bytevector-u8-ref bv (+ i 2)) #x3F))))
                   (set! line-bytes (+ line-bytes 3))
                   (set! line-cols (+ line-cols (codepoint-terminal-width cp)))
                   (loop (+ i 3))))
                (else
                 (let ((cp (logior (ash (logand b0 #x07) 18)
                                   (ash (logand (bytevector-u8-ref bv (+ i 1)) #x3F) 12)
                                   (ash (logand (bytevector-u8-ref bv (+ i 2)) #x3F) 6)
                                   (logand (bytevector-u8-ref bv (+ i 3)) #x3F))))
                   (set! line-bytes (+ line-bytes 4))
                   (set! line-cols (+ line-cols (codepoint-terminal-width cp)))
                   (loop (+ i 4))))))))))
     (rope-sumtree rope))
    ;; Emit final line (no trailing newline)
    (vector-set! rows-vec r-idx
                 (%make-raw-display-row 'buffer-line 0 0 line-bytes
                                        line-bytes 1 line-cols #f #t))
    (sumtree-from-vector %display-row-sumtree-spec rows-vec)))

(define (project-display-snapshot buf-snap cfg)
  "Full 5-stage projection of BUF-SNAP under CFG into an immutable `<display-snapshot>'."
  (let* ((rope (buffer-snapshot-rope buf-snap))
         (has-raw? (rope-has-raw-bytes? rope))
         (tab-width (cfg-tab-width cfg))
         (wrap-width (cfg-wrap-width cfg))
         (measure-fn (cfg-measure-fn cfg))
         (inlays (cfg-inlays cfg))
         (folds (cfg-folds cfg))
         (blocks (cfg-blocks cfg))
         (tree
          (if (and (null? inlays) (null? folds) (null? blocks)
                   (not wrap-width)
                   (eq? measure-fn default-measure-line-fn)
                   (not has-raw?)
                   (not (rope-has-tabs? rope)))
              (project-clean-rope-fast rope)
              (let* ((max-row (- (rope-line-count rope) 1))
                     (merged-folds (resolve-and-merge-folds buf-snap folds))
                     (vis-inlays (resolve-visible-inlays buf-snap inlays merged-folds)))
                (let-values (((above-tbl below-tbl)
                              (resolve-visible-blocks buf-snap blocks merged-folds)))
                  (let ((rows-vec (project-row-range rope has-raw? 0 max-row max-row
                                                     vis-inlays merged-folds
                                                     above-tbl below-tbl
                                                     tab-width wrap-width measure-fn)))
                    (sumtree-from-vector %display-row-sumtree-spec rows-vec)))))))
    (%make-display-snapshot buf-snap (cfg-epoch cfg) tab-width wrap-width
                            measure-fn tree (vector-ref (sumtree-summary tree) 4))))

;;; ============================================================================
;;; 6. Incremental O(log R + ΔL) SumTree Splicing (D-02) & Monotonic CAS (D-05)
;;; ============================================================================

(define (find-display-idx-for-buf-row-end tree target-buf-row)
  "O(log R) descent finding the 0-based display-row index of the FIRST leaf item
whose post-item accumulated `buf-row-span >= TARGET-BUF-ROW` (the final display
row of the fused logical line ending at `TARGET-BUF-ROW - 1`)."
  (let ((root (%sumtree-root tree)))
    (let descend ((node root) (acc-drow 0) (acc-brow 0))
      (let* ((h (node-height node))
             (ch (node-children node))
             (sums (node-child-summaries node))
             (n (vector-length ch)))
        (let loop ((i 0) (dr acc-drow) (br acc-brow))
          (let* ((cs (vector-ref sums i))
                 (next-br (+ br (vector-ref cs 3))))
            (if (or (>= next-br target-buf-row) (= i (- n 1)))
                (if (= h 1)
                    dr
                    (descend (vector-ref ch i) dr br))
                (loop (+ i 1) (+ dr (vector-ref cs 0)) next-br))))))))

(define (split-rows-tree-at-display-idx tree idx)
  (let ((total (vector-ref (sumtree-summary tree) 0)))
    (cond
     ((<= idx 0) (values (sumtree-empty %display-row-sumtree-spec) tree))
     ((>= idx total) (values tree (sumtree-empty %display-row-sumtree-spec)))
     (else
      (sumtree-split-at tree (lambda (s) (> (vector-ref s 0) idx)))))))

(define (splice-rows-tree-range old-tree old-max-r old-lo old-hi dirty-vec)
  "Replace display rows covering fused buffer rows `[OLD-LO .. OLD-HI]` in OLD-TREE
with DIRTY-VEC in O(log R + |dirty-vec|)."
  (let* ((prefix-split (if (= old-lo 0)
                           0
                           (+ (find-display-idx-for-buf-row-end old-tree old-lo) 1)))
         (suffix-split (if (>= old-hi old-max-r)
                           (vector-ref (sumtree-summary old-tree) 0)
                           (+ (find-display-idx-for-buf-row-end old-tree (+ old-hi 1)) 1))))
    (let-values (((prefix rest) (split-rows-tree-at-display-idx old-tree prefix-split)))
      (let-values (((_mid suffix) (split-rows-tree-at-display-idx rest (- suffix-split prefix-split))))
        (let ((dirty-tree (sumtree-from-vector %display-row-sumtree-spec dirty-vec)))
          (sumtree-concat (sumtree-concat prefix dirty-tree) suffix))))))

(define (folds->row-spans rope merged-folds)
  (map (lambda (f)
         (let* ((fs (vector-ref f 0))
                (fe (vector-ref f 1))
                (r0 (call-with-values (lambda () (rope-byte->point rope fs)) (lambda (r _c) r)))
                (r1 (call-with-values (lambda () (rope-byte->point rope fe)) (lambda (r _c) r))))
           (cons r0 r1)))
       merged-folds))

(define (expand-dirty-interval-for-folds old-lo old-hi new-lo new-hi
                                         old-fold-spans new-fold-spans
                                         old-max-r new-max-r)
  "Symmetrically expand `[OLD-LO..OLD-HI]` and `[NEW-LO..NEW-HI]` outward to fixpoint
so neither boundary splits any multi-line fold in old or new snapshots."
  (let loop ((olo old-lo) (ohi old-hi) (nlo new-lo) (nhi new-hi))
    (let ((olo2 olo) (ohi2 ohi) (nlo2 nlo) (nhi2 nhi))
      (for-each
       (lambda (sp)
         (let ((fs (car sp)) (fe (cdr sp)))
           (when (and (<= fs ohi2) (>= fe olo2))
             (when (< fs olo2)
               (let ((d (- olo2 fs)))
                 (set! olo2 fs)
                 (set! nlo2 (max 0 (- nlo2 d)))))
             (when (> fe ohi2)
               (let ((d (- fe ohi2)))
                 (set! ohi2 fe)
                 (set! nhi2 (min new-max-r (+ nhi2 d))))))))
       old-fold-spans)
      (for-each
       (lambda (sp)
         (let ((fs (car sp)) (fe (cdr sp)))
           (when (and (<= fs nhi2) (>= fe nlo2))
             (when (< fs nlo2)
               (let ((d (- nlo2 fs)))
                 (set! nlo2 fs)
                 (set! olo2 (max 0 (- olo2 d)))))
             (when (> fe nhi2)
               (let ((d (- fe nhi2)))
                 (set! nhi2 fe)
                 (set! ohi2 (min old-max-r (+ ohi2 d))))))))
       new-fold-spans)
      (if (and (= olo2 olo) (= ohi2 ohi) (= nlo2 nlo) (= nhi2 nhi))
          (values olo ohi nlo nhi)
          (loop olo2 ohi2 nlo2 nhi2)))))

(define (fold-deltas-to-row-interval deltas)
  "Fold non-empty contiguous `<rope-edit-delta>` list into
`(values old-lo old-hi new-lo new-hi)`."
  (let* ((d0 (car deltas))
         (s0 (car (rope-edit-delta-start-point d0)))
         (oe0 (car (rope-edit-delta-old-end-point d0)))
         (ne0 (car (rope-edit-delta-new-end-point d0))))
    (let loop ((rest (cdr deltas)) (olo s0) (ohi oe0) (clo s0) (chi ne0))
      (if (null? rest)
          (values olo ohi clo chi)
          (let* ((d (car rest))
                 (ds (car (rope-edit-delta-start-point d)))
                 (doe (car (rope-edit-delta-old-end-point d)))
                 (dne (car (rope-edit-delta-new-end-point d)))
                 (diff (- dne doe))
                 (olo1 (if (< ds clo) (- olo (- clo ds)) olo))
                 (clo1 (if (< ds clo) ds clo))
                 (ohi1 (if (> doe chi) (+ ohi (- doe chi)) ohi))
                 (chi1 (+ (if (> doe chi) doe chi) diff)))
            (loop (cdr rest) olo1 ohi1 clo1 chi1))))))

(define (resplice-dynamic-blocks tree buf-snap new-rope has-raw? new-max-r
                                 cfg vis-inlays merged-folds new-fold-spans
                                 above-tbl below-tbl already-lo already-hi)
  "Re-splice any fused line carrying a dynamic block procedure outside `[ALREADY-LO..ALREADY-HI]`."
  (let ((dyn-blocks (filter (lambda (blk) (procedure? (block-decoration-render-lines blk)))
                            (cfg-blocks cfg))))
    (if (null? dyn-blocks)
        tree
        (let loop ((blks dyn-blocks) (cur-tree tree) (done-ranges (if already-lo
                                                                      (list (cons already-lo already-hi))
                                                                      '())))
          (if (null? blks)
              cur-tree
              (let* ((blk (car blks))
                     (r (car (snapshot-resolve-anchor-point buf-snap (block-decoration-anchor blk)))))
                (if (any (lambda (rng) (and (>= r (car rng)) (<= r (cdr rng)))) done-ranges)
                    (loop (cdr blks) cur-tree done-ranges)
                    (let-values (((lo hi _nlo _nhi)
                                  (expand-dirty-interval-for-folds
                                   r r r r new-fold-spans new-fold-spans
                                   new-max-r new-max-r)))
                      (let* ((dirty-vec (project-row-range new-rope has-raw? lo hi new-max-r
                                                           vis-inlays merged-folds
                                                           above-tbl below-tbl
                                                           (cfg-tab-width cfg)
                                                           (cfg-wrap-width cfg)
                                                           (cfg-measure-fn cfg)))
                             (next-tree (splice-rows-tree-range cur-tree new-max-r lo hi dirty-vec)))
                        (loop (cdr blks) next-tree (cons (cons lo hi) done-ranges)))))))))))

(define (incremental-project-display-snapshot buf cached buf-snap cfg)
  "Attempt O(log R + ΔL) incremental SumTree splicing from CACHED to BUF-SNAP.
Falls back to full `project-display-snapshot' whenever config changed or delta
history is unavailable."
  (let* ((old-bsnap (display-snapshot-buffer-snapshot cached))
         (old-ver (buffer-snapshot-version old-bsnap))
         (new-ver (buffer-snapshot-version buf-snap))
         (old-tree (display-snapshot-rows-sumtree cached))
         (deltas (cond
                  ((= old-ver new-ver) '())
                  ((> new-ver old-ver) (buffer-deltas-since buf old-ver new-ver))
                  (else #f))))
    (cond
     ((not deltas)
      (project-display-snapshot buf-snap cfg))
     ;; Zero text edits (e.g. syntax-tree publication or buffer-set-language!)
     ((null? deltas)
      (let ((has-dyn-blocks?
             (any (lambda (blk) (procedure? (block-decoration-render-lines blk)))
                  (cfg-blocks cfg))))
        (if (not has-dyn-blocks?)
            (%make-display-snapshot buf-snap (cfg-epoch cfg)
                                    (cfg-tab-width cfg) (cfg-wrap-width cfg)
                                    (cfg-measure-fn cfg) old-tree
                                    (vector-ref (sumtree-summary old-tree) 4))
            (let* ((new-rope (buffer-snapshot-rope buf-snap))
                   (has-raw? (rope-has-raw-bytes? new-rope))
                   (new-max-r (- (rope-line-count new-rope) 1))
                   (new-folds (resolve-and-merge-folds buf-snap (cfg-folds cfg)))
                   (new-fold-spans (folds->row-spans new-rope new-folds))
                   (vis-inlays (resolve-visible-inlays buf-snap (cfg-inlays cfg) new-folds)))
              (let-values (((above-tbl below-tbl)
                            (resolve-visible-blocks buf-snap (cfg-blocks cfg) new-folds)))
                (let ((tree2 (resplice-dynamic-blocks old-tree buf-snap new-rope has-raw? new-max-r
                                                      cfg vis-inlays new-folds new-fold-spans
                                                      above-tbl below-tbl #f #f)))
                  (%make-display-snapshot buf-snap (cfg-epoch cfg)
                                          (cfg-tab-width cfg) (cfg-wrap-width cfg)
                                          (cfg-measure-fn cfg) tree2
                                          (vector-ref (sumtree-summary tree2) 4))))))))
     ;; Non-empty contiguous <rope-edit-delta> chain
     (else
      (let* ((old-rope (buffer-snapshot-rope old-bsnap))
             (new-rope (buffer-snapshot-rope buf-snap))
             (old-max-r (- (rope-line-count old-rope) 1))
             (new-max-r (- (rope-line-count new-rope) 1)))
        (let-values (((raw-olo raw-ohi raw-nlo raw-nhi)
                      (fold-deltas-to-row-interval deltas)))
          (let ((olo (max 0 (min raw-olo old-max-r)))
                (ohi (max 0 (min raw-ohi old-max-r)))
                (nlo (max 0 (min raw-nlo new-max-r)))
                (nhi (max 0 (min raw-nhi new-max-r))))
            (if (not (and (= olo nlo)
                          (= (- old-max-r ohi) (- new-max-r nhi))
                          (<= olo ohi)
                          (<= nlo nhi)))
                (project-display-snapshot buf-snap cfg)
                (let* ((has-raw? (rope-has-raw-bytes? new-rope))
                       (old-folds (resolve-and-merge-folds old-bsnap (cfg-folds cfg)))
                       (new-folds (resolve-and-merge-folds buf-snap (cfg-folds cfg)))
                       (old-fold-spans (folds->row-spans old-rope old-folds))
                       (new-fold-spans (folds->row-spans new-rope new-folds)))
                  (let-values (((elo ehi enlo enhi)
                                (expand-dirty-interval-for-folds
                                 olo ohi nlo nhi old-fold-spans new-fold-spans
                                 old-max-r new-max-r)))
                    (if (not (and (= elo enlo)
                                  (= (- old-max-r ehi) (- new-max-r enhi))))
                        (project-display-snapshot buf-snap cfg)
                        (let ((vis-inlays (resolve-visible-inlays buf-snap (cfg-inlays cfg) new-folds)))
                          (let-values (((above-tbl below-tbl)
                                        (resolve-visible-blocks buf-snap (cfg-blocks cfg) new-folds)))
                            (let* ((dirty-vec (project-row-range new-rope has-raw? enlo enhi new-max-r
                                                                 vis-inlays new-folds
                                                                 above-tbl below-tbl
                                                                 (cfg-tab-width cfg)
                                                                 (cfg-wrap-width cfg)
                                                                 (cfg-measure-fn cfg)))
                                   (tree1 (splice-rows-tree-range old-tree old-max-r elo ehi dirty-vec))
                                   (tree2 (resplice-dynamic-blocks tree1 buf-snap new-rope has-raw? new-max-r
                                                                   cfg vis-inlays new-folds new-fold-spans
                                                                   above-tbl below-tbl enlo enhi)))
                              (%make-display-snapshot buf-snap (cfg-epoch cfg)
                                                      (cfg-tab-width cfg) (cfg-wrap-width cfg)
                                                      (cfg-measure-fn cfg) tree2
                                                      (vector-ref (sumtree-summary tree2) 4))))))))))))))))

(define (cache-should-replace? cur fresh)
  "Monotonic dominance test preventing a slower concurrent Fiber from overwriting
a newer cached `<display-snapshot>' (D-05)."
  (if (not cur)
      #t
      (let* ((c-ep (%display-snapshot-config-epoch cur))
             (f-ep (%display-snapshot-config-epoch fresh))
             (c-bs (display-snapshot-buffer-snapshot cur))
             (f-bs (display-snapshot-buffer-snapshot fresh))
             (c-ver (buffer-snapshot-version c-bs))
             (f-ver (buffer-snapshot-version f-bs))
             (c-sver (buffer-snapshot-syntax-version c-bs))
             (f-sver (buffer-snapshot-syntax-version f-bs)))
        (and (>= f-ep c-ep)
             (>= f-ver c-ver)
             (or (> f-ep c-ep)
                 (> f-ver c-ver)
                 (> f-sver c-sver))))))

(define (install-cached-snapshot! dmap fresh)
  (let ((box (%display-map-cache-box dmap)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (when (cache-should-replace? cur fresh)
          (unless (eq? (atomic-box-compare-and-swap! box cur fresh) cur)
            (loop)))))))

(define (display-map-snapshot dmap)
  "Return the current immutable `<display-snapshot>' for DMAP, reusing the cached
snapshot whenever buffer snapshot (`eq?') and display config epoch are unchanged,
and incrementally splicing in O(log R + ΔL) on buffer edits (D-02, D-05)."
  (assert-display-map 'display-map-snapshot dmap)
  (let* ((buf (display-map-buffer dmap))
         (buf-snap (buffer-snapshot buf))
         (cfg (atomic-box-ref (%display-map-config-box dmap)))
         (cached (atomic-box-ref (%display-map-cache-box dmap))))
    (if (and cached
             (eq? (display-snapshot-buffer-snapshot cached) buf-snap)
             (= (%display-snapshot-config-epoch cached) (cfg-epoch cfg)))
        cached
        (let ((fresh (if (and cached
                              (= (%display-snapshot-config-epoch cached) (cfg-epoch cfg)))
                         (incremental-project-display-snapshot buf cached buf-snap cfg)
                         (project-display-snapshot buf-snap cfg))))
          (install-cached-snapshot! dmap fresh)
          fresh))))

(define (resolve-snapshot who target)
  (cond
   ((display-snapshot? target) target)
   ((display-map? target) (display-map-snapshot target))
   (else
    (raise-assertion-error
     who
     (format #f "expected <display-snapshot> or <display-map>, got ~s" target)))))

;;; ============================================================================
;;; 7. O(log R) Row Lookup, Viewport Slicing & Bidirectional Coordinate Maps
;;; ============================================================================

(define (display-snapshot-row-at target row-idx)
  "Return the materialized `<display-row>' at 0-based display row ROW-IDX in O(log R)."
  (let* ((dsnap (resolve-snapshot 'display-snapshot-row-at target))
         (total (display-snapshot-row-count dsnap))
         (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
         (has-raw? (rope-has-raw-bytes? rope)))
    (assert-exact-int-range 'display-snapshot-row-at "row-idx" row-idx 0 (- total 1))
    (let descend ((node (%sumtree-root (display-snapshot-rows-sumtree dsnap)))
                  (acc-dr 0)
                  (acc-b 0)
                  (acc-br 0))
      (let ((h (node-height node))
            (ch (node-children node))
            (sums (node-child-summaries node)))
        (let loop ((i 0) (dr acc-dr) (b acc-b) (br acc-br))
          (let* ((cs (vector-ref sums i))
                 (next-dr (+ dr (vector-ref cs 0))))
            (if (> next-dr row-idx)
                (if (= h 1)
                    (materialize-raw-row (vector-ref ch i) rope has-raw? dr b br)
                    (descend (vector-ref ch i) dr b br))
                (loop (+ i 1)
                      next-dr
                      (+ b (vector-ref cs 2))
                      (+ br (vector-ref cs 3))))))))))

(define (display-snapshot-rows target start-row count)
  "Return a list of up to COUNT contiguous materialized `<display-row>'s starting
at START-ROW in O(log R + COUNT)."
  (let* ((dsnap (resolve-snapshot 'display-snapshot-rows target))
         (total (display-snapshot-row-count dsnap)))
    (assert-non-neg-int 'display-snapshot-rows "start-row" start-row)
    (assert-non-neg-int 'display-snapshot-rows "count" count)
    (if (or (= count 0) (>= start-row total))
        '()
        (let* ((rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
               (has-raw? (rope-has-raw-bytes? rope))
               (end-row (min total (+ start-row count)))
               (acc '()))
          (let walk ((node (%sumtree-root (display-snapshot-rows-sumtree dsnap)))
                     (base-dr 0)
                     (base-b 0)
                     (base-br 0))
            (let* ((h (node-height node))
                   (ch (node-children node))
                   (sums (node-child-summaries node))
                   (n (vector-length ch)))
              (let loop ((i 0) (dr base-dr) (b base-b) (br base-br))
                (when (and (< i n) (< dr end-row))
                  (let* ((cs (vector-ref sums i))
                         (next-dr (+ dr (vector-ref cs 0))))
                    (when (> next-dr start-row)
                      (if (= h 1)
                          (set! acc (cons (materialize-raw-row (vector-ref ch i)
                                                               rope has-raw? dr b br)
                                          acc))
                          (walk (vector-ref ch i) dr b br)))
                    (loop (+ i 1)
                          next-dr
                          (+ b (vector-ref cs 2))
                          (+ br (vector-ref cs 3))))))))
          (reverse acc)))))

(define (display-map-lines target start-row count)
  "Alias for `display-snapshot-rows'."
  (display-snapshot-rows target start-row count))

(define (find-content-row-for-byte dsnap target-byte)
  "O(log R) relative SumTree descent finding and materializing the first content
`<display-row>' owning TARGET-BYTE."
  (let* ((target-key (+ (* target-byte 2) 1))
         (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
         (has-raw? (rope-has-raw-bytes? rope))
         (root (%sumtree-root (display-snapshot-rows-sumtree dsnap))))
    (let descend ((node root) (acc-dr 0) (acc-b 0) (acc-br 0))
      (let* ((h (node-height node))
             (ch (node-children node))
             (sums (node-child-summaries node))
             (n (vector-length ch)))
        (let loop ((i 0) (dr acc-dr) (b acc-b) (br acc-br))
          (if (>= i n)
              #f
              (let* ((cs (vector-ref sums i))
                     (rel-k (vector-ref cs 5))
                     (abs-k (if (< rel-k 0) -1 (+ (* 2 b) rel-k))))
                (if (>= abs-k target-key)
                    (if (= h 1)
                        (materialize-raw-row (vector-ref ch i) rope has-raw? dr b br)
                        (descend (vector-ref ch i) dr b br))
                    (loop (+ i 1)
                          (+ dr (vector-ref cs 0))
                          (+ b (vector-ref cs 2))
                          (+ br (vector-ref cs 3)))))))))))

(define (row-byte->display-col row target-byte measure-fn)
  (let loop ((segs (display-row-segments row)) (col 0))
    (if (null? segs)
        col
        (let* ((seg (car segs))
               (kind (display-segment-kind seg))
               (b0 (display-segment-buffer-start-byte seg))
               (b1 (display-segment-buffer-end-byte seg))
               (c0 (display-segment-display-start-col seg))
               (c1 (display-segment-display-end-col seg)))
          (cond
           ((eq? kind 'inlay)
            (cond
             ((= b0 target-byte)
              (if (eq? (inlay-side (display-segment-meta seg)) 'after)
                  c0
                  (loop (cdr segs) c1)))
             ((> b0 target-byte) c0)
             (else (loop (cdr segs) c1))))

           ((or (eq? kind 'fold-placeholder) (eq? kind 'tab-spaces))
            (cond
             ((and (>= target-byte b0) (< target-byte b1)) c0)
             ((> b0 target-byte) c0)
             (else (loop (cdr segs) c1))))

           ;; 'buffer segment
           (else
            (cond
             ((and (>= target-byte b0) (< target-byte b1))
              (let* ((text (display-segment-text seg))
                     (offs (%display-segment-raw-offsets seg))
                     (c-idx (if offs
                                (raw-offsets-bytes->char-index offs (- target-byte b0))
                                (string-bytes->char-index text (- target-byte b0))))
                     (prefix (substring text 0 c-idx)))
                (call-with-values
                  (lambda () (measure-fn prefix c0 #f))
                  (lambda (_n end-c) end-c))))
             ((> b0 target-byte) c0)
             (else (loop (cdr segs) c1)))))))))

(define (buffer-byte->display-point target byte-off)
  "Translate buffer byte offset BYTE-OFF to `<display-point>' in O(log R)."
  (let* ((dsnap (resolve-snapshot 'buffer-byte->display-point target))
         (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
         (total (rope-byte-length rope)))
    (assert-exact-int-range 'buffer-byte->display-point "byte-off" byte-off 0 total)
    (let* ((row (find-content-row-for-byte dsnap byte-off))
           (measure-fn (%display-snapshot-measure-fn dsnap)))
      (unless row
        (raise-assertion-error 'buffer-byte->display-point
                               (format #f "no content row owns byte ~a" byte-off)))
      (%make-display-point (display-row-index row)
                           (row-byte->display-col row byte-off measure-fn)))))

(define (display-point->buffer-byte target dpt)
  "Translate `<display-point>' DPT to its buffer byte offset in O(log R)."
  (unless (display-point? dpt)
    (raise-assertion-error 'display-point->buffer-byte
                           (format #f "expected <display-point>, got ~s" dpt)))
  (let* ((dsnap (resolve-snapshot 'display-point->buffer-byte target))
         (total-rows (display-snapshot-row-count dsnap))
         (clamped-row (min (display-point-row dpt) (- total-rows 1)))
         (target-col (display-point-col dpt))
         (row (display-snapshot-row-at dsnap clamped-row))
         (measure-fn (%display-snapshot-measure-fn dsnap)))
    (if (eq? (display-row-kind row) 'block-line)
        (display-row-buffer-start-byte row)
        (let ((segs (display-row-segments row)))
          (if (null? segs)
              (display-row-buffer-start-byte row)
              (let loop ((rest segs))
                (if (null? rest)
                    (display-row-buffer-end-byte row)
                    (let* ((seg (car rest))
                           (kind (display-segment-kind seg))
                           (b0 (display-segment-buffer-start-byte seg))
                           (b1 (display-segment-buffer-end-byte seg))
                           (c0 (display-segment-display-start-col seg))
                           (c1 (display-segment-display-end-col seg)))
                      (cond
                       ((< target-col c0) b0)
                       ((< target-col c1)
                        (if (eq? kind 'buffer)
                            (let ((text (display-segment-text seg))
                                  (offs (%display-segment-raw-offsets seg)))
                              (call-with-values
                                (lambda () (measure-fn text c0 target-col))
                                (lambda (fit-n _end-c)
                                  (min b1 (+ b0 (if offs
                                                    (u32vector-ref offs fit-n)
                                                    (string-prefix-utf8-bytes text fit-n)))))))
                            b0))
                       (else (loop (cdr rest))))))))))))

(define (buffer-point->display-point target row col-bytes)
  "Translate 0-based buffer point `(ROW, COL-BYTES)` to `<display-point>' in O(log N + log R)."
  (let* ((dsnap (resolve-snapshot 'buffer-point->display-point target))
         (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
         (b (rope-point->byte rope row col-bytes)))
    (buffer-byte->display-point dsnap b)))

(define (display-point->buffer-point target dpt)
  "Translate `<display-point>' DPT to `(cons buf-row buf-col-bytes)' in O(log R + log N)."
  (let* ((dsnap (resolve-snapshot 'display-point->buffer-point target))
         (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
         (b (display-point->buffer-byte dsnap dpt)))
    (call-with-values
      (lambda () (rope-byte->point rope b))
      cons)))
