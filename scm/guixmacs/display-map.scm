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
;;; summarized by an associative 8-slot relative monoid:
;;;   #(display-rows content-rows byte-span buf-row-span max-cols max-rel-upper-key
;;;     soft-wrap-rows max-content-cols)
;;; enabling O(log R + ΔL) incremental splicing on buffer edits via `buffer-deltas-since',
;;; O(log R + log D + ΔL) incremental splicing on localized decoration mutations (G6a),
;;; subtree-pruned / viewport-first cooperative background-Fiber rewrapping on wrap-width
;;; changes (G6b), O(log R) bidirectional buffer-byte/point <-> display-point translation
;;; (byte-exact even on raw 0x80..0xFF bytes), and O(log R + K) viewport materialization.
;;; INV-B5: zero eager (fibers ...) or (system repl ...) imports.

(define-module (guixmacs display-map)
  #:use-module (srfi srfi-1)
  #:use-module (srfi srfi-4)
  #:use-module (srfi srfi-9)
  #:use-module (srfi srfi-9 gnu)
  #:use-module (srfi srfi-11)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs kernel raw)
  #:use-module ((guixmacs env) #:select (monotonic-ns))
  #:use-module (guixmacs sumtree)
  #:use-module (guixmacs rope)
  #:use-module (guixmacs buffer)
  ;; INV-B5: strictly lazy Fibers autoloads (avoid shadowing core `wait')
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers conditions) (make-condition signal-condition! wait-operation)
  #:autoload (fibers operations) (perform-operation)
  #:autoload (fibers scheduler) (yield-current-task)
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
            display-map-inlay-count
            display-map-inlay-map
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
            display-map-fold-count
            display-map-fold-map
            ;; Stage 3 & 4: Tabs, Wraps, Graphemes & Pluggable Measurement (G3/G4/G5)
            default-terminal-char-width
            default-terminal-grapheme-width
            string-grapheme-boundaries
            default-measure-line-fn
            default-break-opportunities-fn
            display-map-tab-width
            display-map-set-tab-width!
            display-map-wrap-width
            display-map-set-wrap-width!
            display-map-measure-line-fn
            display-map-set-measure-line-fn!
            display-map-break-opportunities-fn
            display-map-set-break-opportunities-fn!
            display-map-continuation-indent
            display-map-set-continuation-indent!
            display-map-viewport
            display-map-set-viewport!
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
            display-map-block-count
            display-map-block-map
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
            display-snapshot-break-opportunities-fn
            display-snapshot-continuation-indent
            display-snapshot-rewrap-complete?
            display-snapshot-rows-sumtree
            display-snapshot-row-at
            display-snapshot-rows
            display-map-lines
            <display-map>
            display-map?
            make-display-map
            display-map-buffer
            display-map-snapshot
            ;; Background cooperative rewrap Fiber (G6b)
            display-map-rewrap-now!
            start-display-map-rewrap-fiber!
            stop-display-map-rewrap-fiber!
            display-map-rewrap-fiber-running?
            ;; Two-generation viewport row layout cache (G7)
            display-map-end-frame!
            display-map-clear-row-cache!
            display-map-row-cache-limit
            display-map-row-cache-stats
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
(define* (decode-bv-with-byte-offsets bv #:optional (start 0)
                                      (count (- (bytevector-length bv) start)))
  (let* ((end (+ start count))
         (chars-rev '())
         (offs-rev '()))
    (let loop ((i start) (nchars 0))
      (if (>= i end)
          (let* ((s (make-string nchars))
                 (offs (make-u32vector (+ nchars 1) 0)))
            (u32vector-set! offs nchars count)
            (let fill ((idx (- nchars 1)) (cs chars-rev) (os offs-rev))
              (when (>= idx 0)
                (string-set! s idx (car cs))
                (u32vector-set! offs idx (car os))
                (fill (- idx 1) (cdr cs) (cdr os))))
            (values s offs))
          (let ((b0 (bytevector-u8-ref bv i))
                (rel (- i start)))
            (cond
             ((< b0 #x80)
              (set! chars-rev (cons (integer->char b0) chars-rev))
              (set! offs-rev (cons rel offs-rev))
              (loop (+ i 1) (+ nchars 1)))
             ((and (>= b0 #xC2) (<= b0 #xDF) (< (+ i 1) end))
              (let ((b1 (bytevector-u8-ref bv (+ i 1))))
                (if (= (logand b1 #xC0) #x80)
                    (let ((cp (logior (ash (logand b0 #x1F) 6) (logand b1 #x3F))))
                      (set! chars-rev (cons (integer->char cp) chars-rev))
                      (set! offs-rev (cons rel offs-rev))
                      (loop (+ i 2) (+ nchars 1)))
                    (begin
                      (set! chars-rev (cons #\xFFFD chars-rev))
                      (set! offs-rev (cons rel offs-rev))
                      (loop (+ i 1) (+ nchars 1))))))
             ((and (>= b0 #xE0) (<= b0 #xEF) (< (+ i 2) end))
              (let* ((b1 (bytevector-u8-ref bv (+ i 1)))
                     (b2 (bytevector-u8-ref bv (+ i 2)))
                     (lo1 (if (= b0 #xE0) #xA0 #x80))
                     (hi1 (if (= b0 #xED) #x9F #xBF)))
                (if (and (>= b1 lo1) (<= b1 hi1) (= (logand b2 #xC0) #x80))
                    (let ((cp (logior (ash (logand b0 #x0F) 12)
                                      (ash (logand b1 #x3F) 6)
                                      (logand b2 #x3F))))
                      (set! chars-rev (cons (integer->char cp) chars-rev))
                      (set! offs-rev (cons rel offs-rev))
                      (loop (+ i 3) (+ nchars 1)))
                    (begin
                      (set! chars-rev (cons #\xFFFD chars-rev))
                      (set! offs-rev (cons rel offs-rev))
                      (loop (+ i 1) (+ nchars 1))))))
             ((and (>= b0 #xF0) (<= b0 #xF4) (< (+ i 3) end))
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
                      (set! offs-rev (cons rel offs-rev))
                      (loop (+ i 4) (+ nchars 1)))
                    (begin
                      (set! chars-rev (cons #\xFFFD chars-rev))
                      (set! offs-rev (cons rel offs-rev))
                      (loop (+ i 1) (+ nchars 1))))))
             (else
              (set! chars-rev (cons #\xFFFD chars-rev))
              (set! offs-rev (cons rel offs-rev))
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

(define* (slice-rope-text-and-offsets rope start-byte end-byte has-raw? #:optional (cc #f))
  "Slice `[START-BYTE .. END-BYTE)' from ROPE (reusing chunk cursor CC when
provided). Returns `(values text raw-offsets-or-#f)'."
  (cond
   ((= start-byte end-byte)
    (values "" (and has-raw? (make-u32vector 1 0))))
   ((not has-raw?)
    (values (if cc
                (rope-chunk-cursor-slice->string! cc start-byte end-byte #:lossy? #t)
                (rope-slice->string rope start-byte end-byte #:lossy? #t))
            #f))
   (cc
    (if (>= start-byte (rope-chunk-cursor-byte-offset cc))
        (rope-chunk-cursor-seek-forward-byte! cc start-byte)
        (rope-chunk-cursor-seek-byte! cc start-byte))
    (let* ((cbv (rope-chunk-cursor-bytes cc))
           (off (rope-chunk-cursor-local-offset cc))
           (clen (bytevector-length cbv))
           (len (- end-byte start-byte)))
      (if (<= (+ off len) clen)
          (begin
            (rope-chunk-cursor-seek-forward-byte! cc end-byte)
            (decode-bv-with-byte-offsets cbv off len))
          (decode-bv-with-byte-offsets
           (rope-chunk-cursor-slice->bytevector! cc start-byte end-byte)))))
   (else
    (decode-bv-with-byte-offsets (rope-slice->bytevector rope start-byte end-byte)))))

(define %max-continuation-indent 256)
(define %continuation-indent-headroom 8)

(define-once %shared-space-table
  (let ((v (make-vector (+ %max-continuation-indent 1) "")))
    (do ((i 1 (+ i 1)))
        ((> i %max-continuation-indent) v)
      (vector-set! v i (make-string i #\space)))))

(define (get-space-string n)
  (if (<= n %max-continuation-indent)
      (vector-ref %shared-space-table n)
      (make-string n #\space)))

(define (codepoint-terminal-width cp)
  (gm-unicode-char-width cp))

(define (default-terminal-char-width ch)
  "Return terminal cell width (0, 1, or 2) for Unicode character CH."
  (gm-unicode-char-width ch))

(define (default-terminal-grapheme-width text)
  "Return total terminal cell width of TEXT measured by UAX #29 extended grapheme clusters (G4)."
  (unless (string? text)
    (raise-assertion-error 'default-terminal-grapheme-width
                           (format #f "expected string, got ~s" text)))
  (cdr (gm-string-measure-graphemes text 0 #f)))

(define (string-grapheme-boundaries text)
  "Return ascending list of character boundary indices `'(0 ... len)` for UAX #29
extended grapheme clusters in TEXT (G4)."
  (unless (string? text)
    (raise-assertion-error 'string-grapheme-boundaries
                           (format #f "expected string, got ~s" text)))
  (gm-string-grapheme-boundaries text))

(define (default-measure-line-fn text start-col max-width)
  "Default monospace/terminal `measure-line-fn' respecting UAX #29 extended grapheme
clusters and build-time generated Unicode width tables (G4).
Returns `(values fit-char-count end-col)' for TEXT starting at START-COL under MAX-WIDTH
(`#f' means unlimited)."
  (let ((p (gm-string-measure-graphemes text start-col max-width)))
    (values (car p) (cdr p))))

(define (default-break-opportunities-fn text)
  "Default word-wrap `break-opportunities-fn' returning ascending character offsets
after breaking horizontal whitespace and hyphens / soft-hyphen / ZWSP, aligned to
UAX #29 extended grapheme cluster boundaries (G3)."
  (unless (string? text)
    (raise-assertion-error 'default-break-opportunities-fn
                           (format #f "expected string, got ~s" text)))
  (gm-string-default-breaks text))

(define (measure-consume-one-grapheme measure-fn text start-col)
  "Consume at least 1 complete UAX #29 extended grapheme cluster from TEXT when
`measure-fn' returned 0 fit chars at row start (anti-stall guarantee, G4)."
  (let ((len (string-length text)))
    (if (= len 0)
        (values 0 start-col)
        (let* ((base-end (cdr (gm-string-grapheme-info text 0)))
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
;;; 3. Relative <raw-display-row> & Associative 8-Slot SumTree Monoid (D-02, G6b)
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

;; Summary vector:
;;   #(display-rows content-rows byte-span buf-row-span max-cols max-rel-upper-key
;;     soft-wrap-rows max-content-cols)
;; Identity:
;;   #(0            0            0         0            0        -1
;;     0              0)
(define %empty-row-summary (vector 0 0 0 0 0 -1 0 0))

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
            (max a-key b-shifted)
            (+ (vector-ref a 6) (vector-ref b 6))
            (max (vector-ref a 7) (vector-ref b 7)))))

(define (row-item-summary raw)
  (let* ((kind (raw-row-kind raw))
         (is-block? (eq? kind 'block-line))
         (is-wrap? (eq? kind 'soft-wrap))
         (cols (raw-row-display-cols raw))
         (rel-end (raw-row-rel-b-end raw))
         (key (if is-block?
                  -1
                  (+ (* rel-end 2) (if (raw-row-owns-end-inclusive? raw) 1 0)))))
    (vector 1
            (if is-block? 0 1)
            (raw-row-byte-advance raw)
            (raw-row-buf-row-advance raw)
            cols
            key
            (if is-wrap? 1 0)
            (if is-block? 0 cols))))

(define-once %display-row-sumtree-spec
  (make-sumtree-spec #:empty-summary %empty-row-summary
                     #:add-summary row-summary-add
                     #:item-summary row-item-summary))

(define* (materialize-raw-row raw rope has-raw? abs-drow abs-byte abs-buf-row #:optional (cc #f))
  "Materialize public `<display-row>' and `<display-segment>'s from RAW at
`(ABS-DROW, ABS-BYTE, ABS-BUF-ROW)', reusing chunk cursor CC when provided."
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
                (let-values (((txt offs) (slice-rope-text-and-offsets rope b-start b-end has-raw? cc)))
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
                         (let-values (((txt offs) (slice-rope-text-and-offsets rope sb0 sb1 has-raw? cc)))
                           (%make-display-segment 'buffer txt sb0 sb1 sc0 sc1 smeta offs))
                         (%make-display-segment skind (or stxt "") sb0 sb1 sc0 sc1 smeta #f))))
                 rsegs)))))
    (%make-display-row abs-drow kind buf-row b-start b-end cols segs)))

;;; ============================================================================
;;; 4. <display-snapshot> & <display-map> State
;;; ============================================================================

(define %max-config-deltas 128)
(define %config-deltas-trim-slack 32)
(define %max-incremental-clear-items 64)
(define %default-viewport-rows 120)
(define %default-row-cache-limit 512)

;; Two-generation `eq?'-keyed viewport `<display-row>' cache (G7):
;;   - Keys are `<raw-display-row>' objects (which keep `eq?' identity across
;;     incremental splices for all unchanged rows); values are immutable `<display-row>'.
;;   - Each frame / batch promotes hits from `prev-tbl' to `cur-tbl', and rotation
;;     (`display-map-end-frame!' or automatic cap at `max-entries') drops stale rows,
;;     strictly bounding memory to `<= 2 * max-entries' rows with zero LRU overhead.
;;   - Protected by a Fibers-safe `with-nonblocking-lock' acquired once per viewport batch.
(define-hot-record-type <row-layout-cache>
  (%make-row-layout-cache lock max-entries init-buckets
                          cur-tbl cur-count
                          prev-tbl prev-count
                          plan-break-fn plan-cur-tbl plan-cur-count
                          plan-prev-tbl plan-prev-count
                          hits reindexed misses flips)
  row-layout-cache?
  (lock           row-cache-lock)
  (max-entries    row-cache-max-entries)
  (init-buckets   row-cache-init-buckets)
  (cur-tbl        row-cache-cur-tbl        set-row-cache-cur-tbl!)
  (cur-count      row-cache-cur-count      set-row-cache-cur-count!)
  (prev-tbl       row-cache-prev-tbl       set-row-cache-prev-tbl!)
  (prev-count     row-cache-prev-count     set-row-cache-prev-count!)
  (plan-break-fn  row-cache-plan-break-fn  set-row-cache-plan-break-fn!)
  (plan-cur-tbl   row-cache-plan-cur-tbl   set-row-cache-plan-cur-tbl!)
  (plan-cur-count row-cache-plan-cur-count set-row-cache-plan-cur-count!)
  (plan-prev-tbl  row-cache-plan-prev-tbl  set-row-cache-plan-prev-tbl!)
  (plan-prev-count row-cache-plan-prev-count set-row-cache-plan-prev-count!)
  (hits           row-cache-hits           set-row-cache-hits!)
  (reindexed      row-cache-reindexed      set-row-cache-reindexed!)
  (misses         row-cache-misses         set-row-cache-misses!)
  (flips          row-cache-flips          set-row-cache-flips!))

(define (make-row-layout-cache limit)
  (if (= limit 0)
      (%make-row-layout-cache #f 0 0 #f 0 #f 0 #f #f 0 #f 0 0 0 0 0)
      (let ((buckets (min 128 (max 16 limit))))
        (%make-row-layout-cache (make-nonblocking-lock)
                                limit
                                buckets
                                (make-hash-table buckets) 0
                                (make-hash-table buckets) 0
                                #f
                                (make-hash-table buckets) 0
                                (make-hash-table buckets) 0
                                0 0 0 0))))

(define (rotate-row-cache-locked! cache)
  (if (and (= (row-cache-cur-count cache) 0)
           (= (row-cache-prev-count cache) 0)
           (= (row-cache-plan-cur-count cache) 0)
           (= (row-cache-plan-prev-count cache) 0))
      #f
      (let ((buckets (row-cache-init-buckets cache)))
        (set-row-cache-prev-tbl! cache (row-cache-cur-tbl cache))
        (set-row-cache-prev-count! cache (row-cache-cur-count cache))
        (set-row-cache-cur-tbl! cache (make-hash-table buckets))
        (set-row-cache-cur-count! cache 0)
        (set-row-cache-plan-prev-tbl! cache (row-cache-plan-cur-tbl cache))
        (set-row-cache-plan-prev-count! cache (row-cache-plan-cur-count cache))
        (set-row-cache-plan-cur-tbl! cache (make-hash-table buckets))
        (set-row-cache-plan-cur-count! cache 0)
        (set-row-cache-flips! cache (+ (row-cache-flips cache) 1))
        #t)))

(define (clear-row-cache-locked! cache)
  (when (or (> (row-cache-cur-count cache) 0)
            (> (row-cache-prev-count cache) 0)
            (> (row-cache-plan-cur-count cache) 0)
            (> (row-cache-plan-prev-count cache) 0))
    (let ((buckets (row-cache-init-buckets cache)))
      (set-row-cache-cur-tbl! cache (make-hash-table buckets))
      (set-row-cache-cur-count! cache 0)
      (set-row-cache-prev-tbl! cache (make-hash-table buckets))
      (set-row-cache-prev-count! cache 0)
      (set-row-cache-plan-break-fn! cache #f)
      (set-row-cache-plan-cur-tbl! cache (make-hash-table buckets))
      (set-row-cache-plan-cur-count! cache 0)
      (set-row-cache-plan-prev-tbl! cache (make-hash-table buckets))
      (set-row-cache-plan-prev-count! cache 0)))
  #t)

(define (rebase-display-segments segs delta-b)
  (map (lambda (seg)
         (%make-display-segment (display-segment-kind seg)
                                (display-segment-text seg)
                                (+ (display-segment-buffer-start-byte seg) delta-b)
                                (+ (display-segment-buffer-end-byte seg) delta-b)
                                (display-segment-display-start-col seg)
                                (display-segment-display-end-col seg)
                                (display-segment-meta seg)
                                (%display-segment-raw-offsets seg)))
       segs))

(define (materialize-or-reuse-row-locked! cache raw rope has-raw?
                                          abs-drow abs-byte abs-buf-row get-cc!)
  (let* ((cur-tbl (row-cache-cur-tbl cache))
         (cur-hit (hashq-ref cur-tbl raw #f))
         (from-cur? (and cur-hit #t))
         (hit (or cur-hit (hashq-ref (row-cache-prev-tbl cache) raw #f))))
    (if (not hit)
        (let ((fresh (materialize-raw-row raw rope has-raw?
                                          abs-drow abs-byte abs-buf-row (get-cc!))))
          (hashq-set! cur-tbl raw fresh)
          (set-row-cache-cur-count! cache (+ (row-cache-cur-count cache) 1))
          (set-row-cache-misses! cache (+ (row-cache-misses cache) 1))
          fresh)
        (let* ((target-buf-row (+ abs-buf-row (raw-row-rel-buf-row raw)))
               (target-b-start (+ abs-byte (raw-row-rel-b-start raw)))
               (delta-b (- target-b-start (display-row-buffer-start-byte hit))))
          (if (and (= delta-b 0)
                   (= abs-drow (display-row-index hit))
                   (= target-buf-row (display-row-buffer-row hit)))
              (begin
                (unless from-cur?
                  (hashq-set! cur-tbl raw hit)
                  (set-row-cache-cur-count! cache (+ (row-cache-cur-count cache) 1)))
                (set-row-cache-hits! cache (+ (row-cache-hits cache) 1))
                hit)
              (let* ((segs (if (= delta-b 0)
                               (display-row-segments hit)
                               (rebase-display-segments (display-row-segments hit) delta-b)))
                     (rebased (%make-display-row abs-drow
                                                 (display-row-kind hit)
                                                 target-buf-row
                                                 target-b-start
                                                 (+ (display-row-buffer-end-byte hit) delta-b)
                                                 (display-row-display-cols hit)
                                                 segs)))
                (hashq-set! cur-tbl raw rebased)
                (unless from-cur?
                  (set-row-cache-cur-count! cache (+ (row-cache-cur-count cache) 1)))
                (set-row-cache-reindexed! cache (+ (row-cache-reindexed cache) 1))
                rebased))))))

(define-hot-record-type <display-snapshot>
  (%make-display-snapshot buf-snap config rows-tree max-cols pending-rewrap row-cache)
  display-snapshot?
  (buf-snap display-snapshot-buffer-snapshot)
  (config %display-snapshot-config)
  (rows-tree display-snapshot-rows-sumtree)
  (max-cols display-snapshot-max-cols)
  (pending-rewrap %display-snapshot-pending-rewrap)
  (row-cache %display-snapshot-row-cache))

(define (%display-snapshot-config-epoch dsnap)
  (cfg-epoch (%display-snapshot-config dsnap)))

(define (%display-snapshot-layout-epoch dsnap)
  (cfg-layout-epoch (%display-snapshot-config dsnap)))

(define (%display-snapshot-measure-fn dsnap)
  (cfg-measure-fn (%display-snapshot-config dsnap)))

(define (display-snapshot-tab-width dsnap)
  (unless (display-snapshot? dsnap)
    (raise-assertion-error 'display-snapshot-tab-width
                           (format #f "expected <display-snapshot>, got ~s" dsnap)))
  (cfg-tab-width (%display-snapshot-config dsnap)))

(define (display-snapshot-wrap-width dsnap)
  (unless (display-snapshot? dsnap)
    (raise-assertion-error 'display-snapshot-wrap-width
                           (format #f "expected <display-snapshot>, got ~s" dsnap)))
  (cfg-wrap-width (%display-snapshot-config dsnap)))

(define (display-snapshot-break-opportunities-fn dsnap)
  (unless (display-snapshot? dsnap)
    (raise-assertion-error 'display-snapshot-break-opportunities-fn
                           (format #f "expected <display-snapshot>, got ~s" dsnap)))
  (cfg-break-fn (%display-snapshot-config dsnap)))

(define (display-snapshot-continuation-indent dsnap)
  (unless (display-snapshot? dsnap)
    (raise-assertion-error 'display-snapshot-continuation-indent
                           (format #f "expected <display-snapshot>, got ~s" dsnap)))
  (cfg-cont-indent (%display-snapshot-config dsnap)))

(define (display-snapshot-rewrap-complete? dsnap)
  "Return `#t' when DSNAP has no remaining off-screen background rewrap work (G6b)."
  (unless (display-snapshot? dsnap)
    (raise-assertion-error 'display-snapshot-rewrap-complete?
                           (format #f "expected <display-snapshot>, got ~s" dsnap)))
  (null? (%display-snapshot-pending-rewrap dsnap)))

(set-record-type-printer!
 <display-snapshot>
 (lambda (ds port)
   (format port "#<display-snapshot v~a rows=~a max-cols=~a tab=~a wrap=~a~a>"
           (buffer-snapshot-version (display-snapshot-buffer-snapshot ds))
           (display-snapshot-row-count ds)
           (display-snapshot-max-cols ds)
           (display-snapshot-tab-width ds)
           (display-snapshot-wrap-width ds)
           (if (null? (%display-snapshot-pending-rewrap ds)) "" " rewrapping"))))

(define (display-snapshot-row-count dsnap)
  (unless (display-snapshot? dsnap)
    (raise-assertion-error 'display-snapshot-row-count
                           (format #f "expected <display-snapshot>, got ~s" dsnap)))
  (vector-ref (sumtree-summary (display-snapshot-rows-sumtree dsnap)) 0))

;; Locus-keyed ordered decoration maps (P3 / R3 / G2):
;;   - Primary keys are `(cons anchor id)` ordered by `locus-id<?` (edit-invariant
;;     CRDT total order whose resolved byte offsets are monotonically non-decreasing).
;;   - `folds` carries a G2 subtree max `end-anchor` augmentation for O(log D + k)
;;     interval overlap pruning without scanning distant folds.
;;   - Paired `*-ids` maps (`id -> record`) provide O(log D) removal by ID and
;;     exact insertion-order enumeration for `display-map-{inlays,folds,blocks}`.
(define (locus-id<? a b)
  (let ((aa (car a)) (ba (car b)))
    (cond
     ((anchor-locus<? aa ba) #t)
     ((anchor-locus<? ba aa) #f)
     (else (< (cdr a) (cdr b))))))

(define-once %empty-locus-map (make-sumtree-map locus-id<?))
(define-once %empty-id-map (make-sumtree-map <))
(define-once %empty-fold-map
  (make-sumtree-map locus-id<?
                    #:empty-aug %anchor-min
                    #:entry-aug (lambda (_k fr) (fold-range-end-anchor fr))
                    #:add-aug (lambda (a b) (if (anchor-locus<? a b) b a))))

;; Immutable config bundle stored inside atomic-box for lock-free updates.
;; `epoch' increments on every observable config mutation; `layout-epoch' only
;; increments on global layout invalidations (tab-width, measure-line-fn, or
;; large bulk clears). `deltas' records newest-first `(from-ep to-ep . anchor-pairs)'
;; entries for O(log R + log D + ΔL) incremental splicing (G6a/G6b).
(define-hot-record-type <display-config>
  (%make-display-config epoch layout-epoch deltas delta-count
                        tab-width wrap-width measure-fn
                        break-fn cont-indent
                        inlays inlay-ids
                        folds fold-ids
                        blocks block-ids dyn-blocks)
  display-config?
  (epoch        cfg-epoch)
  (layout-epoch cfg-layout-epoch)
  (deltas       cfg-deltas)
  (delta-count  cfg-delta-count)
  (tab-width    cfg-tab-width)
  (wrap-width   cfg-wrap-width)
  (measure-fn   cfg-measure-fn)
  (break-fn     cfg-break-fn)
  (cont-indent  cfg-cont-indent)
  (inlays       cfg-inlays)
  (inlay-ids    cfg-inlay-ids)
  (folds        cfg-folds)
  (fold-ids     cfg-fold-ids)
  (blocks       cfg-blocks)
  (block-ids    cfg-block-ids)
  (dyn-blocks   cfg-dyn-blocks))

(define (validate-break-opportunities-fn who fn)
  (when (and fn (not (procedure? fn)))
    (raise-assertion-error who
                           (format #f "break-opportunities-fn must be #f or a procedure, got ~s"
                                   fn))))

(define (validate-continuation-indent who val)
  (unless (or (eq? val 'same)
              (not val)
              (and (integer? val) (exact? val)
                   (>= val 0) (<= val %max-continuation-indent)))
    (raise-assertion-error
     who
     (format #f "continuation-indent must be 'same, #f, or an exact integer in [0, ~a], got ~s"
             %max-continuation-indent val))))

(define (push-config-delta c new-epoch anchor-pairs)
  (let ((cnt (+ (cfg-delta-count c) 1))
        (lst (cons (cons* (cfg-epoch c) new-epoch anchor-pairs)
                   (cfg-deltas c))))
    (if (> cnt (+ %max-config-deltas %config-deltas-trim-slack))
        (values (take lst %max-config-deltas) %max-config-deltas)
        (values lst cnt))))

(define-hot-record-type <display-map>
  (%make-display-map buffer config-box next-id-box cache-box
                     viewport-box rewrap-session-box row-cache)
  display-map?
  (buffer display-map-buffer)
  (config-box %display-map-config-box)
  (next-id-box %display-map-next-id-box)
  (cache-box %display-map-cache-box)
  (viewport-box %display-map-viewport-box)
  (rewrap-session-box %display-map-rewrap-session-box)
  (row-cache %display-map-row-cache))

(set-record-type-printer!
 <display-map>
 (lambda (dm port)
   (let ((cfg (atomic-box-ref (%display-map-config-box dm))))
     (format port "#<display-map buf=~s tab=~a wrap=~a inlays=~a folds=~a blocks=~a>"
             (buffer-name (display-map-buffer dm))
             (cfg-tab-width cfg)
             (cfg-wrap-width cfg)
             (sumtree-map-size (cfg-inlays cfg))
             (sumtree-map-size (cfg-folds cfg))
             (sumtree-map-size (cfg-blocks cfg))))))

(define (assert-display-map who obj)
  (unless (display-map? obj)
    (raise-assertion-error who (format #f "expected <display-map>, got ~s" obj))))

(define (update-config! dmap fn)
  (let ((box (%display-map-config-box dmap)))
    (let loop ()
      (let* ((old (atomic-box-ref box))
             (new (fn old)))
        (if (eq? old new)
            old
            (if (eq? (atomic-box-compare-and-swap! box old new) old)
                new
                (loop)))))))

(define* (make-display-map buffer
                           #:key
                           (tab-width 8)
                           (wrap-width #f)
                           (measure-line-fn default-measure-line-fn)
                           (break-opportunities-fn default-break-opportunities-fn)
                           (continuation-indent 'same)
                           (row-cache-limit %default-row-cache-limit))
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
  (validate-break-opportunities-fn 'make-display-map break-opportunities-fn)
  (validate-continuation-indent 'make-display-map continuation-indent)
  (let ((eff-limit (if (not row-cache-limit)
                       0
                       (begin
                         (assert-non-neg-int 'make-display-map "row-cache-limit" row-cache-limit)
                         row-cache-limit))))
    (%make-display-map buffer
                       (make-atomic-box (%make-display-config 0 0 '() 0
                                                              tab-width wrap-width
                                                              measure-line-fn
                                                              break-opportunities-fn
                                                              continuation-indent
                                                              %empty-locus-map %empty-id-map
                                                              %empty-fold-map %empty-id-map
                                                              %empty-locus-map %empty-id-map
                                                              %empty-id-map))
                       (make-atomic-box 0)
                       (make-atomic-box #f)
                       (make-atomic-box (cons 0 %default-viewport-rows))
                       (make-atomic-box #f)
                       (make-row-layout-cache eff-limit))))

;;; --- Two-generation viewport row cache controls (G7) ---

(define (display-map-end-frame! dmap)
  "Rotate DMAP's two-generation viewport row cache (`previous <- current`,
`current <- empty'), dropping rows not accessed during the finished frame (G7)."
  (assert-display-map 'display-map-end-frame! dmap)
  (let ((cache (%display-map-row-cache dmap)))
    (when (> (row-cache-max-entries cache) 0)
      (with-nonblocking-lock (row-cache-lock cache)
        (lambda () (rotate-row-cache-locked! cache))))
    #t))

(define (display-map-clear-row-cache! dmap)
  "Drop all cached materialized `<display-row>'s in DMAP's viewport cache (G7)."
  (assert-display-map 'display-map-clear-row-cache! dmap)
  (let ((cache (%display-map-row-cache dmap)))
    (when (> (row-cache-max-entries cache) 0)
      (with-nonblocking-lock (row-cache-lock cache)
        (lambda () (clear-row-cache-locked! cache))))
    #t))

(define (display-map-row-cache-limit dmap)
  "Return DMAP's per-generation viewport row-cache entry limit (`0' when disabled)."
  (assert-display-map 'display-map-row-cache-limit dmap)
  (row-cache-max-entries (%display-map-row-cache dmap)))

(define (display-map-row-cache-stats dmap)
  "Return an alist of telemetry counters for DMAP's two-generation viewport row cache."
  (assert-display-map 'display-map-row-cache-stats dmap)
  (let ((cache (%display-map-row-cache dmap)))
    (if (= (row-cache-max-entries cache) 0)
        '((current-entries . 0)
          (previous-entries . 0)
          (limit . 0)
          (hits . 0)
          (reindexed . 0)
          (misses . 0)
          (flips . 0))
        (with-nonblocking-lock (row-cache-lock cache)
          (lambda ()
            `((current-entries . ,(row-cache-cur-count cache))
              (previous-entries . ,(row-cache-prev-count cache))
              (limit . ,(row-cache-max-entries cache))
              (hits . ,(row-cache-hits cache))
              (reindexed . ,(row-cache-reindexed cache))
              (misses . ,(row-cache-misses cache))
              (flips . ,(row-cache-flips cache))))))))

;;; --- Config & viewport accessors / mutators ---

(define (display-map-viewport dmap)
  "Return DMAP's viewport hint as `(cons start-display-row visible-rows)'."
  (assert-display-map 'display-map-viewport dmap)
  (atomic-box-ref (%display-map-viewport-box dmap)))

(define (display-map-set-viewport! dmap start-row visible-rows)
  "Update DMAP's viewport hint `(START-ROW . VISIBLE-ROWS)' used for
viewport-first incremental rewrapping (G6b)."
  (assert-display-map 'display-map-set-viewport! dmap)
  (assert-non-neg-int 'display-map-set-viewport! "start-row" start-row)
  (assert-pos-int 'display-map-set-viewport! "visible-rows" visible-rows)
  (let ((vp (cons start-row visible-rows)))
    (atomic-box-set! (%display-map-viewport-box dmap) vp)
    vp))

(define (display-map-tab-width dmap)
  (assert-display-map 'display-map-tab-width dmap)
  (cfg-tab-width (atomic-box-ref (%display-map-config-box dmap))))

(define (display-map-set-tab-width! dmap width)
  (assert-display-map 'display-map-set-tab-width! dmap)
  (assert-pos-int 'display-map-set-tab-width! "tab-width" width)
  (update-config! dmap
    (lambda (c)
      (if (= (cfg-tab-width c) width)
          c
          (%make-display-config (+ (cfg-epoch c) 1) (+ (cfg-layout-epoch c) 1) '() 0
                                width (cfg-wrap-width c)
                                (cfg-measure-fn c)
                                (cfg-break-fn c) (cfg-cont-indent c)
                                (cfg-inlays c) (cfg-inlay-ids c)
                                (cfg-folds c) (cfg-fold-ids c)
                                (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c)))))
  width)

(define (display-map-wrap-width dmap)
  (assert-display-map 'display-map-wrap-width dmap)
  (cfg-wrap-width (atomic-box-ref (%display-map-config-box dmap))))

(define* (display-map-set-wrap-width! dmap width #:key (viewport #f))
  (assert-display-map 'display-map-set-wrap-width! dmap)
  (when width
    (assert-pos-int 'display-map-set-wrap-width! "wrap-width" width))
  (when viewport
    (unless (pair? viewport)
      (raise-assertion-error 'display-map-set-wrap-width!
                             (format #f "viewport must be (start-row . visible-rows), got ~s"
                                     viewport)))
    (display-map-set-viewport! dmap (car viewport) (cdr viewport)))
  (let ((changed? #f))
    (update-config! dmap
      (lambda (c)
        (if (eqv? (cfg-wrap-width c) width)
            (begin (set! changed? #f) c)
            (let ((new-ep (+ (cfg-epoch c) 1)))
              (set! changed? #t)
              (let-values (((ds dc) (push-config-delta c new-ep '())))
                (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                      (cfg-tab-width c) width
                                      (cfg-measure-fn c)
                                      (cfg-break-fn c) (cfg-cont-indent c)
                                      (cfg-inlays c) (cfg-inlay-ids c)
                                      (cfg-folds c) (cfg-fold-ids c)
                                      (cfg-blocks c) (cfg-block-ids c)
                                      (cfg-dyn-blocks c)))))))
    (when changed?
      (notify-rewrap-fiber! dmap)))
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
      (if (eq? (cfg-measure-fn c) fn)
          c
          (%make-display-config (+ (cfg-epoch c) 1) (+ (cfg-layout-epoch c) 1) '() 0
                                (cfg-tab-width c) (cfg-wrap-width c)
                                fn
                                (cfg-break-fn c) (cfg-cont-indent c)
                                (cfg-inlays c) (cfg-inlay-ids c)
                                (cfg-folds c) (cfg-fold-ids c)
                                (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c)))))
  fn)

(define (display-map-break-opportunities-fn dmap)
  (assert-display-map 'display-map-break-opportunities-fn dmap)
  (cfg-break-fn (atomic-box-ref (%display-map-config-box dmap))))

(define* (display-map-set-break-opportunities-fn! dmap fn #:key (viewport #f))
  (assert-display-map 'display-map-set-break-opportunities-fn! dmap)
  (validate-break-opportunities-fn 'display-map-set-break-opportunities-fn! fn)
  (when viewport
    (unless (pair? viewport)
      (raise-assertion-error 'display-map-set-break-opportunities-fn!
                             (format #f "viewport must be (start-row . visible-rows), got ~s"
                                     viewport)))
    (display-map-set-viewport! dmap (car viewport) (cdr viewport)))
  (let ((changed? #f))
    (update-config! dmap
      (lambda (c)
        (if (eq? (cfg-break-fn c) fn)
            (begin (set! changed? #f) c)
            (let ((new-ep (+ (cfg-epoch c) 1)))
              (set! changed? #t)
              (let-values (((ds dc) (push-config-delta c new-ep '())))
                (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                      (cfg-tab-width c) (cfg-wrap-width c)
                                      (cfg-measure-fn c)
                                      fn (cfg-cont-indent c)
                                      (cfg-inlays c) (cfg-inlay-ids c)
                                      (cfg-folds c) (cfg-fold-ids c)
                                      (cfg-blocks c) (cfg-block-ids c)
                                      (cfg-dyn-blocks c)))))))
    (when changed?
      (notify-rewrap-fiber! dmap)))
  fn)

(define (display-map-continuation-indent dmap)
  (assert-display-map 'display-map-continuation-indent dmap)
  (cfg-cont-indent (atomic-box-ref (%display-map-config-box dmap))))

(define* (display-map-set-continuation-indent! dmap val #:key (viewport #f))
  (assert-display-map 'display-map-set-continuation-indent! dmap)
  (validate-continuation-indent 'display-map-set-continuation-indent! val)
  (when viewport
    (unless (pair? viewport)
      (raise-assertion-error 'display-map-set-continuation-indent!
                             (format #f "viewport must be (start-row . visible-rows), got ~s"
                                     viewport)))
    (display-map-set-viewport! dmap (car viewport) (cdr viewport)))
  (let ((changed? #f))
    (update-config! dmap
      (lambda (c)
        (if (eqv? (cfg-cont-indent c) val)
            (begin (set! changed? #f) c)
            (let ((new-ep (+ (cfg-epoch c) 1)))
              (set! changed? #t)
              (let-values (((ds dc) (push-config-delta c new-ep '())))
                (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                      (cfg-tab-width c) (cfg-wrap-width c)
                                      (cfg-measure-fn c)
                                      (cfg-break-fn c) val
                                      (cfg-inlays c) (cfg-inlay-ids c)
                                      (cfg-folds c) (cfg-fold-ids c)
                                      (cfg-blocks c) (cfg-block-ids c)
                                      (cfg-dyn-blocks c)))))))
    (when changed?
      (notify-rewrap-fiber! dmap)))
  val)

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
         (inl (%make-inlay id anchor text side kind))
         (lkey (cons anchor id))
         (patch (list (cons anchor anchor))))
    (update-config! dmap
      (lambda (c)
        (let ((new-ep (+ (cfg-epoch c) 1)))
          (let-values (((ds dc) (push-config-delta c new-ep patch)))
            (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                  (cfg-tab-width c) (cfg-wrap-width c)
                                  (cfg-measure-fn c)
                                  (cfg-break-fn c) (cfg-cont-indent c)
                                  (sumtree-map-insert (cfg-inlays c) lkey inl)
                                  (sumtree-map-insert (cfg-inlay-ids c) id inl)
                                  (cfg-folds c) (cfg-fold-ids c)
                                  (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c))))))
    id))

(define (display-map-remove-inlay! dmap id)
  (assert-display-map 'display-map-remove-inlay! dmap)
  (if (not (exact-integer? id))
      #f
      (let ((found? #f))
        (update-config! dmap
          (lambda (c)
            (let ((inl (sumtree-map-ref (cfg-inlay-ids c) id #f)))
              (if (not inl)
                  (begin (set! found? #f) c)
                  (let* ((anc (inlay-anchor inl))
                         (new-ep (+ (cfg-epoch c) 1)))
                    (set! found? #t)
                    (let-values (((ds dc) (push-config-delta c new-ep (list (cons anc anc)))))
                      (%make-display-config
                       new-ep (cfg-layout-epoch c) ds dc
                       (cfg-tab-width c) (cfg-wrap-width c)
                       (cfg-measure-fn c)
                       (cfg-break-fn c) (cfg-cont-indent c)
                       (sumtree-map-delete (cfg-inlays c) (cons anc id))
                       (sumtree-map-delete (cfg-inlay-ids c) id)
                       (cfg-folds c) (cfg-fold-ids c)
                       (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c))))))))
        found?)))

(define (display-map-clear-inlays! dmap)
  (assert-display-map 'display-map-clear-inlays! dmap)
  (update-config! dmap
    (lambda (c)
      (let ((sz (sumtree-map-size (cfg-inlays c))))
        (cond
         ((= sz 0) c)
         ((<= sz %max-incremental-clear-items)
          (let* ((new-ep (+ (cfg-epoch c) 1))
                 (pairs (map (lambda (inl)
                               (let ((a (inlay-anchor inl))) (cons a a)))
                             (sumtree-map-values (cfg-inlay-ids c)))))
            (let-values (((ds dc) (push-config-delta c new-ep pairs)))
              (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                    (cfg-tab-width c) (cfg-wrap-width c)
                                    (cfg-measure-fn c)
                                    (cfg-break-fn c) (cfg-cont-indent c)
                                    %empty-locus-map %empty-id-map
                                    (cfg-folds c) (cfg-fold-ids c)
                                    (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c)))))
         (else
          (%make-display-config (+ (cfg-epoch c) 1) (+ (cfg-layout-epoch c) 1) '() 0
                                (cfg-tab-width c) (cfg-wrap-width c)
                                (cfg-measure-fn c)
                                (cfg-break-fn c) (cfg-cont-indent c)
                                %empty-locus-map %empty-id-map
                                (cfg-folds c) (cfg-fold-ids c)
                                (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c)))))))
  #t)

(define (display-map-inlays dmap)
  (assert-display-map 'display-map-inlays dmap)
  (sumtree-map-values (cfg-inlay-ids (atomic-box-ref (%display-map-config-box dmap)))))

(define (display-map-inlay-count dmap)
  (assert-display-map 'display-map-inlay-count dmap)
  (sumtree-map-size (cfg-inlays (atomic-box-ref (%display-map-config-box dmap)))))

(define (display-map-inlay-map dmap)
  (assert-display-map 'display-map-inlay-map dmap)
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
           (fr (%make-fold-range id start-anc end-anc placeholder))
           (lkey (cons start-anc id))
           (patch (list (cons start-anc end-anc))))
      (update-config! dmap
        (lambda (c)
          (let ((new-ep (+ (cfg-epoch c) 1)))
            (let-values (((ds dc) (push-config-delta c new-ep patch)))
              (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                    (cfg-tab-width c) (cfg-wrap-width c)
                                    (cfg-measure-fn c)
                                    (cfg-break-fn c) (cfg-cont-indent c)
                                    (cfg-inlays c) (cfg-inlay-ids c)
                                    (sumtree-map-insert (cfg-folds c) lkey fr)
                                    (sumtree-map-insert (cfg-fold-ids c) id fr)
                                    (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c))))))
      id)))

(define (display-map-unfold! dmap id)
  (assert-display-map 'display-map-unfold! dmap)
  (if (not (exact-integer? id))
      #f
      (let ((found? #f))
        (update-config! dmap
          (lambda (c)
            (let ((fr (sumtree-map-ref (cfg-fold-ids c) id #f)))
              (if (not fr)
                  (begin (set! found? #f) c)
                  (let* ((sanc (fold-range-start-anchor fr))
                         (eanc (fold-range-end-anchor fr))
                         (new-ep (+ (cfg-epoch c) 1)))
                    (set! found? #t)
                    (let-values (((ds dc) (push-config-delta c new-ep (list (cons sanc eanc)))))
                      (%make-display-config
                       new-ep (cfg-layout-epoch c) ds dc
                       (cfg-tab-width c) (cfg-wrap-width c)
                       (cfg-measure-fn c)
                       (cfg-break-fn c) (cfg-cont-indent c)
                       (cfg-inlays c) (cfg-inlay-ids c)
                       (sumtree-map-delete (cfg-folds c) (cons sanc id))
                       (sumtree-map-delete (cfg-fold-ids c) id)
                       (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c))))))))
        found?)))

(define (display-map-clear-folds! dmap)
  (assert-display-map 'display-map-clear-folds! dmap)
  (update-config! dmap
    (lambda (c)
      (let ((sz (sumtree-map-size (cfg-folds c))))
        (cond
         ((= sz 0) c)
         ((<= sz %max-incremental-clear-items)
          (let* ((new-ep (+ (cfg-epoch c) 1))
                 (pairs (map (lambda (fr)
                               (cons (fold-range-start-anchor fr)
                                     (fold-range-end-anchor fr)))
                             (sumtree-map-values (cfg-fold-ids c)))))
            (let-values (((ds dc) (push-config-delta c new-ep pairs)))
              (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                    (cfg-tab-width c) (cfg-wrap-width c)
                                    (cfg-measure-fn c)
                                    (cfg-break-fn c) (cfg-cont-indent c)
                                    (cfg-inlays c) (cfg-inlay-ids c)
                                    %empty-fold-map %empty-id-map
                                    (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c)))))
         (else
          (%make-display-config (+ (cfg-epoch c) 1) (+ (cfg-layout-epoch c) 1) '() 0
                                (cfg-tab-width c) (cfg-wrap-width c)
                                (cfg-measure-fn c)
                                (cfg-break-fn c) (cfg-cont-indent c)
                                (cfg-inlays c) (cfg-inlay-ids c)
                                %empty-fold-map %empty-id-map
                                (cfg-blocks c) (cfg-block-ids c) (cfg-dyn-blocks c)))))))
  #t)

(define (display-map-folds dmap)
  (assert-display-map 'display-map-folds dmap)
  (sumtree-map-values (cfg-fold-ids (atomic-box-ref (%display-map-config-box dmap)))))

(define (display-map-fold-count dmap)
  (assert-display-map 'display-map-fold-count dmap)
  (sumtree-map-size (cfg-folds (atomic-box-ref (%display-map-config-box dmap)))))

(define (display-map-fold-map dmap)
  (assert-display-map 'display-map-fold-map dmap)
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
         (blk (%make-block-decoration id anchor placement render-lines))
         (lkey (cons anchor id))
         (dyn? (procedure? render-lines))
         (patch (list (cons anchor anchor))))
    (update-config! dmap
      (lambda (c)
        (let ((new-ep (+ (cfg-epoch c) 1)))
          (let-values (((ds dc) (push-config-delta c new-ep patch)))
            (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                  (cfg-tab-width c) (cfg-wrap-width c)
                                  (cfg-measure-fn c)
                                  (cfg-break-fn c) (cfg-cont-indent c)
                                  (cfg-inlays c) (cfg-inlay-ids c)
                                  (cfg-folds c) (cfg-fold-ids c)
                                  (sumtree-map-insert (cfg-blocks c) lkey blk)
                                  (sumtree-map-insert (cfg-block-ids c) id blk)
                                  (if dyn?
                                      (sumtree-map-insert (cfg-dyn-blocks c) id blk)
                                      (cfg-dyn-blocks c)))))))
    id))

(define (display-map-remove-block! dmap id)
  (assert-display-map 'display-map-remove-block! dmap)
  (if (not (exact-integer? id))
      #f
      (let ((found? #f))
        (update-config! dmap
          (lambda (c)
            (let ((blk (sumtree-map-ref (cfg-block-ids c) id #f)))
              (if (not blk)
                  (begin (set! found? #f) c)
                  (let* ((anc (block-decoration-anchor blk))
                         (new-ep (+ (cfg-epoch c) 1)))
                    (set! found? #t)
                    (let-values (((ds dc) (push-config-delta c new-ep (list (cons anc anc)))))
                      (%make-display-config
                       new-ep (cfg-layout-epoch c) ds dc
                       (cfg-tab-width c) (cfg-wrap-width c)
                       (cfg-measure-fn c)
                       (cfg-break-fn c) (cfg-cont-indent c)
                       (cfg-inlays c) (cfg-inlay-ids c)
                       (cfg-folds c) (cfg-fold-ids c)
                       (sumtree-map-delete (cfg-blocks c) (cons anc id))
                       (sumtree-map-delete (cfg-block-ids c) id)
                       (if (procedure? (block-decoration-render-lines blk))
                           (sumtree-map-delete (cfg-dyn-blocks c) id)
                           (cfg-dyn-blocks c)))))))))
        found?)))

(define (display-map-clear-blocks! dmap)
  (assert-display-map 'display-map-clear-blocks! dmap)
  (update-config! dmap
    (lambda (c)
      (let ((sz (sumtree-map-size (cfg-blocks c))))
        (cond
         ((= sz 0) c)
         ((<= sz %max-incremental-clear-items)
          (let* ((new-ep (+ (cfg-epoch c) 1))
                 (pairs (map (lambda (blk)
                               (let ((a (block-decoration-anchor blk))) (cons a a)))
                             (sumtree-map-values (cfg-block-ids c)))))
            (let-values (((ds dc) (push-config-delta c new-ep pairs)))
              (%make-display-config new-ep (cfg-layout-epoch c) ds dc
                                    (cfg-tab-width c) (cfg-wrap-width c)
                                    (cfg-measure-fn c)
                                    (cfg-break-fn c) (cfg-cont-indent c)
                                    (cfg-inlays c) (cfg-inlay-ids c)
                                    (cfg-folds c) (cfg-fold-ids c)
                                    %empty-locus-map %empty-id-map %empty-id-map))))
         (else
          (%make-display-config (+ (cfg-epoch c) 1) (+ (cfg-layout-epoch c) 1) '() 0
                                (cfg-tab-width c) (cfg-wrap-width c)
                                (cfg-measure-fn c)
                                (cfg-break-fn c) (cfg-cont-indent c)
                                (cfg-inlays c) (cfg-inlay-ids c)
                                (cfg-folds c) (cfg-fold-ids c)
                                %empty-locus-map %empty-id-map %empty-id-map))))))
  #t)

(define (display-map-blocks dmap)
  (assert-display-map 'display-map-blocks dmap)
  (sumtree-map-values (cfg-block-ids (atomic-box-ref (%display-map-config-box dmap)))))

(define (display-map-block-count dmap)
  (assert-display-map 'display-map-block-count dmap)
  (sumtree-map-size (cfg-blocks (atomic-box-ref (%display-map-config-box dmap)))))

(define (display-map-block-map dmap)
  (assert-display-map 'display-map-block-map dmap)
  (cfg-blocks (atomic-box-ref (%display-map-config-box dmap))))

;;; ============================================================================
;;; 5. 5-Stage Projection Pipeline (Inlay -> Fold -> Tab -> Wrap -> Block)
;;; ============================================================================

;; Inclusive closed byte bounds `[lo-byte .. hi-byte]` owned by buffer rows
;; `[LO-ROW .. HI-ROW]` (line-start of LO-ROW through line-end of HI-ROW before
;; `\n` or EOF; both ends are always valid UTF-8 boundaries even on raw bytes).
(define (row-range-byte-bounds rope lo-row hi-row max-row)
  (let ((lo-byte (if (<= lo-row 0) 0 (rope-point->byte rope lo-row 0)))
        (hi-byte (if (>= hi-row max-row)
                     (rope-byte-length rope)
                     (let ((lc (make-rope-line-cursor rope hi-row)))
                       (let-values (((_s e) (rope-line-cursor-next! lc)))
                         e)))))
    (values lo-byte hi-byte)))

;; Exact CRDT locus-window equivalence (P3 / G2):
;;   L(lo-byte) = (buffer-anchor-at snap lo-byte 'left)  is the exact min anchor >= lo-byte.
;;   U(hi-byte) = (buffer-anchor-at snap hi-byte 'right) is the exact max anchor <= hi-byte.
;; An anchor resolves into `[lo-byte .. hi-byte]` iff `L(lo-byte) <= anc <= U(hi-byte)`.
;;
;; Resolved fold: #(start-byte end-byte fold-range)
(define (resolve-and-merge-folds-in-range snap folds-map lo-byte hi-byte)
  "Query and merge all active folds `[sb .. eb)` (`sb < eb`) intersecting
`[LO-BYTE .. HI-BYTE]` (`sb <= HI-BYTE` and `eb >= LO-BYTE`) in O(log D + k log F),
streaming in locus order with zero global sort."
  (if (sumtree-map-empty? folds-map)
      '()
      (let* ((total (rope-byte-length (buffer-snapshot-rope snap)))
             (end-key (and (< hi-byte total)
                           (cons (buffer-anchor-at snap hi-byte 'right) +inf.0)))
             (prune-fn (and (> lo-byte 0)
                            (let ((lo-anc (buffer-anchor-at snap lo-byte 'left)))
                              (lambda (max-end)
                                (anchor-locus<? max-end lo-anc)))))
             (has-cur? #f)
             (cur-s 0)
             (cur-e 0)
             (cur-orig-e 0)
             (cur-orig-id 0)
             (cur-fr #f)
             (acc '()))
        (sumtree-map-query-aug
         (lambda (_k fr)
           (let ((sb (snapshot-resolve-anchor snap (fold-range-start-anchor fr)))
                 (eb (snapshot-resolve-anchor snap (fold-range-end-anchor fr))))
             (when (and (< sb eb) (<= sb hi-byte) (>= eb lo-byte))
               (let ((fid (fold-range-id fr)))
                 (cond
                  ((not has-cur?)
                   (set! has-cur? #t)
                   (set! cur-s sb)
                   (set! cur-e eb)
                   (set! cur-orig-e eb)
                   (set! cur-orig-id fid)
                   (set! cur-fr fr))
                  ((= sb cur-s)
                   (when (or (> eb cur-orig-e)
                             (and (= eb cur-orig-e) (< fid cur-orig-id)))
                     (set! cur-orig-e eb)
                     (set! cur-orig-id fid)
                     (set! cur-fr fr))
                   (when (> eb cur-e)
                     (set! cur-e eb)))
                  ((< sb cur-e)
                   (when (> eb cur-e)
                     (set! cur-e eb)))
                  (else
                   (set! acc (cons (vector cur-s cur-e cur-fr) acc))
                   (set! cur-s sb)
                   (set! cur-e eb)
                   (set! cur-orig-e eb)
                   (set! cur-orig-id fid)
                   (set! cur-fr fr)))))))
         folds-map
         #:end-key end-key
         #:end-inclusive? #f
         #:prune-aug? prune-fn)
        (if has-cur?
            (reverse (cons (vector cur-s cur-e cur-fr) acc))
            '()))))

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

;; Resolved inlay: #(byte side id inlay)
(define (resolve-visible-inlays-in-range snap inlays-map merged-folds lo-byte hi-byte)
  "Query visible inlays resolving into `[LO-BYTE .. HI-BYTE]` in O(log D + k log F).
Preserves exact `(byte <, 'before < 'after, id <)` tie-breaking without global sorting."
  (if (sumtree-map-empty? inlays-map)
      '()
      (let* ((total (rope-byte-length (buffer-snapshot-rope snap)))
             (start-key (and (> lo-byte 0)
                             (cons (buffer-anchor-at snap lo-byte 'left) -inf.0)))
             (end-key (and (< hi-byte total)
                           (cons (buffer-anchor-at snap hi-byte 'right) +inf.0)))
             (fcur merged-folds)
             (grp-byte -1)
             (grp '())
             (out-rev '()))
        (define (flush-group!)
          (when (pair? grp)
            (if (null? (cdr grp))
                (set! out-rev (cons (car grp) out-rev))
                (let ((sorted-grp
                       (sort grp
                             (lambda (a b)
                               (let ((sa (vector-ref a 1))
                                     (sb (vector-ref b 1)))
                                 (cond
                                  ((and (eq? sa 'before) (eq? sb 'after)) #t)
                                  ((and (eq? sa 'after) (eq? sb 'before)) #f)
                                  (else (< (vector-ref a 2) (vector-ref b 2)))))))))
                  (for-each (lambda (v) (set! out-rev (cons v out-rev))) sorted-grp)))
            (set! grp '())))
        (sumtree-map-for-each-range
         (lambda (_k inl)
           (let ((b (snapshot-resolve-anchor snap (inlay-anchor inl))))
             (when (and (>= b lo-byte) (<= b hi-byte))
               ;; Advance fold cursor keeping folds with end >= b (end == b hides 'before inlays).
               (let adv ()
                 (when (and (pair? fcur) (< (vector-ref (car fcur) 1) b))
                   (set! fcur (cdr fcur))
                   (adv)))
               (let ((side (inlay-side inl)))
                 (unless (inlay-hidden-by-folds? b side fcur)
                   (let ((item (vector b side (inlay-id inl) inl)))
                     (if (= b grp-byte)
                         (set! grp (cons item grp))
                         (begin
                           (flush-group!)
                           (set! grp-byte b)
                           (set! grp (list item))))))))))
         inlays-map
         #:start-key start-key
         #:end-key end-key
         #:start-inclusive? #t
         #:end-inclusive? #f)
        (flush-group!)
        (reverse out-rev))))

;; Resolved blocks keyed by buffer-row in two hash tables: above-tbl and below-tbl.
;; Each entry is #(block rendered-string-list row-start-byte) in insertion (id) order.
(define (resolve-visible-blocks-in-range snap blocks-map merged-folds lo-byte hi-byte)
  "Query visible blocks resolving into `[LO-BYTE .. HI-BYTE]` in O(log D + k log F),
ordering co-row blocks by `block-decoration-id` ascending."
  (let ((above-tbl (make-hash-table 8))
        (below-tbl (make-hash-table 8)))
    (unless (sumtree-map-empty? blocks-map)
      (let* ((rope (buffer-snapshot-rope snap))
             (total (rope-byte-length rope))
             (start-key (and (> lo-byte 0)
                             (cons (buffer-anchor-at snap lo-byte 'left) -inf.0)))
             (end-key (and (< hi-byte total)
                           (cons (buffer-anchor-at snap hi-byte 'right) +inf.0)))
             (fcur merged-folds)
             (touched-above '())
             (touched-below '()))
        (sumtree-map-for-each-range
         (lambda (_k blk)
           (let ((b (snapshot-resolve-anchor snap (block-decoration-anchor blk))))
             (when (and (>= b lo-byte) (<= b hi-byte))
               (let adv ()
                 (when (and (pair? fcur) (<= (vector-ref (car fcur) 1) b))
                   (set! fcur (cdr fcur))
                   (adv)))
               (unless (byte-inside-fold? b fcur)
                 (let-values (((row col) (rope-byte->point rope b)))
                   (let* ((row-start (- b col))
                          (rl (block-decoration-render-lines blk))
                          (lines (if (procedure? rl)
                                     (validate-dynamic-block-lines 'display-map-snapshot (rl snap))
                                     (validate-block-lines 'display-map-snapshot rl))))
                     (when (pair? lines)
                       (let* ((is-above? (eq? (block-decoration-placement blk) 'above))
                              (tbl (if is-above? above-tbl below-tbl))
                              (prev (hashv-ref tbl row '())))
                         (when (null? prev)
                           (if is-above?
                               (set! touched-above (cons row touched-above))
                               (set! touched-below (cons row touched-below))))
                         (hashv-set! tbl row
                                     (cons (vector blk lines row-start) prev))))))))))
         blocks-map
         #:start-key start-key
         #:end-key end-key
         #:start-inclusive? #t
         #:end-inclusive? #f)
        (let ((sort-row-entries!
               (lambda (tbl rows)
                 (for-each
                  (lambda (r)
                    (let ((ents (hashv-ref tbl r '())))
                      (when (pair? (cdr ents))
                        (hashv-set! tbl r
                                    (sort ents
                                          (lambda (a b)
                                            (< (block-decoration-id (vector-ref a 0))
                                               (block-decoration-id (vector-ref b 0)))))))))
                  rows))))
          (sort-row-entries! above-tbl touched-above)
          (sort-row-entries! below-tbl touched-below))))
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

(define (make-buffer-token rope s e has-raw? cc)
  (let-values (((txt offs) (slice-rope-text-and-offsets rope s e has-raw? cc)))
    (vector 'buffer txt s e #f offs)))

(define (build-fused-line-tokens rope has-raw? cur-row init-s init-e max-row lc cc inlays folds)
  "Build raw tokens for the fused logical line starting at CUR-ROW with known
byte bounds `[INIT-S .. INIT-E)', reusing line cursor LC and chunk cursor CC.
Returns `(values start-buf-row end-buf-row line-start-byte line-end-byte tokens next-inlays next-folds)'."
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
                         (cons (make-buffer-token rope seg-start next-inl-byte has-raw? cc) acc)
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
                         (cons (make-buffer-token rope seg-start fs has-raw? cc) acc)
                         acc))
               (fold-tok (vector 'fold-placeholder (fold-range-placeholder fr) fs fe fr #f))
               (acc2 (cons fold-tok acc1))
               (rest-flds (cdr flds))
               (rest-inls (drop-inlays-before fe inls)))
          (if (<= fe row-end)
              (loop row fe row-end rest-inls rest-flds acc2)
              ;; Multi-line fold: jump forward via line cursor to the buffer row containing FE
              (call-with-values
                (lambda () (rope-byte->point rope fe))
                (lambda (fe-row _fe-col)
                  (let ((clamped-row (min fe-row max-row)))
                    (rope-line-cursor-seek-forward-row! lc clamped-row)
                    (let-values (((_ns new-row-end) (rope-line-cursor-next! lc)))
                      (loop clamped-row fe new-row-end rest-inls rest-flds acc2))))))))

       ;; Case C: Trailing buffer slice
       (else
        (let* ((acc1 (if (> row-end seg-start)
                         (cons (make-buffer-token rope seg-start row-end has-raw? cc) acc)
                         acc)))
          (values cur-row row init-s row-end (reverse acc1) inls flds)))))))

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

(define (c-fast-wrap-eligible? has-raw? measure-fn break-fn)
  (and (not has-raw?)
       (eq? measure-fn default-measure-line-fn)
       (or (not break-fn)
           (eq? break-fn default-break-opportunities-fn))))

(define (encode-cont-indent-arg cont-indent)
  (cond
   ((eq? cont-indent 'same) -1)
   ((not cont-indent) 0)
   (else cont-indent)))

(define (make-break-plan-accessor row-cache break-fn)
  "Return a memoizing procedure `text -> sorted UAX #29 break offsets' backed by
the two-generation `<row-layout-cache>' (G7+G3), or `#f' when BREAK-FN is `#f'."
  (if (not break-fn)
      #f
      (let* ((default? (eq? break-fn default-break-opportunities-fn))
             (limit (if row-cache (row-cache-max-entries row-cache) 0))
             (local-tbl (make-hash-table 32))
             (miss-sym (cons 'miss '())))
        (define (compute-breaks text)
          (if default?
              (gm-string-default-breaks text)
              (let ((raw (break-fn text)))
                (unless (list? raw)
                  (raise-assertion-error
                   'break-opportunities-fn
                   (format #f "expected list of exact integers, got ~s" raw)))
                (gm-string-align-breaks text raw))))
        (lambda (text)
          (let ((lhit (hash-ref local-tbl text miss-sym)))
            (if (not (eq? lhit miss-sym))
                lhit
                (let ((val (if (<= limit 0)
                               (compute-breaks text)
                               (let ((cached
                                      (with-nonblocking-lock (row-cache-lock row-cache)
                                        (lambda ()
                                          (if (not (eq? (row-cache-plan-break-fn row-cache) break-fn))
                                              miss-sym
                                              (let ((ch (hash-ref (row-cache-plan-cur-tbl row-cache)
                                                                  text miss-sym)))
                                                (if (not (eq? ch miss-sym))
                                                    ch
                                                    (let ((ph (hash-ref (row-cache-plan-prev-tbl row-cache)
                                                                        text miss-sym)))
                                                      (if (eq? ph miss-sym)
                                                          miss-sym
                                                          (begin
                                                            (when (< (row-cache-plan-cur-count row-cache) limit)
                                                              (hash-set! (row-cache-plan-cur-tbl row-cache)
                                                                         text ph)
                                                              (set-row-cache-plan-cur-count!
                                                               row-cache
                                                               (+ (row-cache-plan-cur-count row-cache) 1)))
                                                            ph))))))))))
                                 (if (not (eq? cached miss-sym))
                                     cached
                                     (let ((fresh (compute-breaks text)))
                                       (with-nonblocking-lock (row-cache-lock row-cache)
                                         (lambda ()
                                           (unless (eq? (row-cache-plan-break-fn row-cache) break-fn)
                                             (let ((buckets (row-cache-init-buckets row-cache)))
                                               (set-row-cache-plan-break-fn! row-cache break-fn)
                                               (set-row-cache-plan-cur-tbl! row-cache (make-hash-table buckets))
                                               (set-row-cache-plan-cur-count! row-cache 0)
                                               (set-row-cache-plan-prev-tbl! row-cache (make-hash-table buckets))
                                               (set-row-cache-plan-prev-count! row-cache 0)))
                                           (when (>= (row-cache-plan-cur-count row-cache) limit)
                                             (rotate-row-cache-locked! row-cache)
                                             (set-row-cache-plan-break-fn! row-cache break-fn))
                                           (hash-set! (row-cache-plan-cur-tbl row-cache) text fresh)
                                           (set-row-cache-plan-cur-count!
                                            row-cache
                                            (+ (row-cache-plan-cur-count row-cache) 1))))
                                       fresh))))))
                  (hash-set! local-tbl text val)
                  val)))))))

(define (measure-end-col measure-fn text start-col)
  (call-with-values
    (lambda () (measure-fn text start-col #f))
    (lambda (_n ec) ec)))

(define (compute-continuation-indent tokens tab-width wrap-width measure-fn cont-indent)
  "Compute effective soft-wrap continuation indent `(values prefix-str-or-#f width)' (G5)."
  (if (or (not wrap-width) (not cont-indent) (eqv? cont-indent 0))
      (values #f 0)
      (let ((n-spaces
             (if (eq? cont-indent 'same)
                 (let loop ((toks tokens) (ws-col 0))
                   (if (or (null? toks) (>= ws-col %max-continuation-indent))
                       (min %max-continuation-indent ws-col)
                       (let* ((tok (car toks))
                              (rk (vector-ref tok 0)))
                         (cond
                          ((or (eq? rk 'tab-raw) (eq? rk 'virtual-tab))
                           (loop (cdr toks) (+ ws-col (- tab-width (modulo ws-col tab-width)))))
                          (else
                           (let* ((s (vector-ref tok 1))
                                  (slen (string-length s)))
                             (let sloop ((i 0) (c ws-col))
                               (cond
                                ((>= c %max-continuation-indent) %max-continuation-indent)
                                ((>= i slen) (loop (cdr toks) c))
                                ((char=? (string-ref s i) #\space) (sloop (+ i 1) (+ c 1)))
                                (else c)))))))))
                 (min %max-continuation-indent cont-indent))))
        (if (<= n-spaces 0)
            (values #f 0)
            (let ((pstr (get-space-string n-spaces)))
              (if (eq? measure-fn default-measure-line-fn)
                  (if (<= (+ n-spaces %continuation-indent-headroom) wrap-width)
                      (values pstr n-spaces)
                      (values #f 0))
                  (let ((pw (measure-end-col measure-fn pstr 0))
                        (sw (max 1 (measure-end-col measure-fn " " 0))))
                    (if (and (> pw 0)
                             (<= (+ pw (* %continuation-indent-headroom sw)) wrap-width))
                        (values pstr pw)
                        (values #f 0)))))))))

(define (find-last-pref-break brks first-nw-end has-non-ws? limit)
  (let loop ((rest brks) (best #f))
    (if (null? rest)
        best
        (let ((k (car rest)))
          (if (> k limit)
              best
              (let ((ok? (or has-non-ws?
                             (and first-nw-end (<= first-nw-end k)))))
                (loop (cdr rest) (if ok? k best))))))))

(define (split-token-at kind text tlen b0 b1 meta offs take-n cur-col take-end-col cur-row-start)
  (let* ((left-txt (substring text 0 take-n))
         (right-txt (substring text take-n))
         (split-b (cond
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
         (right-tok (if (eq? kind 'buffer)
                        (vector 'buffer right-txt split-b b1 meta right-offs)
                        (vector kind right-txt b0 b1 meta #f))))
    (values left-seg split-b right-tok)))

(define* (tab-and-wrap-line line-start-byte line-end-byte
                            raw-tokens tab-width wrap-width measure-fn
                            final-byte-extra final-buf-row-adv
                            #:optional (break-fn default-break-opportunities-fn)
                                       (cont-indent 'same)
                                       (break-plan-fn #f))
  "Apply Stage 3 (`TabMap') and Stage 4 (`WrapMap') with UAX #29 graphemes (G4),
two-candidate word-wrap `WrapState' (G3), and `'wrap-prefix` continuation indent (G5),
returning a list of relative `<raw-display-row>'s.
FINAL-BYTE-EXTRA is `1` when the final content row also advances past the trailing
newline (i.e. interior line with no below-blocks), else `0`."
  (let ((tokens (append-map expand-tabs-in-token raw-tokens)))
    (if (null? tokens)
        (let ((span (- line-end-byte line-start-byte)))
          (list (make-raw-content-row #f line-start-byte line-end-byte 0 '() #f
                                      (+ span final-byte-extra) final-buf-row-adv)))
        (let-values (((indent-str indent-width)
                      (compute-continuation-indent tokens tab-width wrap-width measure-fn cont-indent)))
          (let* ((get-breaks (or break-plan-fn
                                 (and break-fn (make-break-plan-accessor #f break-fn))))
                 (default-brk? (eq? break-fn default-break-opportunities-fn))
                 (tab-breaks? (and break-fn
                                   (or default-brk?
                                       (pair? (get-breaks "\t"))
                                       (pair? (get-breaks " "))))))
            (define (init-segs is-wrap?)
              (if (and is-wrap? indent-str)
                  (list (vector 'wrap-prefix indent-str 0 0 0 indent-width #f))
                  '()))
            (define (init-col is-wrap?)
              (if (and is-wrap? indent-str) indent-width 0))
            (define (emit-pref! is-wrap? cur-row-start pref rows-acc)
              (let* ((p (if (procedure? pref) (pref) pref))
                     (p-segs (vector-ref p 0))
                     (p-col (vector-ref p 1))
                     (p-end (vector-ref p 2))
                     (p-toks (vector-ref p 3))
                     (row (make-raw-content-row is-wrap? cur-row-start p-end
                                                p-col (reverse p-segs) #t
                                                (- p-end cur-row-start) 0)))
                (values p-toks p-end (cons row rows-acc))))
            (let loop ((toks tokens)
                       (is-wrap? #f)
                       (cur-col 0)
                       (row-start-col 0)
                       (cur-segs '())
                       (cur-row-start line-start-byte)
                       (cur-row-end line-start-byte)
                       (has-non-ws? #f)
                       (pref #f)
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
                         (is-tab? (or (eq? raw-kind 'tab-raw) (eq? raw-kind 'virtual-tab)))
                         (kind (cond
                                ((eq? raw-kind 'tab-raw) 'tab-spaces)
                                ((eq? raw-kind 'virtual-tab) (car raw-meta))
                                (else raw-kind)))
                         (meta (if (eq? raw-kind 'virtual-tab) (cdr raw-meta) raw-meta)))
                    (cond
                     ;; Tab token
                     (is-tab?
                      (if (and wrap-width (>= cur-col wrap-width))
                          (if pref
                              (let-values (((p-toks p-end acc1)
                                            (emit-pref! is-wrap? cur-row-start pref rows-acc)))
                                (let ((nc (init-col #t)))
                                  (loop p-toks #t nc nc (init-segs #t) p-end p-end #f #f acc1)))
                              (let* ((segs (reverse cur-segs))
                                     (wrap-byte (max cur-row-end b0))
                                     (row (make-raw-content-row is-wrap? cur-row-start wrap-byte
                                                                cur-col segs #t
                                                                (- wrap-byte cur-row-start) 0))
                                     (nc (init-col #t)))
                                (loop toks #t nc nc (init-segs #t) wrap-byte wrap-byte
                                      #f #f (cons row rows-acc))))
                          (let* ((nspaces (- tab-width (modulo cur-col tab-width)))
                                 (text (get-space-string nspaces)))
                            (let-values (((fit-n end-col) (measure-fn text cur-col wrap-width)))
                              (cond
                               ((= fit-n nspaces)
                                (let* ((seg (vector kind text
                                                    (- b0 cur-row-start)
                                                    (- b1 cur-row-start)
                                                    cur-col end-col meta))
                                       (next-segs (cons seg cur-segs))
                                       (next-row-end (max cur-row-end b1))
                                       (next-pref (if (and tab-breaks? has-non-ws?)
                                                      (vector next-segs end-col next-row-end (cdr toks))
                                                      pref)))
                                  (loop (cdr toks) is-wrap? end-col row-start-col next-segs
                                        cur-row-start next-row-end has-non-ws? next-pref rows-acc)))
                               (pref
                                (let-values (((p-toks p-end acc1)
                                              (emit-pref! is-wrap? cur-row-start pref rows-acc)))
                                  (let ((nc (init-col #t)))
                                    (loop p-toks #t nc nc (init-segs #t) p-end p-end #f #f acc1))))
                               ((and (= fit-n 0) (> cur-col row-start-col))
                                (let* ((segs (reverse cur-segs))
                                       (wrap-byte (max cur-row-end b0))
                                       (row (make-raw-content-row is-wrap? cur-row-start wrap-byte
                                                                  cur-col segs #t
                                                                  (- wrap-byte cur-row-start) 0))
                                       (nc (init-col #t)))
                                  (loop toks #t nc nc (init-segs #t) wrap-byte wrap-byte
                                        #f #f (cons row rows-acc))))
                               (else
                                (let-values (((take-n take-end-col)
                                              (if (> fit-n 0)
                                                  (values fit-n end-col)
                                                  (measure-consume-one-grapheme measure-fn text cur-col))))
                                  (let-values (((left-seg split-b right-tok)
                                                (split-token-at kind text nspaces b0 b1 meta #f
                                                                take-n cur-col take-end-col cur-row-start)))
                                    (if (= take-n nspaces)
                                        (loop (cdr toks) is-wrap? take-end-col row-start-col
                                              (cons left-seg cur-segs)
                                              cur-row-start (max cur-row-end b1)
                                              has-non-ws? pref rows-acc)
                                        (let* ((segs (reverse (cons left-seg cur-segs)))
                                               (row-end-b (max cur-row-end split-b))
                                               (row (make-raw-content-row is-wrap? cur-row-start row-end-b
                                                                          take-end-col segs #t
                                                                          (- row-end-b cur-row-start) 0))
                                               (nc (init-col #t)))
                                          (loop (cons right-tok (cdr toks))
                                                #t nc nc (init-segs #t)
                                                row-end-b row-end-b
                                                #f #f (cons row rows-acc))))))))))))

                     ;; Non-tab token ('buffer, 'inlay, 'fold-placeholder, or split 'tab-spaces)
                     (else
                      (let* ((text (vector-ref tok 1))
                             (tlen (string-length text)))
                        (if (= tlen 0)
                            (loop (cdr toks) is-wrap? cur-col row-start-col cur-segs
                                  cur-row-start (max cur-row-end b1) has-non-ws? pref rows-acc)
                            (let-values (((raw-fit-n raw-end-col) (measure-fn text cur-col wrap-width)))
                              (cond
                               ;; Fits completely on current display row
                               ((= raw-fit-n tlen)
                                (let* ((seg (vector kind
                                                    (if (eq? kind 'buffer) #f text)
                                                    (- b0 cur-row-start)
                                                    (- b1 cur-row-start)
                                                    cur-col raw-end-col meta))
                                       (next-segs (cons seg cur-segs))
                                       (next-row-end (max cur-row-end b1))
                                       (first-nw (if (eq? kind 'tab-spaces)
                                                     #f
                                                     (gm-string-first-non-ws-end text)))
                                       (next-has-nw (or has-non-ws? (and first-nw #t)))
                                       (next-pref
                                        (if (not break-fn)
                                            pref
                                            (let* ((brks (if (eq? kind 'tab-spaces)
                                                             '()
                                                             (get-breaks text)))
                                                   (best (find-last-pref-break brks first-nw has-non-ws? tlen)))
                                              (cond
                                               ((not best) pref)
                                               ((= best tlen)
                                                (vector next-segs raw-end-col next-row-end (cdr toks)))
                                               (else
                                                (lambda ()
                                                  (let* ((pe (measure-end-col measure-fn
                                                                              (substring text 0 best)
                                                                              cur-col)))
                                                    (let-values (((lseg sb rtok)
                                                                  (split-token-at kind text tlen b0 b1 meta offs
                                                                                  best cur-col pe cur-row-start)))
                                                      (vector (cons lseg cur-segs)
                                                              pe
                                                              (max cur-row-end sb)
                                                              (cons rtok (cdr toks))))))))))))
                                  (loop (cdr toks) is-wrap? raw-end-col row-start-col next-segs
                                        cur-row-start next-row-end next-has-nw next-pref rows-acc)))

                               ;; Partial fit or overflow: snap raw-fit-n to UAX #29 grapheme boundary
                               (else
                                (let* ((ginfo (gm-string-grapheme-info text raw-fit-n))
                                       (g-fit-n (car ginfo))
                                       (first-g-len (cdr ginfo))
                                       (first-nw (if (eq? kind 'tab-spaces)
                                                     #f
                                                     (gm-string-first-non-ws-end text)))
                                       (in-tok-brk (if (or (not break-fn) (eq? kind 'tab-spaces) (= g-fit-n 0))
                                                       #f
                                                       (find-last-pref-break (get-breaks text)
                                                                             first-nw has-non-ws? g-fit-n))))
                                  (cond
                                   ;; 1. Preferred break inside current token
                                   (in-tok-brk
                                    (let ((take-end-col (if (= in-tok-brk raw-fit-n)
                                                            raw-end-col
                                                            (measure-end-col measure-fn
                                                                             (substring text 0 in-tok-brk)
                                                                             cur-col))))
                                      (let-values (((left-seg split-b right-tok)
                                                    (split-token-at kind text tlen b0 b1 meta offs
                                                                    in-tok-brk cur-col take-end-col cur-row-start)))
                                        (let* ((segs (reverse (cons left-seg cur-segs)))
                                               (row-end-b (max cur-row-end split-b))
                                               (row (make-raw-content-row is-wrap? cur-row-start row-end-b
                                                                          take-end-col segs #t
                                                                          (- row-end-b cur-row-start) 0))
                                               (nc (init-col #t)))
                                          (loop (cons right-tok (cdr toks))
                                                #t nc nc (init-segs #t)
                                                row-end-b row-end-b
                                                #f #f (cons row rows-acc))))))

                                   ;; 2. Preferred break from an earlier token on this row
                                   (pref
                                    (let-values (((p-toks p-end acc1)
                                                  (emit-pref! is-wrap? cur-row-start pref rows-acc)))
                                      (let ((nc (init-col #t)))
                                        (loop p-toks #t nc nc (init-segs #t) p-end p-end #f #f acc1))))

                                   ;; 3. Zero graphemes fit & row already has content -> emergency wrap before token
                                   ((and (= g-fit-n 0) (> cur-col row-start-col))
                                    (let* ((segs (reverse cur-segs))
                                           (wrap-byte (max cur-row-end b0))
                                           (row (make-raw-content-row is-wrap? cur-row-start wrap-byte
                                                                      cur-col segs #t
                                                                      (- wrap-byte cur-row-start) 0))
                                           (nc (init-col #t)))
                                      (loop toks #t nc nc (init-segs #t) wrap-byte wrap-byte
                                            #f #f (cons row rows-acc))))

                                   ;; 4. Emergency grapheme break (or anti-stall 1 full UAX #29 grapheme)
                                   (else
                                    (let-values (((take-n take-end-col)
                                                  (cond
                                                   ((> g-fit-n 0)
                                                    (values g-fit-n
                                                            (if (= g-fit-n raw-fit-n)
                                                                raw-end-col
                                                                (measure-end-col measure-fn
                                                                                 (substring text 0 g-fit-n)
                                                                                 cur-col))))
                                                   (else
                                                    (values first-g-len
                                                            (measure-end-col measure-fn
                                                                             (substring text 0 first-g-len)
                                                                             cur-col))))))
                                      (if (= take-n tlen)
                                          (let ((seg (vector kind
                                                             (if (eq? kind 'buffer) #f text)
                                                             (- b0 cur-row-start)
                                                             (- b1 cur-row-start)
                                                             cur-col take-end-col meta)))
                                            (loop (cdr toks) is-wrap? take-end-col row-start-col
                                                  (cons seg cur-segs)
                                                  cur-row-start (max cur-row-end b1)
                                                  (or has-non-ws? (and first-nw #t))
                                                  #f rows-acc))
                                          (let-values (((left-seg split-b right-tok)
                                                        (split-token-at kind text tlen b0 b1 meta offs
                                                                        take-n cur-col take-end-col cur-row-start)))
                                            (let* ((segs (reverse (cons left-seg cur-segs)))
                                                   (row-end-b (max cur-row-end split-b))
                                                   (row (make-raw-content-row is-wrap? cur-row-start row-end-b
                                                                              take-end-col segs #t
                                                                              (- row-end-b cur-row-start) 0))
                                                   (nc (init-col #t)))
                                              (loop (cons right-tok (cdr toks))
                                                    #t nc nc (init-segs #t)
                                                    row-end-b row-end-b
                                                    #f #f (cons row rows-acc))))))))))))))))))))))))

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

(define (collect-fused-block-entries tbl has-any? rope start-r end-r line-s line-e above?)
  "Collect visible blocks across ALL buffer rows `r ∈ [START-R .. END-R]` (D-03)."
  (if (not has-any?)
      '()
      (let loop ((r start-r) (acc-rev '()))
        (if (> r end-r)
            (reverse acc-rev)
            (let ((ents (hashv-ref tbl r '())))
              (if (null? ents)
                  (loop (+ r 1) acc-rev)
                  (let ((ab (cond
                             (above? (if (= r start-r) line-s (vector-ref (car ents) 2)))
                             ((= r end-r) line-e)
                             (else
                              (let-values (((_rs re) (rope-line-byte-range rope r)))
                                re)))))
                    (loop (+ r 1)
                          (fold (lambda (e a)
                                  (cons (vector r ab (vector-ref e 0) (vector-ref e 1)) a))
                                acc-rev
                                ents)))))))))

;; Decode serialized rows written by C11 `gm-utf8-wrap-line!' into `<raw-display-row>'s.
(define (decode-u32-seg u32buf sp)
  (let ((kcode (bytevector-u32-native-ref u32buf sp))
        (b0 (bytevector-u32-native-ref u32buf (+ sp 4)))
        (b1 (bytevector-u32-native-ref u32buf (+ sp 8)))
        (c0 (bytevector-u32-native-ref u32buf (+ sp 12)))
        (c1 (bytevector-u32-native-ref u32buf (+ sp 16))))
    (cond
     ((= kcode 0) (vector 'buffer #f b0 b1 c0 c1 #f))
     ((= kcode 1) (vector 'tab-spaces (get-space-string (- c1 c0)) b0 b1 c0 c1 #f))
     (else (vector 'wrap-prefix (get-space-string (- c1 c0)) b0 b1 c0 c1 #f)))))

(define (emit-wrapped-rows-from-u32! u32buf nrows nl-byte push-row!)
  (let loop ((r 0) (bp 0))
    (when (< r nrows)
      (let* ((last? (= (+ r 1) nrows))
             (is-wrap? (not (= (bytevector-u32-native-ref u32buf bp) 0)))
             (rel-end (bytevector-u32-native-ref u32buf (+ bp 4)))
             (cols (bytevector-u32-native-ref u32buf (+ bp 8)))
             (n-segs (bytevector-u32-native-ref u32buf (+ bp 12)))
             (sp0 (+ bp 16))
             (raw-segs
              (cond
               ((= n-segs 0) #f)
               ((= n-segs 1) (list (decode-u32-seg u32buf sp0)))
               ((= n-segs 2) (list (decode-u32-seg u32buf sp0)
                                   (decode-u32-seg u32buf (+ sp0 20))))
               (else
                (let sloop ((i 0) (sp sp0) (acc '()))
                  (if (>= i n-segs)
                      (reverse acc)
                      (sloop (+ i 1) (+ sp 20) (cons (decode-u32-seg u32buf sp) acc))))))))
        (push-row! (%make-raw-display-row
                    (if is-wrap? 'soft-wrap 'buffer-line)
                    0 0 rel-end
                    (if last? (+ rel-end nl-byte) rel-end)
                    (if last? 1 0)
                    cols
                    raw-segs
                    last?))
        (loop (+ r 1) (+ sp0 (* n-segs 20)))))))

(define (wrap-bv-line-c! bv off len nl-byte tab-width wrap-w-arg cont-arg word-wrap?
                         u32-slot push-row!)
  (let* ((buf (vector-ref u32-slot 0))
         (res (gm-utf8-wrap-line! bv off len tab-width wrap-w-arg cont-arg word-wrap? buf)))
    (if (>= res 0)
        (emit-wrapped-rows-from-u32! buf res nl-byte push-row!)
        (let* ((need (- res))
               (grown (make-u32vector (max (* need 2) (* (u32vector-length buf) 2)) 0)))
          (vector-set! u32-slot 0 grown)
          (let ((res2 (gm-utf8-wrap-line! bv off len tab-width wrap-w-arg cont-arg word-wrap? grown)))
            (emit-wrapped-rows-from-u32! grown res2 nl-byte push-row!))))))

;; Single-chunk C11 fast scanner for undecorated lines under default-measure-line-fn,
;; default/disabled break-opportunities-fn, and (not has-raw?), handling UAX #29
;; graphemes, word wrapping, tabs, and continuation indent natively (G3/G4/G5/P2).
(define (try-project-single-chunk-line! cc init-s init-e nl-byte
                                        tab-width wrap-w-arg cont-arg word-wrap?
                                        u32-box push-row!)
  (let ((rel-end (- init-e init-s)))
    (if (= rel-end 0)
        (begin
          (push-row! (%make-raw-display-row 'buffer-line 0 0 0 nl-byte 1 0 #f #t))
          #t)
        (begin
          (if (>= init-s (rope-chunk-cursor-byte-offset cc))
              (rope-chunk-cursor-seek-forward-byte! cc init-s)
              (rope-chunk-cursor-seek-byte! cc init-s))
          (let* ((cbv (rope-chunk-cursor-bytes cc))
                 (off (rope-chunk-cursor-local-offset cc))
                 (clen (bytevector-length cbv)))
            (if (> (+ off rel-end) clen)
                #f
                (begin
                  (wrap-bv-line-c! cbv off rel-end nl-byte
                                   tab-width wrap-w-arg cont-arg word-wrap?
                                   u32-box push-row!)
                  #t)))))))

(define* (project-row-range rope has-raw? start-row end-row max-row
                            vis-inlays merged-folds above-tbl below-tbl
                            tab-width wrap-width measure-fn
                            #:optional (break-fn default-break-opportunities-fn)
                                       (cont-indent 'same)
                                       (row-cache #f))
  "Project buffer rows `[START-ROW .. END-ROW]` (must start & end on fused-line
boundaries) into a vector of relative `<raw-display-row>'s using stateful
`<rope-line-cursor>' and `<rope-chunk-cursor>' (P2, G3/G4/G5)."
  (let* ((lc (make-rope-line-cursor rope start-row))
         (init-start-byte (rope-line-cursor-line-start-byte lc))
         (cc (make-rope-chunk-cursor rope init-start-byte))
         (init-inls (if (or (null? vis-inlays) (= init-start-byte 0))
                        vis-inlays
                        (drop-inlays-before init-start-byte vis-inlays)))
         (init-flds (if (or (null? merged-folds) (= init-start-byte 0))
                        merged-folds
                        (drop-folds-before init-start-byte merged-folds)))
         (has-above? (> (hash-count (const #t) above-tbl) 0))
         (has-below? (> (hash-count (const #t) below-tbl) 0))
         (fast-eligible? (c-fast-wrap-eligible? has-raw? measure-fn break-fn))
         (wrap-w-arg (or wrap-width 0))
         (cont-arg (encode-cont-indent-arg cont-indent))
         (word-wrap? (and break-fn #t))
         (u32-box (and fast-eligible? (vector (make-u32vector 512 0))))
         (break-plan-fn (and break-fn (make-break-plan-accessor row-cache break-fn)))
         (n-rows (+ (- end-row start-row) 1))
         (out-cap (if (null? init-flds)
                      (max 1 n-rows)
                      (min 4096 (max 16 n-rows))))
         (out-vec (make-vector out-cap #f))
         (out-idx 0))
    (define (push-row! raw)
      (when (>= out-idx out-cap)
        (let* ((new-cap (* out-cap 2))
               (new-vec (make-vector new-cap #f)))
          (vector-move-left! out-vec 0 out-idx new-vec 0)
          (set! out-vec new-vec)
          (set! out-cap new-cap)))
      (vector-set! out-vec out-idx raw)
      (set! out-idx (+ out-idx 1)))
    (let loop ((inls init-inls) (flds init-flds))
      (if (or (rope-line-cursor-done? lc) (> (rope-line-cursor-row lc) end-row))
          (if (= out-idx out-cap)
              out-vec
              (vector-copy out-vec 0 out-idx))
          (let ((cur-r (rope-line-cursor-row lc)))
            (let-values (((init-s init-e) (rope-line-cursor-next! lc)))
              (let ((nl-byte (if (< cur-r max-row) 1 0)))
                (if (and fast-eligible?
                         (or (null? inls) (> (vector-ref (car inls) 0) init-e))
                         (or (null? flds) (> (vector-ref (car flds) 0) init-e))
                         (or (not has-above?) (null? (hashv-ref above-tbl cur-r '())))
                         (or (not has-below?) (null? (hashv-ref below-tbl cur-r '()))))
                    (if (try-project-single-chunk-line!
                         cc init-s init-e nl-byte
                         tab-width wrap-w-arg cont-arg word-wrap?
                         u32-box push-row!)
                        (loop inls flds)
                        (let-values (((start-r end-r line-s line-e toks next-inls next-flds)
                                      (build-fused-line-tokens rope has-raw? cur-r init-s init-e
                                                               max-row lc cc inls flds)))
                          (for-each push-row!
                                    (tab-and-wrap-line line-s line-e toks
                                                       tab-width wrap-width measure-fn
                                                       nl-byte (+ (- end-r start-r) 1)
                                                       break-fn cont-indent break-plan-fn))
                          (loop next-inls next-flds)))
                    (let-values (((start-r end-r line-s line-e toks next-inls next-flds)
                                  (build-fused-line-tokens rope has-raw? cur-r init-s init-e
                                                           max-row lc cc inls flds)))
                      (let* ((end-has-nl? (< end-r max-row))
                             (end-nl-byte (if end-has-nl? 1 0))
                             (above-ents (collect-fused-block-entries
                                          above-tbl has-above? rope start-r end-r line-s line-e #t))
                             (below-ents (collect-fused-block-entries
                                          below-tbl has-below? rope start-r end-r line-s line-e #f))
                             (has-below? (pair? below-ents)))
                        (when (pair? above-ents)
                          (for-each push-row!
                                    (make-raw-block-rows above-ents start-r line-s
                                                         tab-width measure-fn 0 0)))
                        (for-each push-row!
                                  (tab-and-wrap-line line-s line-e toks
                                                     tab-width wrap-width measure-fn
                                                     (if has-below? 0 end-nl-byte)
                                                     (if has-below?
                                                         (- end-r start-r)
                                                         (+ (- end-r start-r) 1))
                                                     break-fn cont-indent break-plan-fn))
                        (when has-below?
                          (for-each push-row!
                                    (make-raw-block-rows below-ents end-r line-e
                                                         tab-width measure-fn
                                                         end-nl-byte 1)))
                        (loop next-inls next-flds)))))))))))

;; Fast O(N) single-pass chunk-streaming projection for undecorated buffers
;; powered by C11 memchr (`gm-bv-find-byte') + `gm-utf8-wrap-line!' with full
;; UAX #29 grapheme clustering, word wrapping, and continuation indent (G3/G4/G5/P2).
(define* (project-undecorated-rope-fast rope tab-width wrap-width
                                        #:optional (break-fn default-break-opportunities-fn)
                                                   (cont-indent 'same))
  (let* ((line-count (rope-line-count rope))
         (wrap-w-arg (or wrap-width 0))
         (cont-arg (encode-cont-indent-arg cont-indent))
         (word-wrap? (and break-fn #t))
         (u32-box (vector (make-u32vector 512 0)))
         (seam-bv (make-bytevector 1024 0))
         (seam-len 0)
         (out-cap (max 1 line-count))
         (out-vec (make-vector out-cap #f))
         (out-idx 0))
    (define (push-row! raw)
      (when (>= out-idx out-cap)
        (let* ((new-cap (* out-cap 2))
               (new-vec (make-vector new-cap #f)))
          (vector-move-left! out-vec 0 out-idx new-vec 0)
          (set! out-vec new-vec)
          (set! out-cap new-cap)))
      (vector-set! out-vec out-idx raw)
      (set! out-idx (+ out-idx 1)))
    (define (seam-append! src start count)
      (when (> count 0)
        (let ((need (+ seam-len count)))
          (when (> need (bytevector-length seam-bv))
            (let ((grown (make-bytevector (max (* need 2) (* (bytevector-length seam-bv) 2)) 0)))
              (when (> seam-len 0)
                (bytevector-copy! seam-bv 0 grown 0 seam-len))
              (set! seam-bv grown)))
          (bytevector-copy! src start seam-bv seam-len count)
          (set! seam-len need))))
    (sumtree-for-each
     (lambda (chunk)
       (let* ((bv (chunk-bytes chunk))
              (len (bytevector-length bv)))
         (let loop ((pos 0))
           (when (< pos len)
             (let ((nl (gm-bv-find-byte bv pos len 10)))
               (if nl
                   (if (= seam-len 0)
                       (begin
                         (wrap-bv-line-c! bv pos (- nl pos) 1
                                          tab-width wrap-w-arg cont-arg word-wrap?
                                          u32-box push-row!)
                         (loop (+ nl 1)))
                       (begin
                         (seam-append! bv pos (- nl pos))
                         (wrap-bv-line-c! seam-bv 0 seam-len 1
                                          tab-width wrap-w-arg cont-arg word-wrap?
                                          u32-box push-row!)
                         (set! seam-len 0)
                         (loop (+ nl 1))))
                   (seam-append! bv pos (- len pos))))))))
     (rope-sumtree rope))
    ;; Emit final line row (no trailing newline)
    (wrap-bv-line-c! seam-bv 0 seam-len 0
                     tab-width wrap-w-arg cont-arg word-wrap?
                     u32-box push-row!)
    (sumtree-from-vector %display-row-sumtree-spec
                         (if (= out-idx out-cap)
                             out-vec
                             (vector-copy out-vec 0 out-idx)))))

(define* (project-display-snapshot buf-snap cfg #:optional (row-cache #f))
  "Full 5-stage projection of BUF-SNAP under CFG into an immutable `<display-snapshot>'."
  (let* ((rope (buffer-snapshot-rope buf-snap))
         (has-raw? (rope-has-raw-bytes? rope))
         (tab-width (cfg-tab-width cfg))
         (wrap-width (cfg-wrap-width cfg))
         (measure-fn (cfg-measure-fn cfg))
         (break-fn (cfg-break-fn cfg))
         (cont-indent (cfg-cont-indent cfg))
         (inlays (cfg-inlays cfg))
         (folds (cfg-folds cfg))
         (blocks (cfg-blocks cfg))
         (tree
          (if (and (sumtree-map-empty? inlays)
                   (sumtree-map-empty? folds)
                   (sumtree-map-empty? blocks)
                   (c-fast-wrap-eligible? has-raw? measure-fn break-fn))
              (project-undecorated-rope-fast rope tab-width wrap-width break-fn cont-indent)
              (let* ((max-row (- (rope-line-count rope) 1))
                     (total (rope-byte-length rope))
                     (merged-folds (resolve-and-merge-folds-in-range buf-snap folds 0 total))
                     (vis-inlays (resolve-visible-inlays-in-range buf-snap inlays merged-folds 0 total)))
                (let-values (((above-tbl below-tbl)
                              (resolve-visible-blocks-in-range buf-snap blocks merged-folds 0 total)))
                  (let ((rows-vec (project-row-range rope has-raw? 0 max-row max-row
                                                     vis-inlays merged-folds
                                                     above-tbl below-tbl
                                                     tab-width wrap-width measure-fn
                                                     break-fn cont-indent row-cache)))
                    (sumtree-from-vector %display-row-sumtree-spec rows-vec)))))))
    (%make-display-snapshot buf-snap cfg tree
                            (vector-ref (sumtree-summary tree) 4)
                            '()
                            row-cache)))

;;; ============================================================================
;;; 6. Incremental O(log R + ΔL) SumTree Splicing (D-02, G6a/G6b) & Rewrap Fiber
;;; ============================================================================

(define %rewrap-sync-row-threshold 4096)
(define %rewrap-bg-slice-rows 512)
(define %rewrap-dense-gap-rows 16)
(define %rewrap-dense-ratio-denom 4)

;; O(log R) descent finding the 0-based display-row index of the FIRST leaf item
;; whose post-item accumulated `buf-row-span >= TARGET-BUF-ROW` (the final display
;; row of the fused logical line ending at `TARGET-BUF-ROW - 1`).
(define-sumtree-descender (find-display-idx-for-buf-row-end tree target-buf-row)
  ((dr 0) (br 0))
  #:child (cs last?)
  #:let ((next-br (+ br (vector-ref cs 3))))
  #:hit? (or (>= next-br target-buf-row) last?)
  #:advance ((+ dr (vector-ref cs 0)) next-br)
  #:leaf ()
  dr)

;; O(log R) descent finding the buffer row owning 0-based display row TARGET-DROW.
(define-sumtree-descender (find-buf-row-at-display-idx tree target-drow)
  ((dr 0) (br 0))
  #:child (cs last?)
  #:let ((next-dr (+ dr (vector-ref cs 0))))
  #:hit? (or (> next-dr target-drow) last?)
  #:advance (next-dr (+ br (vector-ref cs 3)))
  #:leaf (raw)
  (+ br (raw-row-rel-buf-row raw)))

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

(define (expand-dirty-interval-for-folds-map old-bsnap old-rope old-max-r
                                             buf-snap new-rope new-max-r
                                             folds-map old-lo old-hi new-lo new-hi)
  "Symmetrically expand `[OLD-LO..OLD-HI]` and `[NEW-LO..NEW-HI]` outward to fixpoint
using O(log D + k) range-pruned fold queries so neither boundary splits any
multi-line or transitively chained overlapping fold. Returns
`(values elo ehi enlo enhi new-local-folds)'."
  (if (sumtree-map-empty? folds-map)
      (values old-lo old-hi new-lo new-hi '())
      (let loop ((olo old-lo) (ohi old-hi) (nlo new-lo) (nhi new-hi))
        (let-values (((olb ohb) (row-range-byte-bounds old-rope olo ohi old-max-r))
                     ((nlb nhb) (row-range-byte-bounds new-rope nlo nhi new-max-r)))
          (let* ((old-folds (resolve-and-merge-folds-in-range old-bsnap folds-map olb ohb))
                 (new-folds (resolve-and-merge-folds-in-range buf-snap folds-map nlb nhb))
                 (old-spans (folds->row-spans old-rope old-folds))
                 (new-spans (folds->row-spans new-rope new-folds))
                 (olo2 olo) (ohi2 ohi) (nlo2 nlo) (nhi2 nhi))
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
             old-spans)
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
             new-spans)
            (if (and (= olo2 olo) (= ohi2 ohi) (= nlo2 nlo) (= nhi2 nhi))
                (values olo ohi nlo nhi new-folds)
                (loop olo2 ohi2 nlo2 nhi2)))))))

(define (expand-row-span-two-fold-maps buf-snap rope max-r old-folds-map new-folds-map
                                       init-lo init-hi)
  "Expand closed buffer-row span `[INIT-LO .. INIT-HI]` outward to fixpoint against
both OLD-FOLDS-MAP and NEW-FOLDS-MAP on BUF-SNAP so splicing neither splits an
existing cached fused line nor a newly projected fused line (G6a).
Returns `(values lo hi new-local-folds)'."
  (let ((old-empty? (sumtree-map-empty? old-folds-map))
        (new-empty? (sumtree-map-empty? new-folds-map)))
    (cond
     ((and old-empty? new-empty?)
      (values init-lo init-hi '()))
     ((eq? old-folds-map new-folds-map)
      (let loop ((lo init-lo) (hi init-hi))
        (let-values (((lb hb) (row-range-byte-bounds rope lo hi max-r)))
          (let* ((flds (resolve-and-merge-folds-in-range buf-snap new-folds-map lb hb))
                 (lo2 lo)
                 (hi2 hi))
            (for-each (lambda (sp)
                        (when (< (car sp) lo2) (set! lo2 (car sp)))
                        (when (> (cdr sp) hi2) (set! hi2 (cdr sp))))
                      (folds->row-spans rope flds))
            (if (and (= lo2 lo) (= hi2 hi))
                (values lo hi flds)
                (loop lo2 hi2))))))
     (else
      (let loop ((lo init-lo) (hi init-hi))
        (let-values (((lb hb) (row-range-byte-bounds rope lo hi max-r)))
          (let* ((old-flds (if old-empty?
                               '()
                               (resolve-and-merge-folds-in-range buf-snap old-folds-map lb hb)))
                 (new-flds (if new-empty?
                               '()
                               (resolve-and-merge-folds-in-range buf-snap new-folds-map lb hb)))
                 (lo2 lo)
                 (hi2 hi))
            (for-each (lambda (sp)
                        (when (< (car sp) lo2) (set! lo2 (car sp)))
                        (when (> (cdr sp) hi2) (set! hi2 (cdr sp))))
                      (folds->row-spans rope old-flds))
            (for-each (lambda (sp)
                        (when (< (car sp) lo2) (set! lo2 (car sp)))
                        (when (> (cdr sp) hi2) (set! hi2 (cdr sp))))
                      (folds->row-spans rope new-flds))
            (if (and (= lo2 lo) (= hi2 hi))
                (values lo hi new-flds)
                (loop lo2 hi2)))))))))

(define (coalesce-row-spans spans)
  "Sort and merge overlapping or adjacent closed buffer-row spans `(LO . HI)`."
  (if (or (null? spans) (null? (cdr spans)))
      spans
      (let ((sorted (sort spans (lambda (a b)
                                  (or (< (car a) (car b))
                                      (and (= (car a) (car b))
                                           (< (cdr a) (cdr b))))))))
        (let loop ((rest (cdr sorted))
                   (cur-lo (caar sorted))
                   (cur-hi (cdar sorted))
                   (acc '()))
          (if (null? rest)
              (reverse (cons (cons cur-lo cur-hi) acc))
              (let ((lo (caar rest))
                    (hi (cdar rest)))
                (if (<= lo (+ cur-hi 1))
                    (loop (cdr rest) cur-lo (max cur-hi hi) acc)
                    (loop (cdr rest) lo hi (cons (cons cur-lo cur-hi) acc)))))))))

(define (group-dirty-rows-to-spans rows gap)
  "Group ascending buffer-row integers ROWS into closed `(LO . HI)` spans
merging consecutive rows within GAP."
  (if (null? rows)
      '()
      (let loop ((rest (cdr rows))
                 (cur-lo (car rows))
                 (cur-hi (car rows))
                 (acc '()))
        (if (null? rest)
            (reverse (cons (cons cur-lo cur-hi) acc))
            (let ((r (car rest)))
              (if (<= (- r cur-hi) gap)
                  (loop (cdr rest) cur-lo r acc)
                  (loop (cdr rest) r r (cons (cons cur-lo cur-hi) acc))))))))

(define* (project-and-splice-span tree buf-snap rope has-raw? max-r cfg lo hi known-folds
                                  #:optional (row-cache #f))
  "Project fold-aligned buffer-row range `[LO .. HI]` under CFG and splice into TREE."
  (let-values (((lb hb) (row-range-byte-bounds rope lo hi max-r)))
    (let* ((flds (or known-folds
                     (resolve-and-merge-folds-in-range buf-snap (cfg-folds cfg) lb hb)))
           (inls (resolve-visible-inlays-in-range buf-snap (cfg-inlays cfg) flds lb hb)))
      (let-values (((above-tbl below-tbl)
                    (resolve-visible-blocks-in-range buf-snap (cfg-blocks cfg) flds lb hb)))
        (let ((dirty-vec (project-row-range rope has-raw? lo hi max-r
                                            inls flds above-tbl below-tbl
                                            (cfg-tab-width cfg)
                                            (cfg-wrap-width cfg)
                                            (cfg-measure-fn cfg)
                                            (cfg-break-fn cfg)
                                            (cfg-cont-indent cfg)
                                            row-cache)))
          (splice-rows-tree-range tree max-r lo hi dirty-vec))))))

;;; --- Pending-rewrap interval algebra (G6b) ---

(define (pending-rewrap-row-count pending)
  (let loop ((rest pending) (acc 0))
    (if (null? rest)
        acc
        (let ((iv (car rest)))
          (loop (cdr rest) (+ acc (+ (- (cdr iv) (car iv)) 1)))))))

(define (pending-rewrap-subtract pending lo hi)
  "Subtract closed buffer-row range `[LO .. HI]` from sorted disjoint list PENDING."
  (if (or (null? pending) (> lo hi))
      pending
      (let loop ((rest pending) (acc '()))
        (if (null? rest)
            (reverse acc)
            (let* ((iv (car rest))
                   (a (car iv))
                   (b (cdr iv)))
              (if (or (< b lo) (> a hi))
                  (loop (cdr rest) (cons iv acc))
                  (let* ((acc1 (if (< a lo) (cons (cons a (- lo 1)) acc) acc))
                         (acc2 (if (> b hi) (cons (cons (+ hi 1) b) acc1) acc1)))
                    (loop (cdr rest) acc2))))))))

(define (pending-rewrap-apply-edit pending old-lo old-hi new-lo new-hi new-max-r)
  "Transform sorted disjoint PENDING buffer-row ranges across a Stage 1 text splice
replacing `[OLD-LO .. OLD-HI]` with freshly projected `[NEW-LO .. NEW-HI]`."
  (if (null? pending)
      '()
      (let ((delta (- new-hi old-hi)))
        (let loop ((rest pending) (acc '()))
          (if (null? rest)
              (reverse acc)
              (let* ((iv (car rest))
                     (a (car iv))
                     (b (cdr iv)))
                (cond
                 ((< b old-lo)
                  (loop (cdr rest) (cons iv acc)))
                 ((> a old-hi)
                  (let ((na (max 0 (+ a delta)))
                        (nb (min new-max-r (+ b delta))))
                    (loop (cdr rest)
                          (if (<= na nb) (cons (cons na nb) acc) acc))))
                 (else
                  (let* ((acc1 (if (< a old-lo)
                                   (let ((la (max 0 a))
                                         (lb (min new-max-r (- new-lo 1))))
                                     (if (<= la lb) (cons (cons la lb) acc) acc))
                                   acc))
                         (acc2 (if (> b old-hi)
                                   (let ((ra (max 0 (+ new-hi 1)))
                                         (rb (min new-max-r (+ b delta))))
                                     (if (<= ra rb) (cons (cons ra rb) acc1) acc1))
                                   acc1)))
                    (loop (cdr rest) acc2))))))))))

;;; --- Stage 2: Incremental decoration patch splicing (G6a) ---

(define (collect-config-patches raw-deltas from-ep to-ep)
  "Extract concatenated `(start-anc . end-anc)` anchor pairs stepping contiguously
from FROM-EP to TO-EP, or `#f' if config delta history overflowed or has a gap."
  (cond
   ((= from-ep to-ep) '())
   ((null? raw-deltas) #f)
   (else
    (let loop ((rest (reverse raw-deltas)) (cur from-ep) (acc '()))
      (cond
       ((= cur to-ep) acc)
       ((null? rest) #f)
       (else
        (let* ((e (car rest))
               (e0 (car e))
               (e1 (cadr e))
               (pairs (cddr e)))
          (cond
           ((<= e1 cur) (loop (cdr rest) cur acc))
           ((= e0 cur) (loop (cdr rest) e1 (append acc pairs)))
           (else #f)))))))))

(define (resolve-anchor-pair->row-span buf-snap max-r pair)
  (let* ((a (car pair))
         (b (cdr pair))
         (r0 (car (snapshot-resolve-anchor-point buf-snap a)))
         (r1 (if (eq? a b)
                 r0
                 (car (snapshot-resolve-anchor-point buf-snap b))))
         (lo (max 0 (min r0 r1 max-r)))
         (hi (max 0 (min (max r0 r1) max-r))))
    (cons lo hi)))

(define (splice-config-patches tree pending buf-snap rope has-raw? max-r
                               old-cfg new-cfg anchor-pairs)
  "Apply Stage 2 localized decoration patches from OLD-CFG to NEW-CFG on TREE in
O(log R + log D + ΔL). Returns `(values next-tree next-pending done-ranges)'."
  (cond
   ((null? anchor-pairs)
    (values tree pending '()))
   ((null? (cdr anchor-pairs))
    ;; Fast path: single decoration mutation (add/remove inlay, fold/unfold, add/remove block)
    (let ((sp (resolve-anchor-pair->row-span buf-snap max-r (car anchor-pairs))))
      (let-values (((lo hi local-folds)
                    (expand-row-span-two-fold-maps
                     buf-snap rope max-r
                     (cfg-folds old-cfg) (cfg-folds new-cfg)
                     (car sp) (cdr sp))))
        (let ((next-tree (project-and-splice-span tree buf-snap rope has-raw? max-r
                                                  new-cfg lo hi local-folds))
              (next-pending (pending-rewrap-subtract pending lo hi)))
          (values next-tree next-pending (list (cons lo hi)))))))
   (else
    ;; Multiple batched decoration mutations: coalesce raw spans -> fold-expand -> coalesce -> splice
    (let* ((raw-spans (coalesce-row-spans
                       (map (lambda (p) (resolve-anchor-pair->row-span buf-snap max-r p))
                            anchor-pairs)))
           (expanded-entries
            (map (lambda (sp)
                   (let-values (((lo hi flds)
                                 (expand-row-span-two-fold-maps
                                  buf-snap rope max-r
                                  (cfg-folds old-cfg) (cfg-folds new-cfg)
                                  (car sp) (cdr sp))))
                     (vector lo hi flds)))
                 raw-spans)))
      (if (null? (cdr expanded-entries))
          (let* ((e (car expanded-entries))
                 (lo (vector-ref e 0))
                 (hi (vector-ref e 1))
                 (flds (vector-ref e 2))
                 (next-tree (project-and-splice-span tree buf-snap rope has-raw? max-r
                                                     new-cfg lo hi flds))
                 (next-pending (pending-rewrap-subtract pending lo hi)))
            (values next-tree next-pending (list (cons lo hi))))
          (let ((merged (coalesce-row-spans
                         (map (lambda (e) (cons (vector-ref e 0) (vector-ref e 1)))
                              expanded-entries))))
            (let loop ((rest merged) (cur-tree tree) (cur-pending pending))
              (if (null? rest)
                  (values cur-tree cur-pending merged)
                  (let* ((sp (car rest))
                         (lo (car sp))
                         (hi (cdr sp))
                         (next-tree (project-and-splice-span cur-tree buf-snap rope has-raw? max-r
                                                             new-cfg lo hi #f))
                         (next-pending (pending-rewrap-subtract cur-pending lo hi)))
                    (loop (cdr rest) next-tree next-pending))))))))))

;;; --- Stage 3: 8-Slot Subtree-Pruning Rewrapper (G6b) ---

(define (can-skip-rewrap-summary? summary new-ww)
  "O(1) subtree-pruning invariant: any subtree with zero `'soft-wrap` rows and
`max-content-cols <= new-ww` (or `new-ww == #f`) is `eq?` invariant under NEW-WW."
  (and (= (vector-ref summary 6) 0)
       (or (not new-ww)
           (<= (vector-ref summary 7) new-ww))))

(define (rewrap-rows-range tree buf-snap rope has-raw? max-r cfg range-lo range-hi)
  "Subtree-pruned rewrap of buffer rows `[RANGE-LO .. RANGE-HI]` in TREE under CFG.
Returns TREE `eq?` unchanged in O(1) when the summary proves invariance."
  (let ((lo0 (max 0 (min range-lo max-r)))
        (hi0 (max 0 (min range-hi max-r)))
        (new-ww (cfg-wrap-width cfg)))
    (cond
     ((> lo0 hi0) tree)
     ((can-skip-rewrap-summary? (sumtree-summary tree) new-ww) tree)
     (else
      (let-values (((rlo rhi r-folds)
                    (expand-row-span-two-fold-maps
                     buf-snap rope max-r
                     (cfg-folds cfg) (cfg-folds cfg)
                     lo0 hi0)))
        (let ((dirty-rev '())
              (dirty-cnt 0)
              (last-dirty -1))
          (sumtree-walk-range tree
            ((br 0))
            #:while (<= br rhi)
            #:child (cs)
            #:let ((next-br (+ br (vector-ref cs 3))))
            #:visit? (and (>= next-br rlo)
                          (not (can-skip-rewrap-summary? cs new-ww)))
            #:advance (next-br)
            #:leaf (raw)
            (when (and (>= br rlo)
                       (<= br rhi)
                       (not (= br last-dirty))
                       (not (eq? (raw-row-kind raw) 'block-line))
                       (or (eq? (raw-row-kind raw) 'soft-wrap)
                           (and new-ww (> (raw-row-display-cols raw) new-ww))))
              (set! last-dirty br)
              (set! dirty-cnt (+ dirty-cnt 1))
              (set! dirty-rev (cons br dirty-rev))))
          (cond
           ((= dirty-cnt 0) tree)
           ((>= (* dirty-cnt %rewrap-dense-ratio-denom) (+ (- rhi rlo) 1))
            ;; Dense range: single streaming cursor projection & splice
            (if (and (= rlo 0) (= rhi max-r)
                     (sumtree-map-empty? (cfg-inlays cfg))
                     (sumtree-map-empty? (cfg-folds cfg))
                     (sumtree-map-empty? (cfg-blocks cfg))
                     (c-fast-wrap-eligible? has-raw? (cfg-measure-fn cfg) (cfg-break-fn cfg)))
                (project-undecorated-rope-fast rope (cfg-tab-width cfg) new-ww
                                               (cfg-break-fn cfg) (cfg-cont-indent cfg))
                (project-and-splice-span tree buf-snap rope has-raw? max-r cfg rlo rhi r-folds)))
           (else
            ;; Sparse dirty rows: coalesce nearby rows, fold-align, splice each span
            (let* ((raw-spans (group-dirty-rows-to-spans (reverse dirty-rev) %rewrap-dense-gap-rows))
                   (expanded
                    (coalesce-row-spans
                     (map (lambda (sp)
                            (let-values (((lo hi _f)
                                          (expand-row-span-two-fold-maps
                                           buf-snap rope max-r
                                           (cfg-folds cfg) (cfg-folds cfg)
                                           (car sp) (cdr sp))))
                              (cons lo hi)))
                          raw-spans))))
              (let loop ((rest expanded) (cur-tree tree))
                (if (null? rest)
                    cur-tree
                    (let ((sp (car rest)))
                      (loop (cdr rest)
                            (project-and-splice-span cur-tree buf-snap rope has-raw? max-r
                                                     cfg (car sp) (cdr sp) #f))))))))))))))

(define (apply-wrap-width-stage dmap tree buf-snap rope has-raw? max-r cfg)
  "Apply Stage 3 wrap-width transition to TREE. Returns `(values next-tree pending-rewrap)':
  - O(1) whole-tree skip if `can-skip-rewrap-summary?' holds;
  - Synchronous subtree-pruned rewrap when no rewrap Fiber is running or buffer <= 4096 rows;
  - Viewport-first synchronous splice + off-screen pending ranges when rewrap Fiber is active."
  (let ((new-ww (cfg-wrap-width cfg)))
    (cond
     ((can-skip-rewrap-summary? (sumtree-summary tree) new-ww)
      (values tree '()))
     ((or (not (display-map-rewrap-fiber-running? dmap))
          (<= (+ max-r 1) %rewrap-sync-row-threshold))
      (values (rewrap-rows-range tree buf-snap rope has-raw? max-r cfg 0 max-r)
              '()))
     (else
      (let* ((vp (atomic-box-ref (%display-map-viewport-box dmap)))
             (vp-start-drow (car vp))
             (vp-vis-rows (cdr vp))
             (total-drows (vector-ref (sumtree-summary tree) 0))
             (start-br (if (<= total-drows 0)
                           0
                           (max 0 (min max-r
                                       (find-buf-row-at-display-idx
                                        tree (min vp-start-drow (- total-drows 1)))))))
             (raw-lo start-br)
             (raw-hi (min max-r (+ start-br (max (* 2 vp-vis-rows) 128)))))
        (let-values (((vp-lo vp-hi _flds)
                      (expand-row-span-two-fold-maps
                       buf-snap rope max-r
                       (cfg-folds cfg) (cfg-folds cfg)
                       raw-lo raw-hi)))
          (let* ((tree1 (rewrap-rows-range tree buf-snap rope has-raw? max-r cfg vp-lo vp-hi))
                 (pending (pending-rewrap-subtract (list (cons 0 max-r)) vp-lo vp-hi)))
            (values tree1 pending))))))))

;;; --- Stage 1 + 2 + 3 Composable Incremental Pipeline ---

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

(define (resplice-dynamic-blocks tree pending buf-snap new-rope has-raw? new-max-r
                                 cfg done-ranges)
  "Re-splice any fused line carrying a dynamic block procedure outside DONE-RANGES
using O(log D + k) range-scoped decoration resolution (P3).
Returns `(values next-tree next-pending)'."
  (let ((dyn-map (cfg-dyn-blocks cfg)))
    (if (sumtree-map-empty? dyn-map)
        (values tree pending)
        (let loop ((blks (sumtree-map-values dyn-map))
                   (cur-tree tree)
                   (cur-pending pending)
                   (done done-ranges))
          (if (null? blks)
              (values cur-tree cur-pending)
              (let* ((blk (car blks))
                     (r (car (snapshot-resolve-anchor-point buf-snap (block-decoration-anchor blk)))))
                (if (any (lambda (rng) (and (>= r (car rng)) (<= r (cdr rng)))) done)
                    (loop (cdr blks) cur-tree cur-pending done)
                    (let-values (((lo hi local-folds)
                                  (expand-row-span-two-fold-maps
                                   buf-snap new-rope new-max-r
                                   (cfg-folds cfg) (cfg-folds cfg)
                                   r r)))
                      (let ((next-tree (project-and-splice-span cur-tree buf-snap new-rope has-raw?
                                                                new-max-r cfg lo hi local-folds))
                            (next-pending (pending-rewrap-subtract cur-pending lo hi)))
                        (loop (cdr blks) next-tree next-pending (cons (cons lo hi) done)))))))))))

(define (incremental-project-display-snapshot dmap buf cached buf-snap cfg)
  "Composable 3-stage O(log R + log D + ΔL) incremental SumTree splicing from CACHED
to `(BUF-SNAP, CFG)':
  Stage 1: buffer text deltas under cached config (`old-bsnap -> buf-snap');
  Stage 2: localized decoration patches (`old-cfg -> cfg');
  Stage 3: 8-slot subtree-pruned / viewport-first wrap-width transition.
Falls back cleanly to full `project-display-snapshot' whenever delta history is unavailable."
  (let* ((old-bsnap (display-snapshot-buffer-snapshot cached))
         (old-cfg (%display-snapshot-config cached))
         (old-ep (cfg-epoch old-cfg))
         (new-ep (cfg-epoch cfg))
         (row-cache (%display-map-row-cache dmap))
         (cfg-patches (collect-config-patches (cfg-deltas cfg) old-ep new-ep)))
    (if (not cfg-patches)
        (project-display-snapshot buf-snap cfg row-cache)
        (let* ((old-ver (buffer-snapshot-version old-bsnap))
               (new-ver (buffer-snapshot-version buf-snap))
               (same-bsnap? (eq? old-bsnap buf-snap))
               (deltas (cond
                        (same-bsnap? '())
                        ((= old-ver new-ver) '())
                        ((> new-ver old-ver) (buffer-deltas-since buf old-ver new-ver))
                        (else #f))))
          (if (not deltas)
              (project-display-snapshot buf-snap cfg row-cache)
              (let* ((old-tree (display-snapshot-rows-sumtree cached))
                     (old-pending (%display-snapshot-pending-rewrap cached))
                     (new-rope (buffer-snapshot-rope buf-snap))
                     (has-raw? (rope-has-raw-bytes? new-rope))
                     (new-max-r (- (rope-line-count new-rope) 1)))
                ;; Stage 1: text deltas under old-cfg
                (let-values (((ok1? tree1 pending1 stage1-range)
                              (if (null? deltas)
                                  (values #t old-tree old-pending #f)
                                  (let* ((old-rope (buffer-snapshot-rope old-bsnap))
                                         (old-max-r (- (rope-line-count old-rope) 1)))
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
                                            (values #f #f #f #f)
                                            (let-values (((elo ehi enlo enhi old-cfg-folds)
                                                          (expand-dirty-interval-for-folds-map
                                                           old-bsnap old-rope old-max-r
                                                           buf-snap new-rope new-max-r
                                                           (cfg-folds old-cfg) olo ohi nlo nhi)))
                                              (if (not (and (= elo enlo)
                                                            (= (- old-max-r ehi) (- new-max-r enhi))))
                                                  (values #f #f #f #f)
                                                  (let-values (((nlb nhb) (row-range-byte-bounds new-rope enlo enhi new-max-r)))
                                                    (let ((vis-inlays (resolve-visible-inlays-in-range
                                                                       buf-snap (cfg-inlays old-cfg) old-cfg-folds nlb nhb)))
                                                      (let-values (((above-tbl below-tbl)
                                                                    (resolve-visible-blocks-in-range
                                                                     buf-snap (cfg-blocks old-cfg) old-cfg-folds nlb nhb)))
                                                        (let* ((dirty-vec (project-row-range new-rope has-raw? enlo enhi new-max-r
                                                                                             vis-inlays old-cfg-folds
                                                                                             above-tbl below-tbl
                                                                                             (cfg-tab-width old-cfg)
                                                                                             (cfg-wrap-width old-cfg)
                                                                                             (cfg-measure-fn old-cfg)
                                                                                             (cfg-break-fn old-cfg)
                                                                                             (cfg-cont-indent old-cfg)
                                                                                             row-cache))
                                                               (t1 (splice-rows-tree-range old-tree old-max-r elo ehi dirty-vec))
                                                               (p1 (pending-rewrap-apply-edit old-pending elo ehi enlo enhi new-max-r)))
                                                          (values #t t1 p1 (cons enlo enhi)))))))))))))))
                  (if (not ok1?)
                      (project-display-snapshot buf-snap cfg row-cache)
                      ;; Stage 2: decoration patches (old-cfg -> cfg)
                      (let-values (((tree2 pending2 stage2-ranges)
                                    (splice-config-patches tree1 pending1 buf-snap new-rope has-raw?
                                                           new-max-r old-cfg cfg cfg-patches)))
                        ;; Stage 3: wrap-width / break-opportunities-fn / continuation-indent transition
                        (let-values (((tree3 pending3)
                                      (if (and (eqv? (cfg-wrap-width old-cfg) (cfg-wrap-width cfg))
                                               (eq? (cfg-break-fn old-cfg) (cfg-break-fn cfg))
                                               (eqv? (cfg-cont-indent old-cfg) (cfg-cont-indent cfg)))
                                          (values tree2 pending2)
                                          (apply-wrap-width-stage dmap tree2 buf-snap new-rope
                                                                  has-raw? new-max-r cfg))))
                          ;; Dynamic blocks re-splice when buffer snapshot changed
                          (let-values (((tree4 pending4)
                                        (if (or same-bsnap? (sumtree-map-empty? (cfg-dyn-blocks cfg)))
                                            (values tree3 pending3)
                                            (let ((done-ranges
                                                   (if (and (= old-ep new-ep) stage1-range)
                                                       (list stage1-range)
                                                       stage2-ranges)))
                                              (resplice-dynamic-blocks tree3 pending3 buf-snap new-rope
                                                                       has-raw? new-max-r cfg done-ranges)))))
                            (%make-display-snapshot buf-snap cfg tree4
                                                    (vector-ref (sumtree-summary tree4) 4)
                                                    pending4
                                                    row-cache))))))))))))

;;; --- Monotonic CAS Cache & Background Rewrap Fiber (D-05, G6b, INV-B5) ---

(define (cache-should-replace? cur fresh)
  "Monotonic dominance test preventing a slower concurrent Fiber from overwriting
a newer or more-complete cached `<display-snapshot>' (D-05, G6b)."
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
                 (> f-sver c-sver)
                 (and (= f-ep c-ep)
                      (= f-ver c-ver)
                      (= f-sver c-sver)
                      (< (pending-rewrap-row-count (%display-snapshot-pending-rewrap fresh))
                         (pending-rewrap-row-count (%display-snapshot-pending-rewrap cur)))))))))

(define (install-cached-snapshot! dmap fresh)
  (let ((box (%display-map-cache-box dmap)))
    (let loop ()
      (let ((cur (atomic-box-ref box)))
        (if (cache-should-replace? cur fresh)
            (if (eq? (atomic-box-compare-and-swap! box cur fresh) cur)
                #t
                (loop))
            #f)))))

;; INV-B5 / Whippet GC safety: never touch autoloaded `signal-condition!' unless
;; a background rewrap session is actively running.
(define (notify-rewrap-fiber! dmap)
  (let ((sess (atomic-box-ref (%display-map-rewrap-session-box dmap))))
    (when sess
      (let ((c (atomic-box-ref (vector-ref sess 1))))
        (when c
          (false-if-exception (signal-condition! c)))))))

(define (display-map-snapshot dmap)
  "Return the current immutable `<display-snapshot>' for DMAP, reusing the cached
snapshot whenever buffer snapshot (`eq?') and display config epoch are unchanged,
and incrementally splicing in O(log R + log D + ΔL) on buffer edits, localized
decoration mutations, and wrap-width changes (D-02, D-05, G6a/G6b)."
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
                              (= (%display-snapshot-layout-epoch cached) (cfg-layout-epoch cfg)))
                         (incremental-project-display-snapshot dmap buf cached buf-snap cfg)
                         (project-display-snapshot buf-snap cfg (%display-map-row-cache dmap)))))
          (install-cached-snapshot! dmap fresh)
          (when (pair? (%display-snapshot-pending-rewrap fresh))
            (notify-rewrap-fiber! dmap))
          fresh))))

(define (display-map-rewrap-now! dmap)
  "Synchronously finish any pending off-screen rewrapping for DMAP and return the
complete immutable `<display-snapshot>' (`display-snapshot-rewrap-complete?' => `#t')."
  (assert-display-map 'display-map-rewrap-now! dmap)
  (let ((snap (display-map-snapshot dmap)))
    (if (null? (%display-snapshot-pending-rewrap snap))
        snap
        (let* ((buf-snap (display-snapshot-buffer-snapshot snap))
               (cfg (%display-snapshot-config snap))
               (rope (buffer-snapshot-rope buf-snap))
               (has-raw? (rope-has-raw-bytes? rope))
               (max-r (- (rope-line-count rope) 1))
               (final-tree
                (let loop ((rest (%display-snapshot-pending-rewrap snap))
                           (cur-tree (display-snapshot-rows-sumtree snap)))
                  (if (null? rest)
                      cur-tree
                      (let ((iv (car rest)))
                        (loop (cdr rest)
                              (rewrap-rows-range cur-tree buf-snap rope has-raw? max-r cfg
                                                 (car iv) (cdr iv)))))))
               (fresh (%make-display-snapshot buf-snap cfg final-tree
                                              (vector-ref (sumtree-summary final-tree) 4)
                                              '()
                                              (%display-map-row-cache dmap))))
          (install-cached-snapshot! dmap fresh)
          fresh))))

(define (rewrap-one-background-slice! dmap slice-rows on-rewrap)
  "Advance DMAP's background off-screen rewrapping by one bounded slice of up to
SLICE-ROWS buffer rows. Returns `'more`, `'done`, or `'idle`."
  (let ((cached (atomic-box-ref (%display-map-cache-box dmap))))
    (if (not cached)
        'idle
        (let* ((buf-snap (buffer-snapshot (display-map-buffer dmap)))
               (cfg (atomic-box-ref (%display-map-config-box dmap)))
               (cur (if (or (not (eq? (display-snapshot-buffer-snapshot cached) buf-snap))
                            (not (= (%display-snapshot-config-epoch cached) (cfg-epoch cfg))))
                        (if (or (pair? (%display-snapshot-pending-rewrap cached))
                                (not (eqv? (display-snapshot-wrap-width cached)
                                           (cfg-wrap-width cfg)))
                                (not (eq? (display-snapshot-break-opportunities-fn cached)
                                          (cfg-break-fn cfg)))
                                (not (eqv? (display-snapshot-continuation-indent cached)
                                           (cfg-cont-indent cfg))))
                            (display-map-snapshot dmap)
                            #f)
                        cached)))
          (if (not cur)
              'idle
              (let ((pending (%display-snapshot-pending-rewrap cur)))
                (if (null? pending)
                    'done
                    (let* ((bs (display-snapshot-buffer-snapshot cur))
                           (c (%display-snapshot-config cur))
                           (rope (buffer-snapshot-rope bs))
                           (has-raw? (rope-has-raw-bytes? rope))
                           (max-r (- (rope-line-count rope) 1))
                           (iv (car pending))
                           (slo (car iv))
                           (shi (min (cdr iv) (+ slo slice-rows -1))))
                      (let-values (((elo ehi _flds)
                                    (expand-row-span-two-fold-maps
                                     bs rope max-r (cfg-folds c) (cfg-folds c) slo shi)))
                        (let* ((next-tree (rewrap-rows-range (display-snapshot-rows-sumtree cur)
                                                             bs rope has-raw? max-r c elo ehi))
                               (next-pending (pending-rewrap-subtract pending elo ehi))
                               (fresh (%make-display-snapshot bs c next-tree
                                                              (vector-ref (sumtree-summary next-tree) 4)
                                                              next-pending
                                                              (%display-map-row-cache dmap)))
                               (installed? (install-cached-snapshot! dmap fresh)))
                          (when (and installed? (null? next-pending) on-rewrap)
                            (false-if-exception (on-rewrap fresh)))
                          (if (null? next-pending) 'done 'more)))))))))))

(define (display-map-rewrap-fiber-running? dmap)
  "Return `#t' if DMAP currently has a running background rewrap Fiber."
  (assert-display-map 'display-map-rewrap-fiber-running? dmap)
  (and (atomic-box-ref (%display-map-rewrap-session-box dmap)) #t))

(define* (start-display-map-rewrap-fiber! dmap
                                          #:key
                                          (slice-rows %rewrap-bg-slice-rows)
                                          (slice-budget-us 1000)
                                          (on-rewrap #f))
  "Spawn a coalesced cooperative background rewrap Fiber for DMAP using a single
per-session condition token (zero helper fibers, zero stop/restart ABA). Must be
called inside an active Fibers scheduler (G6b, INV-B5)."
  (assert-display-map 'start-display-map-rewrap-fiber! dmap)
  (require-fibers-scheduler 'start-display-map-rewrap-fiber!)
  (assert-pos-int 'start-display-map-rewrap-fiber! "slice-rows" slice-rows)
  (assert-pos-int 'start-display-map-rewrap-fiber! "slice-budget-us" slice-budget-us)
  (when (and on-rewrap (not (procedure? on-rewrap)))
    (raise-assertion-error 'start-display-map-rewrap-fiber!
                           "on-rewrap must be #f or a procedure"))
  ;; Session vector: #(alive-box wake-cond-box on-rewrap)
  (let* ((alive-box (make-atomic-box #t))
         (cond-box (make-atomic-box (make-condition)))
         (sess (vector alive-box cond-box on-rewrap))
         (budget-ns (* slice-budget-us 1000)))
    (if (not (eq? (atomic-box-compare-and-swap! (%display-map-rewrap-session-box dmap) #f sess) #f))
        #f
        (begin
          (spawn-fiber
           (lambda ()
             (with-exception-handler
               (lambda (ex)
                 (atomic-box-set! alive-box #f)
                 (atomic-box-compare-and-swap! (%display-map-rewrap-session-box dmap) sess #f)
                 (raise-exception ex))
               (lambda ()
                 (let loop ()
                   ;; Publish fresh wake condition BEFORE inspecting state so no wakeup is lost
                   (let ((wake-c (make-condition)))
                     (atomic-box-set! cond-box wake-c)
                     (when (atomic-box-ref alive-box)
                       (let ((start-ns (monotonic-ns)))
                         (let slice-loop ()
                           (when (atomic-box-ref alive-box)
                             (let ((status (rewrap-one-background-slice! dmap slice-rows on-rewrap)))
                               (cond
                                ((eq? status 'more)
                                 (if (and (not (%test-yield-hook))
                                          (< (- (monotonic-ns) start-ns) budget-ns))
                                     (slice-loop)
                                     (begin
                                       (yield-current-task)
                                       (maybe-test-yield!)
                                       (loop))))
                                (else
                                 (when (atomic-box-ref alive-box)
                                   (perform-operation (wait-operation wake-c))
                                   (maybe-test-yield!)
                                   (loop))))))))))))
               #:unwind? #t)))
          #t))))

(define (stop-display-map-rewrap-fiber! dmap)
  "Signal DMAP's background rewrap Fiber to stop cleanly (zero helper fibers)."
  (assert-display-map 'stop-display-map-rewrap-fiber! dmap)
  (let ((sess (atomic-box-swap! (%display-map-rewrap-session-box dmap) #f)))
    (if (not sess)
        #f
        (begin
          (atomic-box-set! (vector-ref sess 0) #f)
          (let ((c (atomic-box-ref (vector-ref sess 1))))
            (when c
              (false-if-exception (signal-condition! c))))
          #t))))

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

(define (materialize-single-row dsnap raw rope has-raw? dr b br)
  (let* ((cache (%display-snapshot-row-cache dsnap))
         (limit (if cache (row-cache-max-entries cache) 0)))
    (if (> limit 0)
        (with-nonblocking-lock (row-cache-lock cache)
          (lambda ()
            (when (> (+ (row-cache-cur-count cache) 1) limit)
              (rotate-row-cache-locked! cache))
            (materialize-or-reuse-row-locked!
             cache raw rope has-raw? dr b br (lambda () #f))))
        (materialize-raw-row raw rope has-raw? dr b br))))

(define (display-snapshot-row-at target row-idx)
  "Return the materialized `<display-row>' at 0-based display row ROW-IDX in O(log R)."
  (let* ((dsnap (resolve-snapshot 'display-snapshot-row-at target))
         (total (display-snapshot-row-count dsnap))
         (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
         (has-raw? (rope-has-raw-bytes? rope)))
    (assert-exact-int-range 'display-snapshot-row-at "row-idx" row-idx 0 (- total 1))
    (sumtree-descend (display-snapshot-rows-sumtree dsnap)
      ((dr 0) (b 0) (br 0))
      #:child (cs)
      #:let ((next-dr (+ dr (vector-ref cs 0))))
      #:hit? (> next-dr row-idx)
      #:advance (next-dr
                 (+ b (vector-ref cs 2))
                 (+ br (vector-ref cs 3)))
      #:leaf (raw-row)
      (materialize-single-row dsnap raw-row rope has-raw? dr b br))))

(define (display-snapshot-rows target start-row count)
  "Return a list of up to COUNT contiguous materialized `<display-row>'s starting
at START-ROW in O(log R + COUNT), reusing cached rows across frames and incremental
snapshots via the two-generation `<row-layout-cache>' (G7)."
  (let* ((dsnap (resolve-snapshot 'display-snapshot-rows target))
         (total (display-snapshot-row-count dsnap)))
    (assert-non-neg-int 'display-snapshot-rows "start-row" start-row)
    (assert-non-neg-int 'display-snapshot-rows "count" count)
    (if (or (= count 0) (>= start-row total))
        '()
        (let* ((rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
               (has-raw? (rope-has-raw-bytes? rope))
               (end-row (min total (+ start-row count)))
               (batch-len (- end-row start-row))
               (cache (%display-snapshot-row-cache dsnap))
               (limit (if cache (row-cache-max-entries cache) 0)))
          (if (and (> limit 0) (<= batch-len limit))
              (with-nonblocking-lock (row-cache-lock cache)
                (lambda ()
                  (when (> (+ (row-cache-cur-count cache) batch-len) limit)
                    (rotate-row-cache-locked! cache))
                  (let ((cc #f)
                        (acc '()))
                    (define (get-cc!)
                      (or cc
                          (let ((c (make-rope-chunk-cursor rope 0)))
                            (set! cc c)
                            c)))
                    (sumtree-walk-range (display-snapshot-rows-sumtree dsnap)
                      ((dr 0) (b 0) (br 0))
                      #:while (< dr end-row)
                      #:child (cs)
                      #:let ((next-dr (+ dr (vector-ref cs 0))))
                      #:visit? (> next-dr start-row)
                      #:advance (next-dr
                                 (+ b (vector-ref cs 2))
                                 (+ br (vector-ref cs 3)))
                      #:leaf (raw-row)
                      (set! acc
                            (cons (materialize-or-reuse-row-locked!
                                   cache raw-row rope has-raw? dr b br get-cc!)
                                  acc)))
                    (reverse acc))))
              (let ((cc (make-rope-chunk-cursor rope 0))
                    (acc '()))
                (sumtree-walk-range (display-snapshot-rows-sumtree dsnap)
                  ((dr 0) (b 0) (br 0))
                  #:while (< dr end-row)
                  #:child (cs)
                  #:let ((next-dr (+ dr (vector-ref cs 0))))
                  #:visit? (> next-dr start-row)
                  #:advance (next-dr
                             (+ b (vector-ref cs 2))
                             (+ br (vector-ref cs 3)))
                  #:leaf (raw-row)
                  (set! acc (cons (materialize-raw-row raw-row rope has-raw? dr b br cc)
                                  acc)))
                (reverse acc)))))))

(define (display-map-lines target start-row count)
  "Alias for `display-snapshot-rows'."
  (display-snapshot-rows target start-row count))

(define (find-content-row-for-byte dsnap target-byte)
  "O(log R) relative SumTree descent finding and materializing the first content
`<display-row>' owning TARGET-BYTE."
  (let* ((target-key (+ (* target-byte 2) 1))
         (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
         (has-raw? (rope-has-raw-bytes? rope)))
    (sumtree-descend (display-snapshot-rows-sumtree dsnap)
      ((dr 0) (b 0) (br 0))
      #:exhausted #f
      #:child (cs)
      #:let ((rel-k (vector-ref cs 5))
             (abs-k (if (< rel-k 0) -1 (+ (* 2 b) rel-k))))
      #:hit? (>= abs-k target-key)
      #:advance ((+ dr (vector-ref cs 0))
                 (+ b (vector-ref cs 2))
                 (+ br (vector-ref cs 3)))
      #:leaf (raw-row)
      (materialize-single-row dsnap raw-row rope has-raw? dr b br))))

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
           ((eq? kind 'wrap-prefix)
            (loop (cdr segs) c1))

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
