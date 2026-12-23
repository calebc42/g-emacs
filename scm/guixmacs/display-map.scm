;;; guixmacs --- 5-Stage DisplayMap Pipeline (Inlay -> Fold -> Tab -> Wrap -> Block)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Milestone 1D over (guixmacs sumtree), (guixmacs rope), and
;;; (guixmacs buffer):
;;;   Stage 1: InlayMap  — virtual inline hints/annotations ('before / 'after)
;;;   Stage 2: FoldMap   — collapsible intra-line & multi-line regions (nested/overlap merging)
;;;   Stage 3: TabMap    — tab-stop expansion (configurable tab-width)
;;;   Stage 4: WrapMap   — soft-wrapping driven by pluggable measure-line-fn
;;;   Stage 5: BlockMap  — virtual 'above / 'below inter-line blocks
;;;
;;; Rows are stored in a persistent B+ SumTree summarized by (row-count . max-upper-key)
;;; enabling O(log R) bidirectional buffer-byte/point <-> display-point translation and
;;; O(log R + K) viewport slicing.
;;; INV-B5: zero eager (fibers ...) or (system repl ...) imports.

(define-module (guixmacs display-map)
  #:use-module (srfi srfi-1)
  #:use-module (srfi srfi-9)
  #:use-module (srfi srfi-9 gnu)
  #:use-module (srfi srfi-11)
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
;;; 1. Validation & Character Width / Pluggable Measurement
;;; ============================================================================

(define (assert-single-line-string who name s)
  (unless (string? s)
    (raise-assertion-error who (format #f "~a must be a string, got ~s" name s)))
  (let ((len (string-length s)))
    (let loop ((i 0))
      (when (< i len)
        (let ((ch (string-ref s i)))
          (when (or (char=? ch #\nul) (char=? ch #\newline))
            (raise-assertion-error
             who
             (format #f "~a must not contain NUL or newline characters" name)))
          (loop (+ i 1)))))))

(define (assert-non-neg-int who name v)
  (unless (and (integer? v) (exact? v) (>= v 0))
    (raise-assertion-error who (format #f "~a must be a non-negative exact integer, got ~s"
                                       name v))))

(define (assert-pos-int who name v)
  (unless (and (integer? v) (exact? v) (>= v 1))
    (raise-assertion-error who (format #f "~a must be a positive exact integer, got ~s"
                                       name v))))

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

(define (default-terminal-char-width ch)
  "Return terminal cell width (0, 1, or 2) for Unicode character CH."
  (let ((cp (char->integer ch)))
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
     (else 1))))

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

(define-record-type <display-point>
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

(define-record-type <inlay>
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

(define-record-type <fold-range>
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

(define-record-type <block-decoration>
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

(define-record-type <display-segment>
  (%make-display-segment kind text b-start b-end c-start c-end meta)
  display-segment?
  (kind display-segment-kind)
  (text display-segment-text)
  (b-start display-segment-buffer-start-byte)
  (b-end display-segment-buffer-end-byte)
  (c-start display-segment-display-start-col)
  (c-end display-segment-display-end-col)
  (meta display-segment-meta))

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

(define-record-type <display-row>
  (%make-display-row index kind buffer-row b-start b-end display-cols segments upper-key)
  display-row?
  (index display-row-index)
  (kind display-row-kind)
  (buffer-row display-row-buffer-row)
  (b-start display-row-buffer-start-byte)
  (b-end display-row-buffer-end-byte)
  (display-cols display-row-display-cols)
  (segments display-row-segments)
  (upper-key %display-row-upper-key))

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
;;; 3. Display-Row SumTree Spec: (row-count . max-upper-key)
;;; ============================================================================

;; Monoid identity: (0 . -1)
;;   - For 'block-line rows: upper-key = -1 (skipped during buffer-byte descent!)
;;   - For content rows ('buffer-line / 'soft-wrap):
;;       upper-key = (+ (* b-end 2) (if owns-end-inclusive? 1 0))
;;   - Seeking target-byte descends to the first leaf with upper-key >= (+ (* target-byte 2) 1).

(define %empty-row-summary (cons 0 -1))

(define (row-summary-add a b)
  (cons (+ (car a) (car b))
        (max (cdr a) (cdr b))))

(define (row-item-summary row)
  (cons 1 (%display-row-upper-key row)))

(define %display-row-sumtree-spec
  (make-sumtree-spec #:empty-summary %empty-row-summary
                     #:add-summary row-summary-add
                     #:item-summary row-item-summary))

;;; ============================================================================
;;; 4. <display-snapshot> & <display-map> State
;;; ============================================================================

(define-record-type <display-snapshot>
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
  (car (sumtree-summary (display-snapshot-rows-sumtree dsnap))))

;; Immutable config bundle stored inside atomic-box for lock-free updates
(define-record-type <display-config>
  (%make-display-config epoch tab-width wrap-width measure-fn inlays folds blocks)
  display-config?
  (epoch cfg-epoch)
  (tab-width cfg-tab-width)
  (wrap-width cfg-wrap-width)
  (measure-fn cfg-measure-fn)
  (inlays cfg-inlays)
  (folds cfg-folds)
  (blocks cfg-blocks))

(define-record-type <display-map>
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
  (unless (anchor? anchor)
    (raise-assertion-error 'display-map-add-inlay!
                           (format #f "expected <anchor>, got ~s" anchor)))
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
  (assert-display-map 'display-map-fold! dmap)
  (assert-single-line-string 'display-map-fold! "fold placeholder" placeholder)
  (let* ((buf (display-map-buffer dmap))
         (snap (buffer-snapshot buf))
         (start-anc (cond
                     ((anchor? start) start)
                     ((and (integer? start) (exact? start))
                      (buffer-anchor-at snap start 'left))
                     (else
                      (raise-assertion-error
                       'display-map-fold!
                       (format #f "start must be <anchor> or byte offset, got ~s" start)))))
         (end-anc (cond
                   ((anchor? end) end)
                   ((and (integer? end) (exact? end))
                    (buffer-anchor-at snap end 'right))
                   (else
                    (raise-assertion-error
                     'display-map-fold!
                     (format #f "end must be <anchor> or byte offset, got ~s" end)))))
         (id (atomic-next-id! (%display-map-next-id-box dmap)))
         (fr (%make-fold-range id start-anc end-anc placeholder)))
    (update-config! dmap
      (lambda (c)
        (%make-display-config (+ (cfg-epoch c) 1) (cfg-tab-width c) (cfg-wrap-width c)
                              (cfg-measure-fn c) (cfg-inlays c)
                              (append (cfg-folds c) (list fr))
                              (cfg-blocks c))))
    id))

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

(define (display-map-add-block! dmap anchor placement render-lines)
  (assert-display-map 'display-map-add-block! dmap)
  (unless (anchor? anchor)
    (raise-assertion-error 'display-map-add-block!
                           (format #f "expected <anchor>, got ~s" anchor)))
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

;; Resolved blocks keyed by buffer-row in two hash tables: above-tbl and below-tbl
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
                  (raw-lines (let ((rl (block-decoration-render-lines blk)))
                               (if (procedure? rl) (rl snap) rl))))
             (when (and (list? raw-lines) (not (null? raw-lines)))
               (validate-block-lines 'display-map-snapshot raw-lines)
               (let* ((tbl (if (eq? (block-decoration-placement blk) 'above)
                               above-tbl
                               below-tbl))
                      (prev (hashv-ref tbl row '())))
                 (hashv-set! tbl row (append prev (list (cons blk raw-lines))))))))))
     blocks)
    (values above-tbl below-tbl)))

;; Stage 1 + 2: Build pre-tab tokens for a single fused logical line.
;; A token is #(kind text b-start b-end meta)
;; where kind is 'buffer | 'inlay | 'fold-placeholder.
(define (collect-inlays-at byte inlays)
  "Consume all leading inlays at BYTE, returning `(values matching-tokens remaining-inlays)'."
  (let loop ((rest inlays) (acc '()))
    (if (and (pair? rest) (= (vector-ref (car rest) 0) byte))
        (let* ((entry (car rest))
               (inl (vector-ref entry 3)))
          (loop (cdr rest)
                (cons (vector 'inlay (inlay-text inl) byte byte inl) acc)))
        (values (reverse acc) rest))))

(define (collect-inlays-at-side byte side inlays)
  "Consume leading inlays at BYTE with SIDE (`'before` or `'after`)."
  (let loop ((rest inlays) (acc '()))
    (if (and (pair? rest)
             (= (vector-ref (car rest) 0) byte)
             (eq? (vector-ref (car rest) 1) side))
        (let* ((entry (car rest))
               (inl (vector-ref entry 3)))
          (loop (cdr rest)
                (cons (vector 'inlay (inlay-text inl) byte byte inl) acc)))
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

(define (build-fused-line-tokens rope cur-row max-row inlays folds)
  "Build raw tokens for the fused logical line starting at CUR-ROW.
Returns `(values start-buf-row end-buf-row line-start-byte line-end-byte tokens next-inlays next-folds)'."
  (let-values (((init-s init-e) (rope-line-byte-range rope cur-row)))
    (let loop ((row cur-row)
               (seg-start init-s)
               (row-end init-e)
               (inls (drop-inlays-before init-s inlays))
               (flds (drop-folds-before init-s folds))
               (acc '()))
      ;; Next interesting event in [seg-start .. row-end]:
      ;; either a fold starting <= row-end, or an inlay <= row-end.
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
                           (cons (vector 'buffer
                                         (rope-slice->string rope seg-start next-inl-byte #:lossy? #t)
                                         seg-start next-inl-byte #f)
                                 acc)
                           acc)))
            (if (and next-fold (= next-inl-byte next-fold-start))
                ;; Only emit 'before inlays right before fold start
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
                           (cons (vector 'buffer
                                         (rope-slice->string rope seg-start fs #:lossy? #t)
                                         seg-start fs #f)
                                 acc)
                           acc))
                 (fold-tok (vector 'fold-placeholder (fold-range-placeholder fr) fs fe fr))
                 (acc2 (cons fold-tok acc1))
                 (rest-flds (cdr flds))
                 (rest-inls (drop-inlays-before fe inls)))
            (if (<= fe row-end)
                ;; Intra-line fold
                (loop row fe row-end rest-inls rest-flds acc2)
                ;; Multi-line fold: jump to the buffer row containing FE and keep fusing!
                (call-with-values
                  (lambda () (rope-byte->point rope fe))
                  (lambda (fe-row _fe-col)
                    (let ((clamped-row (min fe-row max-row)))
                      (let-values (((_ns new-row-end) (rope-line-byte-range rope clamped-row)))
                        (loop clamped-row fe new-row-end rest-inls rest-flds acc2))))))))

         ;; Case C: No more folds or inlays on this line -> emit trailing buffer slice
         (else
          (let* ((acc1 (if (> row-end seg-start)
                           (cons (vector 'buffer
                                         (rope-slice->string rope seg-start row-end #:lossy? #t)
                                         seg-start row-end #f)
                                 acc)
                           acc)))
            (values cur-row row init-s row-end (reverse acc1) inls flds))))))))

;; Stage 3 (TabMap) + Stage 4 (WrapMap) combined cleanly in a single left-to-right pass
;; so tab stops always respect the current display column even after wraps, inlays, and folds!
(define (split-on-first-tab s)
  "Return index of first `#\\tab' in S, or `#f'."
  (let ((len (string-length s)))
    (let loop ((i 0))
      (cond
       ((>= i len) #f)
       ((char=? (string-ref s i) #\tab) i)
       (else (loop (+ i 1)))))))

(define (expand-tabs-in-token tok)
  "Split a raw token containing `#\\tab' into alternating non-tab and `'tab` sub-tokens."
  (let* ((kind (vector-ref tok 0))
         (text (vector-ref tok 1))
         (b0 (vector-ref tok 2))
         (b1 (vector-ref tok 3))
         (meta (vector-ref tok 4)))
    (if (not (split-on-first-tab text))
        (list tok)
        (let loop ((s text) (cur-b b0) (acc '()))
          (let ((idx (split-on-first-tab s)))
            (if (not idx)
                (reverse (if (string-null? s)
                             acc
                             (cons (vector kind s cur-b b1 meta) acc)))
                (let* ((pre (substring s 0 idx))
                       (pre-bytes (if (eq? kind 'buffer)
                                      (string-prefix-utf8-bytes pre idx)
                                      0))
                       (tab-b (if (eq? kind 'buffer) (+ cur-b pre-bytes) b0))
                       (tab-end-b (if (eq? kind 'buffer) (min b1 (+ tab-b 1)) b1))
                       (acc1 (if (> idx 0)
                                 (cons (vector kind pre cur-b tab-b meta) acc)
                                 acc))
                       (tab-tok (vector 'tab-raw "\t" tab-b tab-end-b meta))
                       (rest (substring s (+ idx 1))))
                  (loop rest tab-end-b (cons tab-tok acc1)))))))))

(define (row-has-after-inlay-at? segs target-b)
  (any (lambda (seg)
         (and (eq? (display-segment-kind seg) 'inlay)
              (= (display-segment-buffer-start-byte seg) target-b)
              (eq? (inlay-side (display-segment-meta seg)) 'after)))
       segs))

(define (make-content-row idx is-wrap? buf-row r-start r-end cols segs wraps-after?)
  (let* ((owns-end-inclusive?
          (or (not wraps-after?)
              (row-has-after-inlay-at? segs r-end)))
         (upper-key (+ (* r-end 2) (if owns-end-inclusive? 1 0))))
    (%make-display-row idx
                       (if is-wrap? 'soft-wrap 'buffer-line)
                       buf-row r-start r-end cols segs upper-key)))

(define (tab-and-wrap-line start-buf-row line-start-byte line-end-byte
                           raw-tokens tab-width wrap-width measure-fn start-display-idx)
  "Apply Stage 3 (`TabMap') and Stage 4 (`WrapMap') to a fused logical line.
Returns `(values rows-list next-display-idx max-row-cols)'."
  ;; Flatten any embedded tabs into explicit 'tab-raw tokens
  (let ((tokens (append-map expand-tabs-in-token raw-tokens)))
    (if (null? tokens)
        ;; Empty line
        (let ((row (make-content-row start-display-idx #f start-buf-row
                                     line-start-byte line-end-byte 0 '() #f)))
          (values (list row) (+ start-display-idx 1) 0))
        (let loop ((toks tokens)
                   (d-idx start-display-idx)
                   (is-wrap? #f)
                   (cur-col 0)
                   (cur-segs '())
                   (cur-row-start line-start-byte)
                   (cur-row-end line-start-byte)
                   (rows-acc '())
                   (max-cols 0))
          (if (null? toks)
              ;; Flush final row of this logical line
              (let* ((segs (reverse cur-segs))
                     (final-row (make-content-row d-idx is-wrap? start-buf-row
                                                  cur-row-start line-end-byte
                                                  cur-col segs #f))
                     (mc (max max-cols cur-col)))
                (values (reverse (cons final-row rows-acc)) (+ d-idx 1) mc))
              (let* ((tok (car toks))
                     (raw-kind (vector-ref tok 0))
                     (b0 (vector-ref tok 2))
                     (b1 (vector-ref tok 3))
                     (meta (vector-ref tok 4))
                     (kind (if (eq? raw-kind 'tab-raw) 'tab-spaces raw-kind))
                     (text (if (eq? raw-kind 'tab-raw)
                               (let ((n (- tab-width (modulo cur-col tab-width))))
                                 (make-string n #\space))
                               (vector-ref tok 1)))
                     (tlen (string-length text)))
                (if (= tlen 0)
                    (loop (cdr toks) d-idx is-wrap? cur-col cur-segs
                          cur-row-start (max cur-row-end b1) rows-acc max-cols)
                    (let-values (((fit-n end-col) (measure-fn text cur-col wrap-width)))
                      (cond
                       ;; Fits completely on current display row
                       ((= fit-n tlen)
                        (let ((seg (%make-display-segment kind text b0 b1 cur-col end-col meta)))
                          (loop (cdr toks) d-idx is-wrap? end-col
                                (cons seg cur-segs)
                                cur-row-start (max cur-row-end b1)
                                rows-acc max-cols)))

                       ;; Zero chars fit and we already have content on this row -> wrap row first
                       ((and (= fit-n 0) (> cur-col 0))
                        (let* ((segs (reverse cur-segs))
                               (wrap-byte (max cur-row-end b0))
                               (row (make-content-row d-idx is-wrap? start-buf-row
                                                      cur-row-start wrap-byte
                                                      cur-col segs #t)))
                          (loop toks (+ d-idx 1) #t 0 '()
                                wrap-byte wrap-byte
                                (cons row rows-acc)
                                (max max-cols cur-col))))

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
                                (let ((seg (%make-display-segment kind left-txt b0 b1
                                                                  cur-col take-end-col meta)))
                                  (loop (cdr toks) d-idx is-wrap? take-end-col
                                        (cons seg cur-segs)
                                        cur-row-start (max cur-row-end b1)
                                        rows-acc max-cols))
                                ;; Split token across wrap boundary
                                (let* ((split-b (if (eq? kind 'buffer)
                                                    (min b1 (+ b0 (string-prefix-utf8-bytes left-txt take-n)))
                                                    b1))
                                       (left-seg (%make-display-segment kind left-txt b0 split-b
                                                                        cur-col take-end-col meta))
                                       (segs (reverse (cons left-seg cur-segs)))
                                       (row-end-b (max cur-row-end split-b))
                                       (row (make-content-row d-idx is-wrap? start-buf-row
                                                              cur-row-start row-end-b
                                                              take-end-col segs #t))
                                       (next-tok (if (eq? kind 'buffer)
                                                     (vector 'buffer right-txt split-b b1 meta)
                                                     ;; Continuation of inlay / fold / tab
                                                     (vector kind right-txt b0 b1 meta))))
                                  (loop (cons next-tok (cdr toks))
                                        (+ d-idx 1) #t 0 '()
                                        row-end-b row-end-b
                                        (cons row rows-acc)
                                        (max max-cols take-end-col))))))))))))))))

(define (make-block-rows entries buf-row attach-byte start-idx measure-fn)
  "Emit `'block-line` `<display-row>`s for ENTRIES `(list (block . lines))`."
  (let loop-entries ((es entries) (idx start-idx) (acc '()) (max-c 0))
    (if (null? es)
        (values (reverse acc) idx max-c)
        (let ((blk (caar es))
              (lines (cdar es)))
          (let loop-lines ((ls lines) (i idx) (a acc) (mc max-c))
            (if (null? ls)
                (loop-entries (cdr es) i a mc)
                (let ((txt (car ls)))
                  (let-values (((_n end-col) (measure-fn txt 0 #f)))
                    (let* ((seg (%make-display-segment 'block txt attach-byte attach-byte
                                                       0 end-col blk))
                           (row (%make-display-row i 'block-line buf-row
                                                   attach-byte attach-byte
                                                   end-col (list seg) -1)))
                      (loop-lines (cdr ls) (+ i 1) (cons row a) (max mc end-col)))))))))))

(define (project-display-snapshot buf-snap cfg)
  "Project BUF-SNAP through all 5 stages (Inlay -> Fold -> Tab -> Wrap -> Block)
into an immutable `<display-snapshot>` backed by a `(guixmacs sumtree)`."
  (let* ((rope (buffer-snapshot-rope buf-snap))
         (line-count (rope-line-count rope))
         (max-row (- line-count 1))
         (tab-width (cfg-tab-width cfg))
         (wrap-width (cfg-wrap-width cfg))
         (measure-fn (cfg-measure-fn cfg))
         (merged-folds (resolve-and-merge-folds buf-snap (cfg-folds cfg)))
         (vis-inlays (resolve-visible-inlays buf-snap (cfg-inlays cfg) merged-folds)))
    (let-values (((above-tbl below-tbl)
                  (resolve-visible-blocks buf-snap (cfg-blocks cfg) merged-folds)))
      (let loop ((row 0)
                 (inls vis-inlays)
                 (flds merged-folds)
                 (d-idx 0)
                 (all-rows-rev '())
                 (max-cols 0))
        (if (> row max-row)
            (let* ((rows-vec (list->vector (reverse all-rows-rev)))
                   (tree (sumtree-from-vector %display-row-sumtree-spec rows-vec)))
              (%make-display-snapshot buf-snap (cfg-epoch cfg) tab-width wrap-width
                                      measure-fn tree max-cols))
            (let-values (((start-r end-r line-s line-e toks next-inls next-flds)
                          (build-fused-line-tokens rope row max-row inls flds)))
              ;; Stage 5 (above blocks on start-r)
              (let-values (((above-rows idx1 mc1)
                            (let ((ents (hashv-ref above-tbl start-r '())))
                              (if (null? ents)
                                  (values '() d-idx max-cols)
                                  (make-block-rows ents start-r line-s d-idx measure-fn)))))
                ;; Stage 3 & 4 (Tab + Wrap on fused logical line)
                (let-values (((line-rows idx2 mc2)
                              (tab-and-wrap-line start-r line-s line-e toks
                                                 tab-width wrap-width measure-fn idx1)))
                  ;; Stage 5 (below blocks on end-r)
                  (let-values (((below-rows idx3 mc3)
                                (let ((ents (hashv-ref below-tbl end-r '())))
                                  (if (null? ents)
                                      (values '() idx2 (max mc1 mc2))
                                      (let-values (((br i3 m3)
                                                    (make-block-rows ents end-r line-e idx2 measure-fn)))
                                        (values br i3 (max mc1 mc2 m3)))))))
                    (let* ((acc1 (append (reverse above-rows) all-rows-rev))
                           (acc2 (append (reverse line-rows) acc1))
                           (acc3 (append (reverse below-rows) acc2)))
                      (loop (+ end-r 1) next-inls next-flds idx3 acc3 mc3)))))))))))

(define (display-map-snapshot dmap)
  "Return the current immutable `<display-snapshot>' for DMAP, reusing the cached
snapshot whenever buffer version and display config epoch are unchanged."
  (assert-display-map 'display-map-snapshot dmap)
  (let* ((buf-snap (buffer-snapshot (display-map-buffer dmap)))
         (cfg (atomic-box-ref (%display-map-config-box dmap)))
         (cached (atomic-box-ref (%display-map-cache-box dmap))))
    (if (and cached
             (= (buffer-snapshot-version (display-snapshot-buffer-snapshot cached))
                (buffer-snapshot-version buf-snap))
             (= (%display-snapshot-config-epoch cached)
                (cfg-epoch cfg)))
        cached
        (let ((fresh (project-display-snapshot buf-snap cfg)))
          (atomic-box-set! (%display-map-cache-box dmap) fresh)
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
;;; 6. O(log R) Row Lookup, Viewport Slicing & Bidirectional Coordinate Maps
;;; ============================================================================

(define (display-snapshot-row-at target row-idx)
  "Return the `<display-row>' at 0-based display row ROW-IDX in O(log R)."
  (let* ((dsnap (resolve-snapshot 'display-snapshot-row-at target))
         (total (display-snapshot-row-count dsnap)))
    (assert-exact-int-range 'display-snapshot-row-at "row-idx" row-idx 0 (- total 1))
    (let descend ((node (%sumtree-root (display-snapshot-rows-sumtree dsnap))) (acc 0))
      (let ((h (node-height node))
            (ch (node-children node))
            (sums (node-child-summaries node)))
        (let loop ((i 0) (a acc))
          (let* ((cs (vector-ref sums i))
                 (next-a (+ a (car cs))))
            (if (> next-a row-idx)
                (if (= h 1)
                    (vector-ref ch i)
                    (descend (vector-ref ch i) a))
                (loop (+ i 1) next-a))))))))

(define (display-snapshot-rows target start-row count)
  "Return a list of up to COUNT contiguous `<display-row>'s starting at START-ROW
in O(log R + COUNT)."
  (let* ((dsnap (resolve-snapshot 'display-snapshot-rows target))
         (total (display-snapshot-row-count dsnap)))
    (assert-non-neg-int 'display-snapshot-rows "start-row" start-row)
    (assert-non-neg-int 'display-snapshot-rows "count" count)
    (if (or (= count 0) (>= start-row total))
        '()
        (let* ((end-row (min total (+ start-row count)))
               (acc '()))
          (let walk ((node (%sumtree-root (display-snapshot-rows-sumtree dsnap))) (base 0))
            (let* ((h (node-height node))
                   (ch (node-children node))
                   (sums (node-child-summaries node))
                   (n (vector-length ch)))
              (let loop ((i 0) (pos base))
                (when (and (< i n) (< pos end-row))
                  (let* ((cnt (car (vector-ref sums i)))
                         (next-pos (+ pos cnt)))
                    (when (> next-pos start-row)
                      (if (= h 1)
                          (set! acc (cons (vector-ref ch i) acc))
                          (walk (vector-ref ch i) pos)))
                    (loop (+ i 1) next-pos))))))
          (reverse acc)))))

(define (display-map-lines target start-row count)
  "Alias for `display-snapshot-rows'."
  (display-snapshot-rows target start-row count))

(define (find-content-row-for-byte dsnap target-byte)
  "O(log R) SumTree descent finding the first content `<display-row>' owning TARGET-BYTE."
  (let ((target-key (+ (* target-byte 2) 1))
        (root (%sumtree-root (display-snapshot-rows-sumtree dsnap))))
    (let descend ((node root))
      (let* ((h (node-height node))
             (ch (node-children node))
             (sums (node-child-summaries node))
             (n (vector-length ch)))
        (let loop ((i 0))
          (if (>= i n)
              #f
              (let ((max-k (cdr (vector-ref sums i))))
                (if (>= max-k target-key)
                    (if (= h 1)
                        (vector-ref ch i)
                        (descend (vector-ref ch i)))
                    (loop (+ i 1))))))))))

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
                     (c-idx (string-bytes->char-index text (- target-byte b0)))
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
                            (let ((text (display-segment-text seg)))
                              (call-with-values
                                (lambda () (measure-fn text c0 target-col))
                                (lambda (fit-n _end-c)
                                  (min b1 (+ b0 (string-prefix-utf8-bytes text fit-n))))))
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
