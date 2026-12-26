;;; guixmacs --- Persistent Copy-on-Write SumTree Rope with C11 u128 bitmasks
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs rope)
  #:use-module (srfi srfi-4)
  #:use-module (srfi srfi-9)
  #:use-module (srfi srfi-9 gnu)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:use-module (guixmacs sumtree)
  #:export (;; 10-field associative <text-summary> monoid
            <text-summary>
            make-text-summary
            text-summary?
            %empty-text-summary
            text-summary-bytes
            text-summary-chars
            text-summary-utf16
            text-summary-lines-row
            text-summary-lines-col-bytes
            text-summary-first-line-chars
            text-summary-last-line-chars
            text-summary-last-line-utf16
            text-summary-longest-row
            text-summary-longest-row-chars
            text-summary-flags
            text-summary-add
            text-summary=?
            point-add
            ;; Chunk record (exposed for inspection & testing)
            <chunk>
            chunk?
            chunk-bytes
            chunk-masks
            chunk-summary
            ;; Zero-scan <rope-edit-delta> (isomorphic to TSInputEdit)
            <rope-edit-delta>
            make-rope-edit-delta
            rope-edit-delta?
            rope-edit-delta-start-byte
            rope-edit-delta-old-end-byte
            rope-edit-delta-new-end-byte
            rope-edit-delta-start-point
            rope-edit-delta-old-end-point
            rope-edit-delta-new-end-point
            ;; Persistent <rope>
            <rope>
            rope?
            rope-empty
            rope-empty?
            %rope-sumtree-spec
            rope-sumtree
            bytevector->rope
            string->rope
            rope->bytevector
            rope->bytevector/eol
            rope->string
            rope-read-file
            rope-detect-eol
            rope-normalize-crlf
            rope-equal?
            rope-starts-with?
            rope-ends-with?
            ;; Summary metrics
            rope-summary
            rope-byte-length
            rope-char-length
            rope-utf16-length
            rope-line-count
            rope-longest-line
            rope-has-raw-bytes?
            rope-has-tabs?
            rope-has-non-ascii?
            rope-has-cr?
            rope-valid-char-boundary?
            rope-clip-offset
            rope-floor-char-boundary
            rope-ceil-char-boundary
            ;; Slicing & persistent edits
            rope-concat
            rope-split-byte
            rope-slice
            rope-slice->bytevector
            rope-slice->string
            rope-replace/delta
            rope-replace
            rope-insert
            rope-delete
            ;; O(log N) coordinate conversions, point/line motion & line access
            rope-byte->point
            rope-point->byte
            rope-clip-point
            rope-byte->point-utf16
            rope-point-utf16->byte
            rope-clip-point-utf16
            rope-byte->char
            rope-char->byte
            rope-byte->utf16
            rope-utf16->byte
            rope-byte-ref
            rope-char-after
            rope-char-before
            rope-forward-line
            rope-line-byte-range
            rope-line->string
            ;; Stateful zero-copy chunk & line cursors (R2)
            <rope-chunk-cursor>
            make-rope-chunk-cursor
            rope-chunk-cursor?
            rope-chunk-cursor-copy
            rope-chunk-cursor-at-end?
            rope-chunk-cursor-before-start?
            rope-chunk-cursor-chunk
            rope-chunk-cursor-bytes
            rope-chunk-cursor-chunk-start-byte
            rope-chunk-cursor-local-offset
            rope-chunk-cursor-byte-offset
            rope-chunk-cursor-next-chunk!
            rope-chunk-cursor-prev-chunk!
            rope-chunk-cursor-seek-byte!
            rope-chunk-cursor-seek-forward-byte!
            rope-chunk-cursor-slice->bytevector!
            rope-chunk-cursor-slice->string!
            <rope-line-cursor>
            make-rope-line-cursor
            rope-line-cursor?
            rope-line-cursor-done?
            rope-line-cursor-row
            rope-line-cursor-line-start-byte
            rope-line-cursor-next!
            rope-line-cursor-seek-row!
            rope-line-cursor-seek-forward-row!
            ;; Lazy Tree-sitter chunk index & invariant validation
            rope-chunk-index
            rope-check-invariants!
            ;; Test-only dynamic chunk limit override (T1)
            %test-rope-chunk-max-bytes
            call-with-test-rope-chunk-max-bytes))

;;; --- 10-field associative <text-summary> monoid ---

(define-hot-record-type <text-summary>
  (make-text-summary bytes chars utf16 lines-row lines-col-bytes
                     first-line-chars last-line-chars last-line-utf16
                     longest-row longest-row-chars flags)
  text-summary?
  (bytes text-summary-bytes)
  (chars text-summary-chars)
  (utf16 text-summary-utf16)
  (lines-row text-summary-lines-row)
  (lines-col-bytes text-summary-lines-col-bytes)
  (first-line-chars text-summary-first-line-chars)
  (last-line-chars text-summary-last-line-chars)
  (last-line-utf16 text-summary-last-line-utf16)
  (longest-row text-summary-longest-row)
  (longest-row-chars text-summary-longest-row-chars)
  (flags text-summary-flags))

(set-record-type-printer!
 <text-summary>
 (lambda (s port)
   (format port "#<text-summary ~aB ~aC ~aU16 ~aL+~a>"
           (text-summary-bytes s)
           (text-summary-chars s)
           (text-summary-utf16 s)
           (text-summary-lines-row s)
           (text-summary-lines-col-bytes s))))

(define %empty-text-summary
  (make-text-summary 0 0 0 0 0 0 0 0 0 0 0))

(define (text-summary=? a b)
  (and (= (text-summary-bytes a) (text-summary-bytes b))
       (= (text-summary-chars a) (text-summary-chars b))
       (= (text-summary-utf16 a) (text-summary-utf16 b))
       (= (text-summary-lines-row a) (text-summary-lines-row b))
       (= (text-summary-lines-col-bytes a) (text-summary-lines-col-bytes b))
       (= (text-summary-first-line-chars a) (text-summary-first-line-chars b))
       (= (text-summary-last-line-chars a) (text-summary-last-line-chars b))
       (= (text-summary-last-line-utf16 a) (text-summary-last-line-utf16 b))
       (= (text-summary-longest-row a) (text-summary-longest-row b))
       (= (text-summary-longest-row-chars a) (text-summary-longest-row-chars b))
       (= (text-summary-flags a) (text-summary-flags b))))

(define (text-summary-add a b)
  (let ((a-bytes (text-summary-bytes a))
        (b-bytes (text-summary-bytes b)))
    (cond
     ((= a-bytes 0) b)
     ((= b-bytes 0) a)
     (else
      (let* ((a-row (text-summary-lines-row a))
             (b-row (text-summary-lines-row b))
             (a-col (text-summary-lines-col-bytes a))
             (b-col (text-summary-lines-col-bytes b))
             (a-first (text-summary-first-line-chars a))
             (b-first (text-summary-first-line-chars b))
             (a-last (text-summary-last-line-chars a))
             (b-last (text-summary-last-line-chars b))
             (a-last-u16 (text-summary-last-line-utf16 a))
             (b-last-u16 (text-summary-last-line-utf16 b))
             (best-row (text-summary-longest-row a))
             (best-chars (text-summary-longest-row-chars a))
             (seam-row a-row)
             (seam-chars (+ a-last b-first))
             (b-lrow (+ a-row (text-summary-longest-row b)))
             (b-lchars (text-summary-longest-row-chars b)))
        (when (or (> seam-chars best-chars)
                  (and (= seam-chars best-chars) (< seam-row best-row)))
          (set! best-row seam-row)
          (set! best-chars seam-chars))
        (when (or (> b-lchars best-chars)
                  (and (= b-lchars best-chars) (< b-lrow best-row)))
          (set! best-row b-lrow)
          (set! best-chars b-lchars))
        (make-text-summary
         (+ a-bytes b-bytes)
         (+ (text-summary-chars a) (text-summary-chars b))
         (+ (text-summary-utf16 a) (text-summary-utf16 b))
         (+ a-row b-row)
         (if (= b-row 0) (+ a-col b-col) b-col)
         (if (= a-row 0) (+ a-first b-first) a-first)
         (if (= b-row 0) (+ a-last b-last) b-last)
         (if (= b-row 0) (+ a-last-u16 b-last-u16) b-last-u16)
         best-row
         best-chars
         (logior (text-summary-flags a) (text-summary-flags b))))))))

(define (point-add a b)
  "Associative TSPoint addition on `(row . col-bytes)' pairs."
  (if (= (car b) 0)
      (cons (car a) (+ (cdr a) (cdr b)))
      (cons (+ (car a) (car b)) (cdr b))))

(define (point<=? r1 c1 r2 c2)
  (or (< r1 r2) (and (= r1 r2) (<= c1 c2))))

;;; --- Leaf <chunk> & C11 summary decoding ---

(define-hot-record-type <chunk>
  (%make-chunk bytes masks-box summary)
  chunk?
  (bytes chunk-bytes)
  (masks-box %chunk-masks-box)
  (summary chunk-summary))

(define (chunk-masks ch)
  (let* ((box (%chunk-masks-box ch))
         (m (atomic-box-ref box)))
    (or m
        (let ((built (gm-chunk-build-masks (chunk-bytes ch))))
          (atomic-box-compare-and-swap! box #f built)
          (atomic-box-ref box)))))

(set-record-type-printer!
 <chunk>
 (lambda (c port)
   (format port "#<chunk ~aB>" (bytevector-length (chunk-bytes c)))))

(define (masks-len-for-bytes len)
  (* GM_CHUNK_BLOCK_MASKS_LEN (ash (+ len (- GM_CHUNK_BLOCK_BYTES 1)) -7)))

(define (decode-summary-at bv byte-off)
  (make-text-summary
   (bytevector-u64-native-ref bv byte-off)
   (bytevector-u64-native-ref bv (+ byte-off 8))
   (bytevector-u64-native-ref bv (+ byte-off 16))
   (bytevector-u64-native-ref bv (+ byte-off 24))
   (bytevector-u64-native-ref bv (+ byte-off 32))
   (bytevector-u64-native-ref bv (+ byte-off 40))
   (bytevector-u64-native-ref bv (+ byte-off 48))
   (bytevector-u64-native-ref bv (+ byte-off 56))
   (bytevector-u64-native-ref bv (+ byte-off 64))
   (bytevector-u64-native-ref bv (+ byte-off 72))
   (bytevector-u64-native-ref bv (+ byte-off 80))))

(define (make-chunk-from-bv bv)
  (let ((masks (make-bytevector (masks-len-for-bytes (bytevector-length bv)) 0))
        (sum-bv (make-bytevector 88 0)))
    (gm-chunk-analyze! bv masks sum-bv)
    (%make-chunk bv (make-atomic-box masks) (decode-summary-at sum-bv 0))))

(define %test-rope-chunk-max-bytes (make-parameter #f))

(define (call-with-test-rope-chunk-max-bytes max-bytes thunk)
  "Run THUNK with rope leaf chunks bounded to MAX-BYTES (or `#f' for default 1024).
MAX-BYTES must be `#f' or an even exact integer in `[16, GM_CHUNK_MAX_BYTES]'."
  (when max-bytes
    (unless (and (exact-integer? max-bytes)
                 (even? max-bytes)
                 (>= max-bytes 16)
                 (<= max-bytes GM_CHUNK_MAX_BYTES))
      (raise-assertion-error
       'call-with-test-rope-chunk-max-bytes
       (format #f "max-bytes must be #f or even exact integer in [16, ~a], got ~s"
               GM_CHUNK_MAX_BYTES max-bytes))))
  (parameterize ((%test-rope-chunk-max-bytes max-bytes))
    (thunk)))

(define-inlinable (current-chunk-max-bytes)
  (or (%test-rope-chunk-max-bytes) GM_CHUNK_MAX_BYTES))

(define-inlinable (current-chunk-min-bytes)
  (let ((m (%test-rope-chunk-max-bytes)))
    (if m (- (quotient m 2) 4) GM_CHUNK_MIN_BYTES)))

(define (chunk-slice-from-bv src-bv start count)
  (let* ((res (gm-rope-chunk-bytevector src-bv start count (current-chunk-max-bytes)))
         (chunks-vec (car res))
         (sums-bv (cdr res))
         (k (vector-length chunks-vec))
         (out (make-vector k)))
    (do ((i 0 (+ i 1)))
        ((>= i k) out)
      (vector-set! out i
                   (%make-chunk (vector-ref chunks-vec i)
                                (make-atomic-box #f)
                                (decode-summary-at sums-bv (* i 88)))))))

(define (chunk-starts-with-utf8-cont? chunk)
  (let ((bv (chunk-bytes chunk)))
    (and (> (bytevector-length bv) 0)
         (= (logand (bytevector-u8-ref bv 0) #xC0) #x80))))

(define (chunk-ends-with-raw-lead? chunk)
  (and (logtest (text-summary-flags (chunk-summary chunk)) GM_CHUNK_FLAG_RAW_BYTES)
       (let* ((bv (chunk-bytes chunk))
              (len (bytevector-length bv))
              (tail (gm-utf8-trailing-incomplete bv 0 len)))
         (> tail 0))))

(define (coalesce-chunks left right)
  (let* ((lb (chunk-bytes left))
         (rb (chunk-bytes right))
         (ll (bytevector-length lb))
         (rl (bytevector-length rb))
         (min-b (current-chunk-min-bytes)))
    (if (and (>= ll min-b)
             (>= rl min-b)
             (not (and (chunk-ends-with-raw-lead? left)
                       (chunk-starts-with-utf8-cont? right))))
        #f
        (let* ((tot (+ ll rl))
               (combined (make-bytevector tot 0)))
          (bytevector-copy! lb 0 combined 0 ll)
          (bytevector-copy! rb 0 combined ll rl)
          (let* ((cvec (chunk-slice-from-bv combined 0 tot))
                 (k (vector-length cvec)))
            (and (> k 0) (vector->list cvec)))))))

(define-once %rope-sumtree-spec
  (make-sumtree-spec
   #:empty-summary %empty-text-summary
   #:add-summary text-summary-add
   #:item-summary chunk-summary
   #:coalesce-items coalesce-chunks))

;;; --- Zero-scan <rope-edit-delta> (isomorphic to TSInputEdit) ---

(define-hot-record-type <rope-edit-delta>
  (make-rope-edit-delta start-byte old-end-byte new-end-byte
                        start-point old-end-point new-end-point)
  rope-edit-delta?
  (start-byte rope-edit-delta-start-byte)
  (old-end-byte rope-edit-delta-old-end-byte)
  (new-end-byte rope-edit-delta-new-end-byte)
  (start-point rope-edit-delta-start-point)
  (old-end-point rope-edit-delta-old-end-point)
  (new-end-point rope-edit-delta-new-end-point))

(set-record-type-printer!
 <rope-edit-delta>
 (lambda (d port)
   (format port "#<rope-edit-delta [~a..~a)->~a>"
           (rope-edit-delta-start-byte d)
           (rope-edit-delta-old-end-byte d)
           (rope-edit-delta-new-end-byte d))))

;;; --- Persistent <rope> ---

(define-hot-record-type <rope>
  (%make-rope tree chunk-index-box)
  rope?
  (tree rope-sumtree)
  (chunk-index-box %rope-chunk-index-box))

(set-record-type-printer!
 <rope>
 (lambda (r port)
   (let ((s (rope-summary r)))
     (format port "#<rope ~aB ~aC ~aL>"
             (text-summary-bytes s)
             (text-summary-chars s)
             (+ (text-summary-lines-row s) 1)))))

(define (assert-rope who r)
  (unless (rope? r)
    (raise-assertion-error who (format #f "expected rope, got ~s" r))))

(define-once rope-empty
  (%make-rope (sumtree-empty %rope-sumtree-spec) (make-atomic-box #f)))

(define (wrap-sumtree tree)
  (if (sumtree-empty? tree)
      rope-empty
      (%make-rope tree (make-atomic-box #f))))

(define (rope-empty? r)
  (assert-rope 'rope-empty? r)
  (sumtree-empty? (rope-sumtree r)))

(define (rope-summary r)
  (assert-rope 'rope-summary r)
  (sumtree-summary (rope-sumtree r)))

(define (rope-byte-length r)
  (text-summary-bytes (rope-summary r)))

(define (rope-char-length r)
  (text-summary-chars (rope-summary r)))

(define (rope-utf16-length r)
  (text-summary-utf16 (rope-summary r)))

(define (rope-line-count r)
  (+ (text-summary-lines-row (rope-summary r)) 1))

(define (rope-longest-line r)
  (let ((s (rope-summary r)))
    (values (text-summary-longest-row s)
            (text-summary-longest-row-chars s))))

(define (rope-has-raw-bytes? r)
  (logtest (text-summary-flags (rope-summary r)) GM_CHUNK_FLAG_RAW_BYTES))

(define (rope-has-tabs? r)
  (logtest (text-summary-flags (rope-summary r)) GM_CHUNK_FLAG_TABS))

(define (rope-has-non-ascii? r)
  (logtest (text-summary-flags (rope-summary r)) GM_CHUNK_FLAG_NON_ASCII))

(define (rope-has-cr? r)
  (logtest (text-summary-flags (rope-summary r)) GM_CHUNK_FLAG_CR))

;;; --- Constructors & conversions ---

(define* (bytevector->rope bv #:optional (start 0) (count #f))
  (let ((len (validate-bv-slice 'bytevector->rope bv start count)))
    (if (= len 0)
        rope-empty
        (wrap-sumtree
         (sumtree-from-vector %rope-sumtree-spec
                              (chunk-slice-from-bv bv start len))))))

(define (string->rope str)
  (unless (string? str)
    (raise-assertion-error 'string->rope
                           (format #f "expected string, got ~s" str)))
  (if (= (string-length str) 0)
      rope-empty
      (bytevector->rope (string->utf8 str))))

(define (rope->bytevector r)
  (assert-rope 'rope->bytevector r)
  (let* ((total (rope-byte-length r))
         (out (make-bytevector total 0))
         (off 0))
    (when (> total 0)
      (sumtree-for-each
       (lambda (ch)
         (let* ((bv (chunk-bytes ch))
                (n (bytevector-length bv)))
           (bytevector-copy! bv 0 out off n)
           (set! off (+ off n))))
       (rope-sumtree r)))
    out))

(define* (rope->bytevector/eol r #:optional (eol-style 'lf))
  "Materialize R as a bytevector using EOL-STYLE (`'lf', `'crlf', or `'raw'; INV-R4).
For `'crlf', computes the exact output byte length in O(1) from `<text-summary>'
and expands every `\\n' to `\\r\\n' in a single pass."
  (assert-rope 'rope->bytevector/eol r)
  (unless (memq eol-style '(lf crlf raw))
    (raise-assertion-error 'rope->bytevector/eol
                           (format #f "eol-style must be 'lf, 'crlf, or 'raw, got ~s"
                                   eol-style)))
  (let ((s (rope-summary r)))
    (if (or (not (eq? eol-style 'crlf))
            (= (text-summary-lines-row s) 0))
        (rope->bytevector r)
        (let ((out (make-bytevector (+ (text-summary-bytes s)
                                       (text-summary-lines-row s))
                                    0))
              (off 0))
          (sumtree-for-each
           (lambda (ch)
             (set! off (gm-bv-copy-lf->crlf! (chunk-bytes ch) out off)))
           (rope-sumtree r))
          out))))

(define (rope-detect-eol r)
  "Classify line-ending style of R as `'lf', `'crlf', `'mixed', or `'raw' (INV-R4).
Runs in O(1) when R has raw bytes or contains no CR (`GM_CHUNK_FLAG_CR'); otherwise
streams chunks with early exit on the first mixed line ending."
  (assert-rope 'rope-detect-eol r)
  (cond
   ((rope-has-raw-bytes? r) 'raw)
   ((not (rope-has-cr? r)) 'lf)
   (else
    (let ((cc (make-rope-chunk-cursor r)))
      (let loop ((prev-cr? #f) (saw-crlf? #f))
        (if (rope-chunk-cursor-at-end? cc)
            (if (or prev-cr? (not saw-crlf?)) 'mixed 'crlf)
            (let ((st (gm-chunk-scan-eol (rope-chunk-cursor-bytes cc) prev-cr?)))
              (if (logtest st 1)
                  'mixed
                  (begin
                    (rope-chunk-cursor-next-chunk! cc)
                    (loop (logtest st 4)
                          (or saw-crlf? (logtest st 2))))))))))))

(define (rope-normalize-crlf r)
  "Return a `<rope>' with every CRLF (`\\r\\n') pair stripped to LF (`\\n'),
preserving standalone `\\r' bytes and chunk-seam CRLF pairs (INV-R4).
Returns R itself (`eq?') in O(1) when R contains no CR or has zero CRLF pairs."
  (assert-rope 'rope-normalize-crlf r)
  (if (not (rope-has-cr? r))
      r
      (let* ((tree (rope-sumtree r))
             (n (sumtree-item-count tree))
             (cvec (make-vector n #f))
             (idx 0))
        (sumtree-for-each
         (lambda (ch)
           (vector-set! cvec idx (chunk-bytes ch))
           (set! idx (+ idx 1)))
         tree)
        (let ((stripped (gm-chunks-strip-crlf cvec)))
          (if stripped
              (bytevector->rope stripped)
              r)))))

(define* (rope->string r #:key (lossy? #t))
  (assert-rope 'rope->string r)
  (let ((bv (rope->bytevector r)))
    (if lossy?
        (utf8->string-lossy bv)
        (utf8->string-strict bv))))

(define %rope-read-file-hard-max-bytes (* 512 1024 1024))

(define* (rope-read-file path #:key (max-bytes (* 256 1024 1024)))
  (assert-exact-int-range 'rope-read-file "max-bytes"
                          max-bytes 0 %rope-read-file-hard-max-bytes)
  (let ((path-bv
         (cond
          ((os-path? path)
           (let ((bv (%os-path-bytes path)))
             (when (= (bytevector-length bv) 0)
               (raise-assertion-error 'rope-read-file "path must not be empty"))
             bv))
          ((string? path)
           (assert-nul-free-string 'rope-read-file "path" path)
           (when (= (string-length path) 0)
             (raise-assertion-error 'rope-read-file "path must not be empty"))
           (string->utf8 path))
          (else
           (raise-assertion-error 'rope-read-file
                                  (format #f "expected os-path or string, got ~s" path))))))
    (let ((res (gm-read-regular-file-bounded path-bv max-bytes)))
      (if (bytevector? res)
          (ok (bytevector->rope res))
          (let ((code (- res)))
            (err (make-kernel-error 'rope-read-file code (gm-errno->string code))))))))

;;; --- Stateful <rope-chunk-cursor> & Zero-Copy Streaming Comparisons (R2) ---

(define-hot-record-type <rope-chunk-cursor>
  (%make-rope-chunk-cursor rope sc total-bytes local-off)
  rope-chunk-cursor?
  (rope        %rcc-rope)
  (sc          %rcc-sc)
  (total-bytes %rcc-total-bytes)
  (local-off   %rcc-local-off %set-rcc-local-off!))

(define (assert-rope-chunk-cursor who cc)
  (unless (rope-chunk-cursor? cc)
    (raise-assertion-error who (format #f "expected rope-chunk-cursor, got ~s" cc))))

(define (rope-chunk-cursor-byte-offset cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-byte-offset cc)
  (let ((sc (%rcc-sc cc)))
    (cond
     ((sumtree-cursor-valid? sc)
      (+ (sumtree-cursor-prefix sc) (%rcc-local-off cc)))
     ((sumtree-cursor-before-start? sc) 0)
     (else (%rcc-total-bytes cc)))))

(set-record-type-printer!
 <rope-chunk-cursor>
 (lambda (cc port)
   (format port "#<rope-chunk-cursor ~a/~a>"
           (rope-chunk-cursor-byte-offset cc)
           (%rcc-total-bytes cc))))

(define (rope-chunk-cursor-seek-byte! cc byte-off)
  "Seek chunk cursor CC from the root in O(log N) to BYTE-OFF in `[0, len]'.
Returns the current `<chunk>', or `#f' when positioned at EOF (`byte-off = len')."
  (assert-rope-chunk-cursor 'rope-chunk-cursor-seek-byte! cc)
  (let ((total (%rcc-total-bytes cc))
        (sc (%rcc-sc cc)))
    (assert-exact-int-range 'rope-chunk-cursor-seek-byte! "byte-offset" byte-off 0 total)
    (cond
     ((= byte-off total)
      (sumtree-cursor-reset! sc 'end)
      (%set-rcc-local-off! cc 0)
      #f)
     ((= byte-off 0)
      (let ((ch (sumtree-cursor-reset! sc 'start)))
        (%set-rcc-local-off! cc 0)
        ch))
     (else
      (let ((ch (sumtree-cursor-seek! sc (lambda (end-b) (> end-b byte-off)))))
        (%set-rcc-local-off! cc (- byte-off (sumtree-cursor-prefix sc)))
        ch)))))

(define (rope-chunk-cursor-seek-forward-byte! cc byte-off)
  "Monotonically seek chunk cursor CC forward in O(log distance) to BYTE-OFF
(>= current byte offset). Returns the current `<chunk>', or `#f' at EOF."
  (assert-rope-chunk-cursor 'rope-chunk-cursor-seek-forward-byte! cc)
  (let ((total (%rcc-total-bytes cc))
        (cur (rope-chunk-cursor-byte-offset cc))
        (sc (%rcc-sc cc)))
    (assert-exact-int-range 'rope-chunk-cursor-seek-forward-byte! "byte-offset" byte-off 0 total)
    (when (< byte-off cur)
      (raise-assertion-error
       'rope-chunk-cursor-seek-forward-byte!
       (format #f "target byte-offset ~a precedes current cursor offset ~a" byte-off cur)))
    (if (= byte-off total)
        (begin
          (sumtree-cursor-reset! sc 'end)
          (%set-rcc-local-off! cc 0)
          #f)
        (let ((ch (sumtree-cursor-seek-forward! sc (lambda (end-b) (> end-b byte-off)))))
          (%set-rcc-local-off! cc (- byte-off (sumtree-cursor-prefix sc)))
          ch))))

(define* (make-rope-chunk-cursor r #:optional (byte-off 0))
  "Create a stateful `<rope-chunk-cursor>' over immutable rope R positioned at
BYTE-OFF (default 0) in `[0, rope-byte-length]'."
  (assert-rope 'make-rope-chunk-cursor r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'make-rope-chunk-cursor "byte-offset" byte-off 0 total)
    (let* ((at (if (= byte-off total) 'end 'start))
           (sc (make-sumtree-cursor (rope-sumtree r)
                                    #:at at
                                    #:empty-acc 0
                                    #:add-acc (lambda (b cs)
                                                (+ b (text-summary-bytes cs)))))
           (cc (%make-rope-chunk-cursor r sc total 0)))
      (when (and (> byte-off 0) (< byte-off total))
        (rope-chunk-cursor-seek-byte! cc byte-off))
      cc)))

(define (rope-chunk-cursor-copy cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-copy cc)
  (%make-rope-chunk-cursor (%rcc-rope cc)
                           (sumtree-cursor-copy (%rcc-sc cc))
                           (%rcc-total-bytes cc)
                           (%rcc-local-off cc)))

(define (rope-chunk-cursor-at-end? cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-at-end? cc)
  (sumtree-cursor-at-end? (%rcc-sc cc)))

(define (rope-chunk-cursor-before-start? cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-before-start? cc)
  (sumtree-cursor-before-start? (%rcc-sc cc)))

(define (rope-chunk-cursor-chunk cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-chunk cc)
  (sumtree-cursor-item (%rcc-sc cc)))

(define (rope-chunk-cursor-bytes cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-bytes cc)
  (let ((ch (sumtree-cursor-item (%rcc-sc cc))))
    (and ch (chunk-bytes ch))))

(define (rope-chunk-cursor-chunk-start-byte cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-chunk-start-byte cc)
  (sumtree-cursor-prefix (%rcc-sc cc)))

(define (rope-chunk-cursor-local-offset cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-local-offset cc)
  (%rcc-local-off cc))

(define (rope-chunk-cursor-next-chunk! cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-next-chunk! cc)
  (%set-rcc-local-off! cc 0)
  (sumtree-cursor-next! (%rcc-sc cc)))

(define (rope-chunk-cursor-prev-chunk! cc)
  (assert-rope-chunk-cursor 'rope-chunk-cursor-prev-chunk! cc)
  (%set-rcc-local-off! cc 0)
  (sumtree-cursor-prev! (%rcc-sc cc)))

(define (cursor-position-at-byte! cc byte-off)
  (if (>= byte-off (rope-chunk-cursor-byte-offset cc))
      (rope-chunk-cursor-seek-forward-byte! cc byte-off)
      (rope-chunk-cursor-seek-byte! cc byte-off)))

(define (cursor-advance-after-take! cc end-byte next-local clen)
  (cond
   ((= end-byte (%rcc-total-bytes cc))
    (sumtree-cursor-reset! (%rcc-sc cc) 'end)
    (%set-rcc-local-off! cc 0))
   ((= next-local clen)
    (rope-chunk-cursor-next-chunk! cc))
   (else
    (%set-rcc-local-off! cc next-local))))

(define (rope-chunk-cursor-slice->bytevector! cc start-byte end-byte)
  "Copy `[START-BYTE, END-BYTE)' from CC's rope into a fresh bytevector,
advancing CC to END-BYTE (O(1) in-chunk, O(log distance) forward)."
  (assert-rope-chunk-cursor 'rope-chunk-cursor-slice->bytevector! cc)
  (let ((total (%rcc-total-bytes cc)))
    (assert-exact-int-range 'rope-chunk-cursor-slice->bytevector! "start-byte" start-byte 0 total)
    (assert-exact-int-range 'rope-chunk-cursor-slice->bytevector! "end-byte" end-byte start-byte total)
    (cursor-position-at-byte! cc start-byte)
    (let ((len (- end-byte start-byte)))
      (if (= len 0)
          (make-bytevector 0)
          (let ((out (make-bytevector len 0)))
            (let loop ((rem len)
                       (dst-off 0)
                       (cbv (rope-chunk-cursor-bytes cc))
                       (off (rope-chunk-cursor-local-offset cc)))
              (let* ((clen (bytevector-length cbv))
                     (avail (- clen off))
                     (take (min rem avail)))
                (bytevector-copy! cbv off out dst-off take)
                (let ((next-rem (- rem take)))
                  (if (= next-rem 0)
                      (begin
                        (cursor-advance-after-take! cc end-byte (+ off take) clen)
                        out)
                      (let ((nch (rope-chunk-cursor-next-chunk! cc)))
                        (loop next-rem (+ dst-off take) (chunk-bytes nch) 0)))))))))))

(define* (rope-chunk-cursor-slice->string! cc start-byte end-byte #:key (lossy? #t))
  "Decode `[START-BYTE, END-BYTE)' from CC's rope, advancing CC to END-BYTE.
Decodes directly from the chunk bytevector with zero intermediate bytevector
copy when the slice lies within a single chunk."
  (assert-rope-chunk-cursor 'rope-chunk-cursor-slice->string! cc)
  (let ((total (%rcc-total-bytes cc)))
    (assert-exact-int-range 'rope-chunk-cursor-slice->string! "start-byte" start-byte 0 total)
    (assert-exact-int-range 'rope-chunk-cursor-slice->string! "end-byte" end-byte start-byte total)
    (cursor-position-at-byte! cc start-byte)
    (let ((len (- end-byte start-byte)))
      (if (= len 0)
          (if lossy? "" (ok ""))
          (let* ((cbv (rope-chunk-cursor-bytes cc))
                 (off (rope-chunk-cursor-local-offset cc))
                 (clen (bytevector-length cbv)))
            (if (<= (+ off len) clen)
                (begin
                  (cursor-advance-after-take! cc end-byte (+ off len) clen)
                  (if lossy?
                      (utf8->string-lossy cbv off len)
                      (utf8->string-strict cbv off len)))
                (let ((bv (rope-chunk-cursor-slice->bytevector! cc start-byte end-byte)))
                  (if lossy?
                      (utf8->string-lossy bv)
                      (utf8->string-strict bv)))))))))

(define (bv-range=? bv1 off1 bv2 off2 len)
  (cond
   ((= len 0) #t)
   ((and (= off1 off2) (eq? bv1 bv2)) #t)
   ((and (= off1 0) (= off2 0)
         (= len (bytevector-length bv1))
         (= len (bytevector-length bv2)))
    (bytevector=? bv1 bv2))
   (else
    (let ((end1 (+ off1 len)))
      (let loop8 ((i1 off1) (i2 off2))
        (if (<= (+ i1 8) end1)
            (if (= (bytevector-u64-ref bv1 i1 (endianness little))
                   (bytevector-u64-ref bv2 i2 (endianness little)))
                (loop8 (+ i1 8) (+ i2 8))
                #f)
            (let loop1 ((j1 i1) (j2 i2))
              (cond
               ((>= j1 end1) #t)
               ((= (bytevector-u8-ref bv1 j1) (bytevector-u8-ref bv2 j2))
                (loop1 (+ j1 1) (+ j2 1)))
               (else #f)))))))))

(define (rope-range-matches-rope? r1 start1 r2 start2 len)
  (cond
   ((= len 0) #t)
   ((and (eq? r1 r2) (= start1 start2)) #t)
   (else
    (let ((c1 (make-rope-chunk-cursor r1 start1))
          (c2 (make-rope-chunk-cursor r2 start2)))
      (let loop ((rem len)
                 (bv1 (rope-chunk-cursor-bytes c1))
                 (o1 (rope-chunk-cursor-local-offset c1))
                 (bv2 (rope-chunk-cursor-bytes c2))
                 (o2 (rope-chunk-cursor-local-offset c2)))
        (if (= rem 0)
            #t
            (let* ((l1 (bytevector-length bv1))
                   (l2 (bytevector-length bv2))
                   (step (min rem (min (- l1 o1) (- l2 o2)))))
              (if (not (bv-range=? bv1 o1 bv2 o2 step))
                  #f
                  (let ((next-rem (- rem step)))
                    (if (= next-rem 0)
                        #t
                        (let* ((no1 (+ o1 step))
                               (no2 (+ o2 step))
                               (nbv1 (if (= no1 l1)
                                         (chunk-bytes (rope-chunk-cursor-next-chunk! c1))
                                         bv1))
                               (fo1 (if (= no1 l1) 0 no1))
                               (nbv2 (if (= no2 l2)
                                         (chunk-bytes (rope-chunk-cursor-next-chunk! c2))
                                         bv2))
                               (fo2 (if (= no2 l2) 0 no2)))
                          (loop next-rem nbv1 fo1 nbv2 fo2))))))))))))

(define (rope-range-matches-bv? r start bv)
  (let ((len (bytevector-length bv)))
    (if (= len 0)
        #t
        (let ((c (make-rope-chunk-cursor r start)))
          (let loop ((rem len)
                     (rbv (rope-chunk-cursor-bytes c))
                     (ro (rope-chunk-cursor-local-offset c))
                     (bo 0))
            (if (= rem 0)
                #t
                (let* ((rl (bytevector-length rbv))
                       (step (min rem (- rl ro))))
                  (if (not (bv-range=? rbv ro bv bo step))
                      #f
                      (let ((next-rem (- rem step)))
                        (if (= next-rem 0)
                            #t
                            (let ((nch (rope-chunk-cursor-next-chunk! c)))
                              (loop next-rem (chunk-bytes nch) 0 (+ bo step)))))))))))))

(define (rope-equal? a b)
  (assert-rope 'rope-equal? a)
  (assert-rope 'rope-equal? b)
  (or (eq? a b)
      (let ((len (rope-byte-length a)))
        (and (= len (rope-byte-length b))
             (text-summary=? (rope-summary a) (rope-summary b))
             (rope-range-matches-rope? a 0 b 0 len)))))

(define (rope-starts-with? r prefix)
  "Return `#t' iff rope R begins with the exact bytes of PREFIX (string,
bytevector, or `<rope>') without materializing R."
  (assert-rope 'rope-starts-with? r)
  (let ((total (rope-byte-length r)))
    (cond
     ((rope? prefix)
      (let ((plen (rope-byte-length prefix)))
        (and (<= plen total)
             (rope-range-matches-rope? r 0 prefix 0 plen))))
     ((bytevector? prefix)
      (let ((plen (bytevector-length prefix)))
        (and (<= plen total)
             (rope-range-matches-bv? r 0 prefix))))
     ((string? prefix)
      (and (<= (string-length prefix) total)
           (let* ((bv (string->utf8 prefix))
                  (plen (bytevector-length bv)))
             (and (<= plen total)
                  (rope-range-matches-bv? r 0 bv)))))
     (else
      (raise-assertion-error
       'rope-starts-with?
       (format #f "expected string, bytevector, or rope prefix, got ~s" prefix))))))

(define (rope-ends-with? r suffix)
  "Return `#t' iff rope R ends with the exact bytes of SUFFIX (string,
bytevector, or `<rope>') without materializing R."
  (assert-rope 'rope-ends-with? r)
  (let ((total (rope-byte-length r)))
    (cond
     ((rope? suffix)
      (let ((slen (rope-byte-length suffix)))
        (and (<= slen total)
             (rope-range-matches-rope? r (- total slen) suffix 0 slen))))
     ((bytevector? suffix)
      (let ((slen (bytevector-length suffix)))
        (and (<= slen total)
             (rope-range-matches-bv? r (- total slen) suffix))))
     ((string? suffix)
      (and (<= (string-length suffix) total)
           (let* ((bv (string->utf8 suffix))
                  (slen (bytevector-length bv)))
             (and (<= slen total)
                  (rope-range-matches-bv? r (- total slen) bv)))))
     (else
      (raise-assertion-error
       'rope-ends-with?
       (format #f "expected string, bytevector, or rope suffix, got ~s" suffix))))))

;;; --- Zero-allocation unboxed-fixnum boundary check & coordinate lookups ---

(define (rope-valid-char-boundary? r byte-off)
  (assert-rope 'rope-valid-char-boundary? r)
  (let ((total (rope-byte-length r)))
    (cond
     ((not (exact-nonneg-int? byte-off)) #f)
     ((> byte-off total) #f)
     ((or (= byte-off 0) (= byte-off total)) #t)
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0))
        #:child (cs)
        #:let ((nb (+ ab (text-summary-bytes cs))))
        #:hit? (> nb byte-off)
        #:advance (nb)
        #:leaf (leaf-ch)
        (gm-chunk-char-boundary? (chunk-masks leaf-ch)
                                 (- byte-off ab)
                                 (bytevector-length (chunk-bytes leaf-ch))))))))

(define (rope-bias->dir who bias)
  (cond
   ((eq? bias 'left) 0)
   ((eq? bias 'right) 1)
   (else
    (raise-assertion-error who (format #f "bias must be 'left or 'right, got ~s" bias)))))

(define* (rope-clip-offset r byte-off #:optional (bias 'left))
  "Clip non-negative BYTE-OFF to `[0, rope-byte-length]' and snap mid-codepoint
offsets to the nearest valid UTF-8 boundary in direction BIAS (`'left' = floor,
`'right' = ceil) in a single O(log N) descent (H4)."
  (assert-rope 'rope-clip-offset r)
  (unless (exact-nonneg-int? byte-off)
    (raise-assertion-error 'rope-clip-offset
                           (format #f "byte-offset must be non-negative exact integer, got ~s"
                                   byte-off)))
  (let ((dir (rope-bias->dir 'rope-clip-offset bias))
        (total (rope-byte-length r)))
    (cond
     ((= byte-off 0) 0)
     ((>= byte-off total) total)
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0))
        #:child (cs)
        #:let ((nb (+ ab (text-summary-bytes cs))))
        #:hit? (> nb byte-off)
        #:advance (nb)
        #:leaf (leaf-ch)
        (let ((rel (- byte-off ab)))
          (if (= rel 0)
              byte-off
              (+ ab (gm-chunk-clip-offset
                     (chunk-masks leaf-ch)
                     rel
                     (bytevector-length (chunk-bytes leaf-ch))
                     dir)))))))))

(define (rope-floor-char-boundary r byte-off)
  "Clip BYTE-OFF to the largest valid UTF-8 boundary <= min(BYTE-OFF, len) (H4)."
  (rope-clip-offset r byte-off 'left))

(define (rope-ceil-char-boundary r byte-off)
  "Clip BYTE-OFF to the smallest valid UTF-8 boundary >= min(BYTE-OFF, len) (H4)."
  (rope-clip-offset r byte-off 'right))

(define (assert-rope-byte-boundary who r byte-off)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range who "byte-offset" byte-off 0 total)
    (unless (rope-valid-char-boundary? r byte-off)
      (raise-assertion-error
       who
       (format #f "byte offset ~a splits a multi-byte UTF-8 codepoint" byte-off)))))

(define (rope-concat a b)
  (assert-rope 'rope-concat a)
  (assert-rope 'rope-concat b)
  (cond
   ((rope-empty? a) b)
   ((rope-empty? b) a)
   (else
    (wrap-sumtree (sumtree-concat (rope-sumtree a) (rope-sumtree b))))))

(define (%rope-split-byte-unchecked r byte-off)
  (let ((total (rope-byte-length r)))
    (cond
     ((= byte-off 0) (values rope-empty r))
     ((= byte-off total) (values r rope-empty))
     (else
      (call-with-values
        (lambda ()
          (sumtree-split-at
           (rope-sumtree r)
           (lambda (s) (> (text-summary-bytes s) byte-off))
           (lambda (ch prefix)
             (let* ((rel (- byte-off (text-summary-bytes prefix)))
                    (bv (chunk-bytes ch))
                    (clen (bytevector-length bv)))
               (cond
                ((= rel 0) (values #f ch))
                ((= rel clen) (values ch #f))
                (else
                 (let ((lb (make-bytevector rel 0))
                       (rb (make-bytevector (- clen rel) 0)))
                   (bytevector-copy! bv 0 lb 0 rel)
                   (bytevector-copy! bv rel rb 0 (- clen rel))
                   (values (make-chunk-from-bv lb)
                           (make-chunk-from-bv rb)))))))))
        (lambda (lt rt)
          (values (wrap-sumtree lt) (wrap-sumtree rt))))))))

(define (rope-split-byte r byte-off)
  (assert-rope 'rope-split-byte r)
  (assert-rope-byte-boundary 'rope-split-byte r byte-off)
  (%rope-split-byte-unchecked r byte-off))

(define (rope-slice r start-byte end-byte)
  (assert-rope 'rope-slice r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-slice "start-byte" start-byte 0 total)
    (assert-exact-int-range 'rope-slice "end-byte" end-byte start-byte total)
    (assert-rope-byte-boundary 'rope-slice r start-byte)
    (unless (= start-byte end-byte)
      (assert-rope-byte-boundary 'rope-slice r end-byte))
    (cond
     ((= start-byte end-byte) rope-empty)
     ((and (= start-byte 0) (= end-byte total)) r)
     (else
      (call-with-values (lambda () (%rope-split-byte-unchecked r start-byte))
        (lambda (_left rest)
          (call-with-values (lambda () (%rope-split-byte-unchecked rest (- end-byte start-byte)))
            (lambda (mid _right) mid))))))))

(define (rope-slice->bytevector r start-byte end-byte)
  (assert-rope 'rope-slice->bytevector r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-slice->bytevector "start-byte" start-byte 0 total)
    (assert-exact-int-range 'rope-slice->bytevector "end-byte" end-byte start-byte total)
    (let ((len (- end-byte start-byte)))
      (if (= len 0)
          (make-bytevector 0)
          (let ((out (make-bytevector len 0))
                (dst-off 0))
            (sumtree-walk-range (rope-sumtree r)
              ((ab 0))
              #:while (< ab end-byte)
              #:child (cs)
              #:let ((nb (+ ab (text-summary-bytes cs))))
              #:visit? (> nb start-byte)
              #:advance (nb)
              #:leaf (ch)
              (let* ((bv (chunk-bytes ch))
                     (c-len (bytevector-length bv))
                     (c-end (+ ab c-len))
                     (lo (max start-byte ab))
                     (hi (min end-byte c-end))
                     (take (- hi lo)))
                (when (> take 0)
                  (bytevector-copy! bv (- lo ab) out dst-off take)
                  (set! dst-off (+ dst-off take)))))
            out)))))

(define* (rope-slice->string r start-byte end-byte #:key (lossy? #t))
  (assert-rope 'rope-slice->string r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-slice->string "start-byte" start-byte 0 total)
    (assert-exact-int-range 'rope-slice->string "end-byte" end-byte start-byte total)
    (if (= start-byte end-byte)
        (if lossy? "" (ok ""))
        (sumtree-descend (rope-sumtree r)
          ((ab 0))
          #:child (cs)
          #:let ((nb (+ ab (text-summary-bytes cs))))
          #:hit? (> nb start-byte)
          #:advance (nb)
          #:leaf (leaf-ch)
          (if (<= end-byte nb)
              (let ((bv (chunk-bytes leaf-ch))
                    (rel (- start-byte ab))
                    (len (- end-byte start-byte)))
                (if lossy?
                    (utf8->string-lossy bv rel len)
                    (utf8->string-strict bv rel len)))
              (let ((bv (rope-slice->bytevector r start-byte end-byte)))
                (if lossy?
                    (utf8->string-lossy bv)
                    (utf8->string-strict bv))))))))

;;; --- Packed fixnum unpacking for chunk mask queries (P5) ---

(define (unpack-hi11 v) (ash v -11))
(define (unpack-lo11 v) (logand v #x7FF))

;;; --- Fast single-pass path-copy point edit + general split/concat fallback ---

(define (bv-point-extent bv)
  ;; Fast pure-fixnum newline scan for small inserted bytevectors (<= 1024 B).
  (let ((len (bytevector-length bv)))
    (let loop ((i 0) (row 0) (last-nl -1))
      (if (>= i len)
          (cons row (if (= row 0) len (- len (+ last-nl 1))))
          (if (= (bytevector-u8-ref bv i) 10)
              (loop (+ i 1) (+ row 1) i)
              (loop (+ i 1) row last-nl))))))

(define %u32-max #xFFFFFFFF)
(define %max-chunk-index-splice-depth 16)

(define (chunk-index-recipe? x)
  (and (vector? x)
       (= (vector-length x) 5)
       (eq? (vector-ref x 0) 'splice)))

(define (extend-chunk-index-recipe parent-state del-start del-end mid-bvs)
  (cond
   ((not parent-state) #f)
   ((pair? parent-state)
    (vector 'splice 1 (car parent-state) (cdr parent-state)
            (list (vector del-start del-end mid-bvs))))
   ((and (chunk-index-recipe? parent-state)
         (< (vector-ref parent-state 1) %max-chunk-index-splice-depth))
    (vector 'splice
            (+ (vector-ref parent-state 1) 1)
            (vector-ref parent-state 2)
            (vector-ref parent-state 3)
            (cons (vector del-start del-end mid-bvs)
                  (vector-ref parent-state 4))))
   (else #f)))

(define (materialize-chunk-index-recipe recipe)
  (let loop ((ops (reverse (vector-ref recipe 4)))
             (cur (cons (vector-ref recipe 2) (vector-ref recipe 3))))
    (cond
     ((not cur) #f)
     ((null? ops) cur)
     (else
      (let ((op (car ops)))
        (loop (cdr ops)
              (gm-chunk-index-splice (car cur) (cdr cur)
                                     (vector-ref op 0)
                                     (vector-ref op 1)
                                     (vector-ref op 2))))))))

(define (derive-general-splice-recipe parent-idx r new-rope
                                      start-byte old-end-byte new-end-byte)
  ;; Derive a lazy 'splice recipe for the general split/concat edit path when
  ;; parent R already has a materialized (chunks . ends) index. Verifies exact
  ;; eq? anchor bytevectors on both untouched boundaries before trusting reuse.
  (let* ((old-chunks (car parent-idx))
         (old-ends (cdr parent-idx))
         (m (vector-length old-chunks))
         (old-total (rope-byte-length r))
         (new-total (rope-byte-length new-rope))
         (n (sumtree-item-count (rope-sumtree new-rope))))
    (and (> m 0)
         (> n 0)
         (<= new-total %u32-max)
         (= (u32vector-length old-ends) m)
         (= (u32vector-ref old-ends (- m 1)) old-total)
         (let* ((max-b (current-chunk-max-bytes))
                (lo-target (max 0 (- start-byte (* 2 max-b))))
                (i0 (let bsearch-lo ((lo 0) (hi (- m 1)))
                      (if (= lo hi)
                          lo
                          (let ((mid (quotient (+ lo hi) 2)))
                            (if (> (u32vector-ref old-ends mid) lo-target)
                                (bsearch-lo lo mid)
                                (bsearch-lo (+ mid 1) hi))))))
                (hi-target (min old-total (+ old-end-byte (* 2 max-b))))
                (i1 (let bsearch-hi ((lo i0) (hi (- m 1)))
                      (if (= lo hi)
                          lo
                          (let ((mid (quotient (+ lo hi) 2)))
                            (if (>= (u32vector-ref old-ends mid) hi-target)
                                (bsearch-hi lo mid)
                                (bsearch-hi (+ mid 1) hi))))))
                (prefix-end (if (> i0 0) (u32vector-ref old-ends (- i0 1)) 0))
                (left-anchor (and (> i0 0) (vector-ref old-chunks (- i0 1))))
                (has-right? (< (+ i1 1) m))
                (delta-bytes (- new-end-byte old-end-byte))
                (new-suf-start (+ (u32vector-ref old-ends i1) delta-bytes))
                (right-anchor (and has-right? (vector-ref old-chunks (+ i1 1))))
                (range-lo (if (> i0 0) (- prefix-end 1) 0))
                (range-hi (if has-right? (+ new-suf-start 1) new-total))
                (expected-mid-bytes (- (if has-right? new-suf-start new-total)
                                       prefix-end))
                (left-ok? (= i0 0))
                (right-ok? (not has-right?))
                (mid-rev '())
                (mid-cnt 0)
                (mid-bytes 0))
           (sumtree-for-each-range
            (lambda (ch prefix-sum)
              (let* ((bv (chunk-bytes ch))
                     (blen (bytevector-length bv))
                     (c-start (text-summary-bytes prefix-sum))
                     (c-end (+ c-start blen)))
                (cond
                 ((and (> i0 0) (= c-end prefix-end))
                  (when (eq? bv left-anchor)
                    (set! left-ok? #t)))
                 ((and has-right? (= c-start new-suf-start))
                  (when (eq? bv right-anchor)
                    (set! right-ok? #t)))
                 ((and (>= c-start prefix-end)
                       (or (not has-right?) (<= c-end new-suf-start)))
                  (set! mid-rev (cons bv mid-rev))
                  (set! mid-cnt (+ mid-cnt 1))
                  (set! mid-bytes (+ mid-bytes blen))))))
            (rope-sumtree new-rope)
            (lambda (s) (> (text-summary-bytes s) range-lo))
            (lambda (s) (>= (text-summary-bytes s) range-hi)))
           (and left-ok?
                right-ok?
                (= mid-bytes expected-mid-bytes)
                (= (+ i0 mid-cnt (- m (+ i1 1))) n)
                (extend-chunk-index-recipe parent-idx i0 (+ i1 1)
                                           (list->vector (reverse mid-rev))))))))

(define (rope-replace/delta r start-byte old-end-byte replacement)
  "Replace byte range [START-BYTE, OLD-END-BYTE) of R with REPLACEMENT (rope,
string, or bytevector). Returns `(values new-rope delta)' in O(log N) with zero
rescanning. Short-circuits no-op edits (`START-BYTE == OLD-END-BYTE' with empty
replacement) by returning R itself (`eq?') after validating bounds and UTF-8
character boundary (H2)."
  (assert-rope 'rope-replace/delta r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-replace/delta "start-byte" start-byte 0 total)
    (assert-exact-int-range 'rope-replace/delta "old-end-byte" old-end-byte start-byte total)
    (let ((rep-empty?
           (cond
            ((string? replacement) (= (string-length replacement) 0))
            ((bytevector? replacement) (= (bytevector-length replacement) 0))
            ((rope? replacement) (rope-empty? replacement))
            (else
             (raise-assertion-error
              'rope-replace/delta
              (format #f "expected rope, string, or bytevector, got ~s" replacement))))))
      (if (and (= start-byte old-end-byte) rep-empty?)
          (begin
            (assert-rope-byte-boundary 'rope-replace/delta r start-byte)
            (let ((pt (call-with-values
                        (lambda () (rope-byte->point r start-byte))
                        cons)))
              (values r (make-rope-edit-delta start-byte start-byte start-byte pt pt pt))))
          (let* ((rep-bv (and (string? replacement) (string->utf8 replacement)))
                 (fast-bv
                  (let ((max-b (current-chunk-max-bytes)))
                    (cond
                     (rep-bv
                      (and (<= (bytevector-length rep-bv) max-b) rep-bv))
                     ((bytevector? replacement)
                      (and (<= (bytevector-length replacement) max-b) replacement))
                     (else
                      (cond
                       ((rope-empty? replacement) (make-bytevector 0))
                       ((= (sumtree-item-count (rope-sumtree replacement)) 1)
                        (chunk-bytes (sumtree-first-item (rope-sumtree replacement))))
                       (else #f))))))
                 (ins-valid? (or (string? replacement)
                                 (and (rope? replacement) (not (rope-has-raw-bytes? replacement)))))
                 (checked (vector #f #f)))
            (let ((fast-res (and fast-bv (not (rope-empty? r))
                                 (try-single-chunk-replace/boxed r start-byte old-end-byte
                                                                 fast-bv ins-valid? checked))))
              (if fast-res
                  (values (car fast-res) (cdr fast-res))
                  ;; General path (multi-chunk edits, large inserts, empty rope, or underflow coalesce)
                  (begin
                    (unless (vector-ref checked 0)
                      (assert-rope-byte-boundary 'rope-replace/delta r start-byte))
                    (unless (or (vector-ref checked 1) (= old-end-byte start-byte))
                      (assert-rope-byte-boundary 'rope-replace/delta r old-end-byte))
                    (let ((ins (cond
                                ((rope? replacement) replacement)
                                (rep-bv (bytevector->rope rep-bv))
                                (else (bytevector->rope replacement)))))
                      (call-with-values (lambda () (%rope-split-byte-unchecked r start-byte))
                        (lambda (prefix rest)
                          (call-with-values
                            (lambda ()
                              (if (= old-end-byte start-byte)
                                  (values rope-empty rest)
                                  (%rope-split-byte-unchecked rest (- old-end-byte start-byte))))
                            (lambda (deleted suffix)
                              (let* ((ps (rope-summary prefix))
                                     (ds (rope-summary deleted))
                                     (is (rope-summary ins))
                                     (start-pt (cons (text-summary-lines-row ps)
                                                     (text-summary-lines-col-bytes ps)))
                                     (del-pt (cons (text-summary-lines-row ds)
                                                   (text-summary-lines-col-bytes ds)))
                                     (ins-pt (cons (text-summary-lines-row is)
                                                   (text-summary-lines-col-bytes is)))
                                     (old-end-pt (point-add start-pt del-pt))
                                     (new-end-pt (point-add start-pt ins-pt))
                                     (new-end-byte (+ start-byte (text-summary-bytes is)))
                                     (new-rope (rope-concat (rope-concat prefix ins) suffix))
                                     (delta (make-rope-edit-delta start-byte
                                                                  old-end-byte
                                                                  new-end-byte
                                                                  start-pt
                                                                  old-end-pt
                                                                  new-end-pt)))
                                (let ((parent-idx (atomic-box-ref (%rope-chunk-index-box r))))
                                  (when (and (pair? parent-idx)
                                             (not (rope-empty? new-rope))
                                             (not (eq? new-rope ins))
                                             (not (eq? new-rope r))
                                             (<= (rope-byte-length new-rope) %u32-max))
                                    (let ((recipe (derive-general-splice-recipe
                                                   parent-idx r new-rope
                                                   start-byte old-end-byte new-end-byte)))
                                      (when recipe
                                        (atomic-box-compare-and-swap!
                                         (%rope-chunk-index-box new-rope) #f recipe)))))
                                (values new-rope delta)))))))))))))))

(define (try-single-chunk-replace/boxed r start-byte old-end-byte ins-bv ins-valid-utf8? checked)
  ;; Returns (cons new-rope delta) on fast-path hit, or #f to fall back to general split/concat.
  ;; Records already-verified char-boundary endpoints in CHECKED #(start? end?) so fallback
  ;; avoids redundant O(log N) boundary descents (R6).
  (let* ((tree (rope-sumtree r))
         (total-chunks (sumtree-item-count tree))
         (ins-len (bytevector-length ins-bv))
         (has-raw? (rope-has-raw-bytes? r))
         (parent-idx-state (atomic-box-ref (%rope-chunk-index-box r)))
         (delta-out #f)
         (recipe-out #f)
         (new-tree
          (sumtree-replace-at tree
            ((ab 0) (ar 0) (ac 0))
            #:index aidx
            #:child (cs last?)
            #:let ((cbytes (text-summary-bytes cs))
                   (nb (+ ab cbytes)))
            #:hit? (or (> nb start-byte)
                       (and last? (= nb start-byte)))
            #:advance-let ((crow (text-summary-lines-row cs))
                           (ccol (text-summary-lines-col-bytes cs)))
            #:advance (nb
                       (+ ar crow)
                       (if (= crow 0) (+ ac ccol) ccol))
            #:leaf (leaf-ch)
            (let* ((rel-start (- start-byte ab))
                   (rel-end (- old-end-byte ab))
                   (clen cbytes)
                   (del-len (- old-end-byte start-byte))
                   (new-len (+ (- clen del-len) ins-len)))
              ;; Validate UTF-8 boundary for start-byte (and old-end-byte when in this chunk)
              ;; before any bailout so the fallback path skips redundant O(log N) descents.
              (unless (or (= rel-start 0)
                          (= rel-start clen)
                          (gm-chunk-char-boundary? (chunk-masks leaf-ch) rel-start clen))
                (raise-assertion-error
                 'rope-replace/delta
                 (format #f "byte offset ~a splits a multi-byte UTF-8 codepoint"
                         start-byte)))
              (vector-set! checked 0 #t)
              (when (<= old-end-byte nb)
                (unless (or (= rel-end rel-start)
                            (= rel-end 0)
                            (= rel-end clen)
                            (gm-chunk-char-boundary? (chunk-masks leaf-ch) rel-end clen))
                  (raise-assertion-error
                   'rope-replace/delta
                   (format #f "byte offset ~a splits a multi-byte UTF-8 codepoint"
                           old-end-byte)))
                (vector-set! checked 1 #t))
              (cond
               ((> old-end-byte nb)
                (values #f #f))
               ((and (or has-raw? (not ins-valid-utf8?))
                     (> total-chunks 1)
                     (or (< rel-start 3) (> rel-end (- clen 3))))
                (values #f #f))
               ((and (> total-chunks 1) (< new-len (current-chunk-min-bytes)))
                (values #f #f))
               (else
                (let* ((start-pt
                        (if (= rel-start 0)
                            (cons ar ac)
                            (let* ((pk (gm-chunk-byte->point (chunk-masks leaf-ch) rel-start))
                                   (cr (unpack-hi11 pk))
                                   (cc (unpack-lo11 pk)))
                              (if (= cr 0)
                                  (cons ar (+ ac cc))
                                  (cons (+ ar cr) cc)))))
                       (old-end-pt
                        (if (= rel-end rel-start)
                            start-pt
                            (let* ((pk (gm-chunk-byte->point (chunk-masks leaf-ch) rel-end))
                                   (cr (unpack-hi11 pk))
                                   (cc (unpack-lo11 pk)))
                              (if (= cr 0)
                                  (cons ar (+ ac cc))
                                  (cons (+ ar cr) cc)))))
                       (ins-pt (if (= ins-len 0)
                                   '(0 . 0)
                                   (bv-point-extent ins-bv)))
                       (new-end-pt (point-add start-pt ins-pt))
                       (new-end-byte (+ start-byte ins-len)))
                  (set! delta-out
                        (make-rope-edit-delta start-byte old-end-byte new-end-byte
                                              start-pt old-end-pt new-end-pt))
                  (if (= new-len 0)
                      (values 'empty #f)
                      (let* ((old-bv (chunk-bytes leaf-ch))
                             (tail-len (- clen rel-end))
                             (spliced (make-bytevector new-len 0)))
                        (when (> rel-start 0)
                          (bytevector-copy! old-bv 0 spliced 0 rel-start))
                        (when (> ins-len 0)
                          (bytevector-copy! ins-bv 0 spliced rel-start ins-len))
                        (when (> tail-len 0)
                          (bytevector-copy! old-bv rel-end spliced
                                            (+ rel-start ins-len) tail-len))
                        (if (<= new-len (current-chunk-max-bytes))
                            (let ((new-ch (make-chunk-from-bv spliced)))
                              (when parent-idx-state
                                (set! recipe-out
                                      (extend-chunk-index-recipe
                                       parent-idx-state aidx (+ aidx 1)
                                       (vector (chunk-bytes new-ch)))))
                              (values new-ch #f))
                            (let ((cvec (chunk-slice-from-bv spliced 0 new-len)))
                              (if (= (vector-length cvec) 2)
                                  (let ((c0 (vector-ref cvec 0))
                                        (c1 (vector-ref cvec 1)))
                                    (when parent-idx-state
                                      (set! recipe-out
                                            (extend-chunk-index-recipe
                                             parent-idx-state aidx (+ aidx 1)
                                             (vector (chunk-bytes c0)
                                                     (chunk-bytes c1)))))
                                    (values c0 c1))
                                  (values #f #f)))))))))))))
    (cond
     ((not new-tree) #f)
     ((sumtree-empty? new-tree) (cons rope-empty delta-out))
     (else
      (let* ((new-total (+ (rope-byte-length r)
                           (- ins-len (- old-end-byte start-byte))))
             (idx-init (and (<= new-total %u32-max) recipe-out)))
        (cons (%make-rope new-tree (make-atomic-box idx-init))
              delta-out))))))

(define (rope-replace r start-byte old-end-byte replacement)
  (call-with-values (lambda () (rope-replace/delta r start-byte old-end-byte replacement))
    (lambda (new-rope _delta) new-rope)))

(define (rope-insert r byte-off text)
  (rope-replace r byte-off byte-off text))

(define (rope-delete r start-byte end-byte)
  (rope-replace r start-byte end-byte rope-empty))

;;; --- Zero-allocation O(log N) Coordinate Conversions ---

(define (rope-byte->point r byte-off)
  "Convert BYTE-OFF in [0, rope-byte-length] to `(values row col-bytes)' (0-based)."
  (assert-rope 'rope-byte->point r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-byte->point "byte-offset" byte-off 0 total)
    (cond
     ((= byte-off 0) (values 0 0))
     ((= byte-off total)
      (let ((s (rope-summary r)))
        (values (text-summary-lines-row s) (text-summary-lines-col-bytes s))))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0) (ar 0) (ac 0))
        #:child (cs)
        #:let ((nb (+ ab (text-summary-bytes cs))))
        #:hit? (> nb byte-off)
        #:advance-let ((crow (text-summary-lines-row cs))
                       (ccol (text-summary-lines-col-bytes cs)))
        #:advance (nb
                   (+ ar crow)
                   (if (= crow 0) (+ ac ccol) ccol))
        #:leaf (leaf-ch)
        (let ((rel (- byte-off ab)))
          (if (= rel 0)
              (values ar ac)
              (let* ((pk (gm-chunk-byte->point (chunk-masks leaf-ch) rel))
                     (cr (unpack-hi11 pk))
                     (cc (unpack-lo11 pk)))
                (if (= cr 0)
                    (values ar (+ ac cc))
                    (values (+ ar cr) cc))))))))))

(define* (rope-point->byte r target-row target-col-bytes #:optional (bias 'left))
  "Convert 0-based `(TARGET-ROW, TARGET-COL-BYTES)' to a valid UTF-8 byte offset
(clamping column to the line's end, row to EOF, and mid-codepoint columns in
direction BIAS: `'left' floor or `'right' ceil)."
  (assert-rope 'rope-point->byte r)
  (unless (exact-nonneg-int? target-row)
    (raise-assertion-error 'rope-point->byte
                           (format #f "row must be non-negative exact integer, got ~s" target-row)))
  (unless (exact-nonneg-int? target-col-bytes)
    (raise-assertion-error 'rope-point->byte
                           (format #f "col-bytes must be non-negative exact integer, got ~s"
                                   target-col-bytes)))
  (let ((dir (rope-bias->dir 'rope-point->byte bias))
        (s (rope-summary r)))
    (cond
     ((= (text-summary-bytes s) 0) 0)
     ((and (= target-row 0) (= target-col-bytes 0)) 0)
     ((point<=? (text-summary-lines-row s) (text-summary-lines-col-bytes s)
                target-row target-col-bytes)
      (text-summary-bytes s))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0) (ar 0) (ac 0))
        #:child (cs)
        #:let ((crow (text-summary-lines-row cs))
               (ccol (text-summary-lines-col-bytes cs))
               (nr (+ ar crow))
               (nc (if (= crow 0) (+ ac ccol) ccol)))
        #:hit? (not (point<=? nr nc target-row target-col-bytes))
        #:advance ((+ ab (text-summary-bytes cs)) nr nc)
        #:leaf (leaf-ch)
        (let* ((rel-row (- target-row ar))
               (rel-col (if (= rel-row 0)
                            (- target-col-bytes ac)
                            target-col-bytes))
               (clen (bytevector-length (chunk-bytes leaf-ch))))
          (+ ab (gm-chunk-point->byte (chunk-masks leaf-ch) rel-row rel-col clen dir))))))))

(define* (rope-clip-point r target-row target-col-bytes #:optional (bias 'left))
  "Clip 0-based `(TARGET-ROW, TARGET-COL-BYTES)' to a valid UTF-8 `(values row col-bytes)'
clamping row to EOF, column to line end, and mid-codepoint offsets in direction BIAS (H4)."
  (assert-rope 'rope-clip-point r)
  (unless (exact-nonneg-int? target-row)
    (raise-assertion-error 'rope-clip-point
                           (format #f "row must be non-negative exact integer, got ~s" target-row)))
  (unless (exact-nonneg-int? target-col-bytes)
    (raise-assertion-error 'rope-clip-point
                           (format #f "col-bytes must be non-negative exact integer, got ~s"
                                   target-col-bytes)))
  (rope-bias->dir 'rope-clip-point bias)
  (rope-byte->point r (rope-point->byte r target-row target-col-bytes bias)))

(define (rope-byte->point-utf16 r byte-off)
  "Convert BYTE-OFF in [0, rope-byte-length] to `(values row col-utf16)' (0-based) for LSP (R4)."
  (assert-rope 'rope-byte->point-utf16 r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-byte->point-utf16 "byte-offset" byte-off 0 total)
    (cond
     ((= byte-off 0) (values 0 0))
     ((= byte-off total)
      (let ((s (rope-summary r)))
        (values (text-summary-lines-row s) (text-summary-last-line-utf16 s))))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0) (ar 0) (au16 0))
        #:child (cs)
        #:let ((nb (+ ab (text-summary-bytes cs))))
        #:hit? (> nb byte-off)
        #:advance-let ((crow (text-summary-lines-row cs))
                       (cu16 (text-summary-last-line-utf16 cs)))
        #:advance (nb
                   (+ ar crow)
                   (if (= crow 0) (+ au16 cu16) cu16))
        #:leaf (leaf-ch)
        (let ((rel (- byte-off ab)))
          (if (= rel 0)
              (values ar au16)
              (let* ((pk (gm-chunk-byte->point-utf16 (chunk-masks leaf-ch) rel))
                     (cr (unpack-hi11 pk))
                     (cu (unpack-lo11 pk)))
                (if (= cr 0)
                    (values ar (+ au16 cu))
                    (values (+ ar cr) cu))))))))))

(define* (rope-point-utf16->byte r target-row target-col-utf16 #:optional (bias 'left))
  "Convert 0-based LSP `(TARGET-ROW, TARGET-COL-UTF16)' to a valid UTF-8 byte offset
(clamping column to the line's end, row to EOF, and mid-surrogate columns in
direction BIAS: `'left' floor or `'right' ceil) in a single O(log N) descent (R4)."
  (assert-rope 'rope-point-utf16->byte r)
  (unless (exact-nonneg-int? target-row)
    (raise-assertion-error 'rope-point-utf16->byte
                           (format #f "row must be non-negative exact integer, got ~s" target-row)))
  (unless (exact-nonneg-int? target-col-utf16)
    (raise-assertion-error 'rope-point-utf16->byte
                           (format #f "col-utf16 must be non-negative exact integer, got ~s"
                                   target-col-utf16)))
  (let ((dir (rope-bias->dir 'rope-point-utf16->byte bias))
        (s (rope-summary r)))
    (cond
     ((= (text-summary-bytes s) 0) 0)
     ((and (= target-row 0) (= target-col-utf16 0)) 0)
     ((point<=? (text-summary-lines-row s) (text-summary-last-line-utf16 s)
                target-row target-col-utf16)
      (text-summary-bytes s))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0) (ar 0) (au16 0))
        #:child (cs)
        #:let ((crow (text-summary-lines-row cs))
               (cu16 (text-summary-last-line-utf16 cs))
               (nr (+ ar crow))
               (nu16 (if (= crow 0) (+ au16 cu16) cu16)))
        #:hit? (not (point<=? nr nu16 target-row target-col-utf16))
        #:advance ((+ ab (text-summary-bytes cs)) nr nu16)
        #:leaf (leaf-ch)
        (let* ((rel-row (- target-row ar))
               (rel-col (if (= rel-row 0)
                            (- target-col-utf16 au16)
                            target-col-utf16)))
          (if (and (= rel-row 0) (= rel-col 0))
              ab
              (let ((clen (bytevector-length (chunk-bytes leaf-ch))))
                (+ ab (gm-chunk-point-utf16->byte (chunk-masks leaf-ch)
                                                  rel-row rel-col clen dir))))))))))

(define* (rope-clip-point-utf16 r target-row target-col-utf16 #:optional (bias 'left))
  "Clip 0-based LSP `(TARGET-ROW, TARGET-COL-UTF16)' to a valid `(values row col-utf16)'
clamping row to EOF, column to line end, and mid-surrogate columns in direction BIAS
in a single O(log N) descent (R4)."
  (assert-rope 'rope-clip-point-utf16 r)
  (unless (exact-nonneg-int? target-row)
    (raise-assertion-error 'rope-clip-point-utf16
                           (format #f "row must be non-negative exact integer, got ~s" target-row)))
  (unless (exact-nonneg-int? target-col-utf16)
    (raise-assertion-error 'rope-clip-point-utf16
                           (format #f "col-utf16 must be non-negative exact integer, got ~s"
                                   target-col-utf16)))
  (let ((dir (rope-bias->dir 'rope-clip-point-utf16 bias))
        (s (rope-summary r)))
    (cond
     ((= (text-summary-bytes s) 0) (values 0 0))
     ((and (= target-row 0) (= target-col-utf16 0)) (values 0 0))
     ((point<=? (text-summary-lines-row s) (text-summary-last-line-utf16 s)
                target-row target-col-utf16)
      (values (text-summary-lines-row s) (text-summary-last-line-utf16 s)))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ar 0) (au16 0))
        #:child (cs)
        #:let ((crow (text-summary-lines-row cs))
               (cu16 (text-summary-last-line-utf16 cs))
               (nr (+ ar crow))
               (nu16 (if (= crow 0) (+ au16 cu16) cu16)))
        #:hit? (not (point<=? nr nu16 target-row target-col-utf16))
        #:advance (nr nu16)
        #:leaf (leaf-ch)
        (let* ((rel-row (- target-row ar))
               (rel-col (if (= rel-row 0)
                            (- target-col-utf16 au16)
                            target-col-utf16)))
          (if (and (= rel-row 0) (= rel-col 0))
              (values ar au16)
              (let* ((clen (bytevector-length (chunk-bytes leaf-ch)))
                     (pk (gm-chunk-clip-point-utf16 (chunk-masks leaf-ch)
                                                    rel-row rel-col clen dir))
                     (cr (unpack-hi11 pk))
                     (cu (unpack-lo11 pk)))
                (if (= cr 0)
                    (values ar (+ au16 cu))
                    (values (+ ar cr) cu))))))))))

(define (rope-byte->char r byte-off)
  (assert-rope 'rope-byte->char r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-byte->char "byte-offset" byte-off 0 total)
    (cond
     ((= byte-off 0) 0)
     ((= byte-off total) (rope-char-length r))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0) (ac 0))
        #:child (cs)
        #:let ((nb (+ ab (text-summary-bytes cs))))
        #:hit? (> nb byte-off)
        #:advance (nb (+ ac (text-summary-chars cs)))
        #:leaf (leaf-ch)
        (let ((rel (- byte-off ab)))
          (if (= rel 0)
              ac
              (+ ac (gm-chunk-byte->count (chunk-masks leaf-ch) 0 rel)))))))))

(define (rope-char->byte r char-off)
  (assert-rope 'rope-char->byte r)
  (let ((total (rope-char-length r)))
    (assert-exact-int-range 'rope-char->byte "char-offset" char-off 0 total)
    (cond
     ((= char-off 0) 0)
     ((= char-off total) (rope-byte-length r))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0) (ac 0))
        #:child (cs)
        #:let ((nc (+ ac (text-summary-chars cs))))
        #:hit? (> nc char-off)
        #:advance ((+ ab (text-summary-bytes cs)) nc)
        #:leaf (leaf-ch)
        (+ ab (gm-chunk-count->byte (chunk-masks leaf-ch)
                                    0
                                    (- char-off ac)
                                    (bytevector-length (chunk-bytes leaf-ch)))))))))

(define (rope-byte->utf16 r byte-off)
  (assert-rope 'rope-byte->utf16 r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-byte->utf16 "byte-offset" byte-off 0 total)
    (cond
     ((= byte-off 0) 0)
     ((= byte-off total) (rope-utf16-length r))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0) (au 0))
        #:child (cs)
        #:let ((nb (+ ab (text-summary-bytes cs))))
        #:hit? (> nb byte-off)
        #:advance (nb (+ au (text-summary-utf16 cs)))
        #:leaf (leaf-ch)
        (let ((rel (- byte-off ab)))
          (if (= rel 0)
              au
              (+ au (gm-chunk-byte->count (chunk-masks leaf-ch) 1 rel)))))))))

(define (rope-utf16->byte r utf16-off)
  (assert-rope 'rope-utf16->byte r)
  (let ((total (rope-utf16-length r)))
    (assert-exact-int-range 'rope-utf16->byte "utf16-offset" utf16-off 0 total)
    (cond
     ((= utf16-off 0) 0)
     ((= utf16-off total) (rope-byte-length r))
     (else
      (sumtree-descend (rope-sumtree r)
        ((ab 0) (au 0))
        #:child (cs)
        #:let ((nu (+ au (text-summary-utf16 cs))))
        #:hit? (> nu utf16-off)
        #:advance ((+ ab (text-summary-bytes cs)) nu)
        #:leaf (leaf-ch)
        (+ ab (gm-chunk-count->byte (chunk-masks leaf-ch)
                                    1
                                    (- utf16-off au)
                                    (bytevector-length (chunk-bytes leaf-ch)))))))))

(define (rope-line-byte-range r row)
  "Return `(values start-byte end-byte-excluding-newline)' for 0-based ROW."
  (assert-rope 'rope-line-byte-range r)
  (let ((max-row (text-summary-lines-row (rope-summary r))))
    (assert-exact-int-range 'rope-line-byte-range "row" row 0 max-row)
    (let ((start (rope-point->byte r row 0))
          (end (if (< row max-row)
                   (- (rope-point->byte r (+ row 1) 0) 1)
                   (rope-byte-length r))))
      (values start end))))

(define* (rope-line->string r row #:key (lossy? #t))
  (call-with-values (lambda () (rope-line-byte-range r row))
    (lambda (s e)
      (rope-slice->string r s e #:lossy? lossy?))))

;;; --- Zero-Allocation Point/Character/Line Motion Primitives (R2) ---

(define (rope-byte-ref r byte-off)
  "Return the unsigned byte `[0..255]' at BYTE-OFF in O(log N) with zero
allocations."
  (assert-rope 'rope-byte-ref r)
  (let ((total (rope-byte-length r)))
    (when (= total 0)
      (raise-assertion-error 'rope-byte-ref "cannot index into empty rope"))
    (assert-exact-int-range 'rope-byte-ref "byte-offset" byte-off 0 (- total 1))
    (sumtree-descend (rope-sumtree r)
      ((ab 0))
      #:child (cs)
      #:let ((nb (+ ab (text-summary-bytes cs))))
      #:hit? (> nb byte-off)
      #:advance (nb)
      #:leaf (leaf-ch)
      (bytevector-u8-ref (chunk-bytes leaf-ch) (- byte-off ab)))))

(define (decode-chunk-char-at bv rel clen)
  (let ((b0 (bytevector-u8-ref bv rel)))
    (cond
     ((< b0 #x80) (integer->char b0))
     ((and (>= b0 #xC2) (<= b0 #xDF))
      (if (< (+ rel 1) clen)
          (let ((b1 (bytevector-u8-ref bv (+ rel 1))))
            (if (= (logand b1 #xC0) #x80)
                (integer->char (logior (ash (logand b0 #x1F) 6)
                                       (logand b1 #x3F)))
                #\xFFFD))
          #\xFFFD))
     ((and (>= b0 #xE0) (<= b0 #xEF))
      (if (< (+ rel 2) clen)
          (let ((b1 (bytevector-u8-ref bv (+ rel 1)))
                (b2 (bytevector-u8-ref bv (+ rel 2))))
            (if (and (= (logand b1 #xC0) #x80)
                     (= (logand b2 #xC0) #x80)
                     (cond
                      ((= b0 #xE0) (>= b1 #xA0))
                      ((= b0 #xED) (< b1 #xA0))
                      (else #t)))
                (integer->char (logior (ash (logand b0 #x0F) 12)
                                       (ash (logand b1 #x3F) 6)
                                       (logand b2 #x3F)))
                #\xFFFD))
          #\xFFFD))
     ((and (>= b0 #xF0) (<= b0 #xF4))
      (if (< (+ rel 3) clen)
          (let ((b1 (bytevector-u8-ref bv (+ rel 1)))
                (b2 (bytevector-u8-ref bv (+ rel 2)))
                (b3 (bytevector-u8-ref bv (+ rel 3))))
            (if (and (= (logand b1 #xC0) #x80)
                     (= (logand b2 #xC0) #x80)
                     (= (logand b3 #xC0) #x80)
                     (cond
                      ((= b0 #xF0) (>= b1 #x90))
                      ((= b0 #xF4) (<= b1 #x8F))
                      (else #t)))
                (integer->char (logior (ash (logand b0 #x07) 18)
                                       (ash (logand b1 #x3F) 12)
                                       (ash (logand b2 #x3F) 6)
                                       (logand b3 #x3F)))
                #\xFFFD))
          #\xFFFD))
     (else #\xFFFD))))

(define (rope-char-after r byte-off)
  "Return the Unicode character starting at valid UTF-8 boundary BYTE-OFF in
O(log N) with zero allocations, `#\\xFFFD' for an invalid raw byte, or `#f' at EOF."
  (assert-rope 'rope-char-after r)
  (assert-rope-byte-boundary 'rope-char-after r byte-off)
  (if (= byte-off (rope-byte-length r))
      #f
      (sumtree-descend (rope-sumtree r)
        ((ab 0))
        #:child (cs)
        #:let ((nb (+ ab (text-summary-bytes cs))))
        #:hit? (> nb byte-off)
        #:advance (nb)
        #:leaf (leaf-ch)
        (let ((bv (chunk-bytes leaf-ch)))
          (decode-chunk-char-at bv (- byte-off ab) (bytevector-length bv))))))

(define (rope-char-before r byte-off)
  "Return the Unicode character immediately preceding valid UTF-8 boundary
BYTE-OFF in O(log N) with zero allocations, `#\\xFFFD' for an invalid raw byte,
or `#f' at BOF."
  (assert-rope 'rope-char-before r)
  (assert-rope-byte-boundary 'rope-char-before r byte-off)
  (if (= byte-off 0)
      #f
      (sumtree-descend (rope-sumtree r)
        ((ab 0))
        #:child (cs)
        #:let ((nb (+ ab (text-summary-bytes cs))))
        #:hit? (>= nb byte-off)
        #:advance (nb)
        #:leaf (leaf-ch)
        (let* ((bv (chunk-bytes leaf-ch))
               (clen (bytevector-length bv))
               (prev-rel (- (- byte-off 1) ab))
               (char-rel (if (< (bytevector-u8-ref bv prev-rel) #x80)
                             prev-rel
                             (gm-chunk-clip-offset (chunk-masks leaf-ch) prev-rel clen 0))))
          (decode-chunk-char-at bv char-rel clen)))))

(define* (rope-forward-line r byte-off #:optional (delta-lines 1))
  "Move DELTA-LINES (signed exact integer, default 1) lines from valid UTF-8
boundary BYTE-OFF to the start of the destination line (Emacs `forward-line'
semantics). Returns `(values new-byte-offset lines-shortfall)' where
`lines-shortfall' is `0' on exact arrival, negative on BOF clamp (target < 0),
and positive on EOF clamp (target > max-row)."
  (assert-rope 'rope-forward-line r)
  (assert-rope-byte-boundary 'rope-forward-line r byte-off)
  (unless (and (integer? delta-lines) (exact? delta-lines))
    (raise-assertion-error
     'rope-forward-line
     (format #f "delta-lines must be an exact integer, got ~s" delta-lines)))
  (call-with-values (lambda () (rope-byte->point r byte-off))
    (lambda (cur-row _cur-col)
      (let ((max-row (text-summary-lines-row (rope-summary r)))
            (target (+ cur-row delta-lines)))
        (cond
         ((< target 0)
          (values 0 target))
         ((> target max-row)
          (values (rope-byte-length r) (- target max-row)))
         (else
          (values (rope-point->byte r target 0) 0)))))))

;;; --- Stateful <rope-line-cursor> for O(1)-Amortized Viewport Line Streaming (R2) ---

(define-hot-record-type <rope-line-cursor>
  (%make-rope-line-cursor rope sc total-bytes max-row
                          cur-row line-start-byte local-off done?)
  rope-line-cursor?
  (rope            %rlc-rope)
  (sc              %rlc-sc)
  (total-bytes     %rlc-total-bytes)
  (max-row         %rlc-max-row)
  (cur-row         %rlc-cur-row         %set-rlc-cur-row!)
  (line-start-byte %rlc-line-start-byte %set-rlc-line-start-byte!)
  (local-off       %rlc-local-off       %set-rlc-local-off!)
  (done?           %rlc-done?           %set-rlc-done?!))

(set-record-type-printer!
 <rope-line-cursor>
 (lambda (lc port)
   (format port "#<rope-line-cursor row=~a/~a byte=~a~a>"
           (%rlc-cur-row lc)
           (%rlc-max-row lc)
           (%rlc-line-start-byte lc)
           (if (%rlc-done? lc) " done" ""))))

(define (assert-rope-line-cursor who lc)
  (unless (rope-line-cursor? lc)
    (raise-assertion-error who (format #f "expected rope-line-cursor, got ~s" lc))))

(define (bv-find-newline bv start len)
  (let loop ((i start))
    (cond
     ((>= i len) #f)
     ((= (bytevector-u8-ref bv i) 10) i)
     (else (loop (+ i 1))))))

(define (bv-offset-after-kth-newline bv len k)
  (let loop ((i 0) (rem k))
    (cond
     ((>= i len) len)
     ((= (bytevector-u8-ref bv i) 10)
      (if (= rem 1)
          (+ i 1)
          (loop (+ i 1) (- rem 1))))
     (else (loop (+ i 1) rem)))))

(define (rope-line-cursor-done? lc)
  (assert-rope-line-cursor 'rope-line-cursor-done? lc)
  (%rlc-done? lc))

(define (rope-line-cursor-row lc)
  (assert-rope-line-cursor 'rope-line-cursor-row lc)
  (%rlc-cur-row lc))

(define (rope-line-cursor-line-start-byte lc)
  (assert-rope-line-cursor 'rope-line-cursor-line-start-byte lc)
  (%rlc-line-start-byte lc))

(define (rope-line-cursor-seek-row! lc target-row)
  "Seek line cursor LC from the root in O(log N) to 0-based TARGET-ROW in
`[0, rope-line-count - 1]'. Returns the new `line-start-byte'."
  (assert-rope-line-cursor 'rope-line-cursor-seek-row! lc)
  (let ((max-row (%rlc-max-row lc))
        (total (%rlc-total-bytes lc))
        (sc (%rlc-sc lc)))
    (assert-exact-int-range 'rope-line-cursor-seek-row! "row" target-row 0 max-row)
    (%set-rlc-done?! lc #f)
    (if (= target-row 0)
        (begin
          (sumtree-cursor-reset! sc (if (= total 0) 'end 'start))
          (%set-rlc-cur-row! lc 0)
          (%set-rlc-line-start-byte! lc 0)
          (%set-rlc-local-off! lc 0)
          0)
        (let* ((ch (sumtree-cursor-seek! sc (lambda (end-acc) (>= (cdr end-acc) target-row))))
               (pref (sumtree-cursor-prefix sc))
               (bv (chunk-bytes ch))
               (clen (bytevector-length bv))
               (k (- target-row (cdr pref)))
               (after-nl (bv-offset-after-kth-newline bv clen k))
               (start-byte (+ (car pref) after-nl)))
          (if (= after-nl clen)
              (begin
                (sumtree-cursor-next! sc)
                (%set-rlc-local-off! lc 0))
              (%set-rlc-local-off! lc after-nl))
          (%set-rlc-cur-row! lc target-row)
          (%set-rlc-line-start-byte! lc start-byte)
          start-byte))))

(define (rope-line-cursor-seek-forward-row! lc target-row)
  "Monotonically seek line cursor LC forward in O(log distance) to 0-based
TARGET-ROW (>= current row, and LC must not be done). Returns `line-start-byte'."
  (assert-rope-line-cursor 'rope-line-cursor-seek-forward-row! lc)
  (let ((max-row (%rlc-max-row lc))
        (cur-row (%rlc-cur-row lc))
        (sc (%rlc-sc lc)))
    (assert-exact-int-range 'rope-line-cursor-seek-forward-row! "row" target-row 0 max-row)
    (when (or (%rlc-done? lc) (< target-row cur-row))
      (raise-assertion-error
       'rope-line-cursor-seek-forward-row!
       (format #f "target row ~a precedes current cursor row ~a (done?=~s)"
               target-row cur-row (%rlc-done? lc))))
    (if (= target-row cur-row)
        (%rlc-line-start-byte lc)
        (let* ((ch (sumtree-cursor-seek-forward! sc (lambda (end-acc) (>= (cdr end-acc) target-row))))
               (pref (sumtree-cursor-prefix sc))
               (bv (chunk-bytes ch))
               (clen (bytevector-length bv))
               (k (- target-row (cdr pref)))
               (after-nl (bv-offset-after-kth-newline bv clen k))
               (start-byte (+ (car pref) after-nl)))
          (if (= after-nl clen)
              (begin
                (sumtree-cursor-next! sc)
                (%set-rlc-local-off! lc 0))
              (%set-rlc-local-off! lc after-nl))
          (%set-rlc-cur-row! lc target-row)
          (%set-rlc-line-start-byte! lc start-byte)
          start-byte))))

(define* (make-rope-line-cursor r #:optional (start-row 0))
  "Create a stateful `<rope-line-cursor>' over immutable rope R starting at
0-based START-ROW (default 0) in `[0, rope-line-count - 1]'."
  (assert-rope 'make-rope-line-cursor r)
  (let* ((s (rope-summary r))
         (total (text-summary-bytes s))
         (max-row (text-summary-lines-row s)))
    (assert-exact-int-range 'make-rope-line-cursor "start-row" start-row 0 max-row)
    (let* ((sc (make-sumtree-cursor
                (rope-sumtree r)
                #:at (if (= total 0) 'end 'start)
                #:empty-acc '(0 . 0)
                #:add-acc (lambda (p cs)
                            (cons (+ (car p) (text-summary-bytes cs))
                                  (+ (cdr p) (text-summary-lines-row cs))))))
           (lc (%make-rope-line-cursor r sc total max-row 0 0 0 #f)))
      (when (> start-row 0)
        (rope-line-cursor-seek-row! lc start-row))
      lc)))

(define (rope-line-cursor-next! lc)
  "Yield `(values start-byte end-byte-excluding-newline)' for the current line
and advance LC to the next row in O(1) amortized time (skipping newline-free
multi-chunk lines in O(log distance)). Returns `(values #f #f)' once exhausted."
  (assert-rope-line-cursor 'rope-line-cursor-next! lc)
  (if (%rlc-done? lc)
      (values #f #f)
      (let ((cur-row (%rlc-cur-row lc))
            (max-row (%rlc-max-row lc))
            (s-byte (%rlc-line-start-byte lc))
            (total (%rlc-total-bytes lc))
            (sc (%rlc-sc lc)))
        (if (= cur-row max-row)
            (begin
              (sumtree-cursor-reset! sc 'end)
              (%set-rlc-cur-row! lc (+ max-row 1))
              (%set-rlc-line-start-byte! lc total)
              (%set-rlc-local-off! lc 0)
              (%set-rlc-done?! lc #t)
              (values s-byte total))
            (let* ((ch (sumtree-cursor-item sc))
                   (bv (chunk-bytes ch))
                   (clen (bytevector-length bv))
                   (l-off (%rlc-local-off lc))
                   (nl-here (and (> (text-summary-lines-row (chunk-summary ch)) 0)
                                 (bv-find-newline bv l-off clen))))
              (if nl-here
                  (let* ((chunk-start (car (sumtree-cursor-prefix sc)))
                         (e-byte (+ chunk-start nl-here))
                         (next-off (+ nl-here 1)))
                    (if (= next-off clen)
                        (begin
                          (sumtree-cursor-next! sc)
                          (%set-rlc-local-off! lc 0))
                        (%set-rlc-local-off! lc next-off))
                    (%set-rlc-cur-row! lc (+ cur-row 1))
                    (%set-rlc-line-start-byte! lc (+ e-byte 1))
                    (values s-byte e-byte))
                  (let* ((ch2 (sumtree-cursor-seek-forward!
                               sc
                               (lambda (end-acc) (> (cdr end-acc) cur-row))))
                         (bv2 (chunk-bytes ch2))
                         (clen2 (bytevector-length bv2))
                         (nl2 (bv-find-newline bv2 0 clen2))
                         (chunk-start2 (car (sumtree-cursor-prefix sc)))
                         (e-byte (+ chunk-start2 nl2))
                         (next-off (+ nl2 1)))
                    (if (= next-off clen2)
                        (begin
                          (sumtree-cursor-next! sc)
                          (%set-rlc-local-off! lc 0))
                        (%set-rlc-local-off! lc next-off))
                    (%set-rlc-cur-row! lc (+ cur-row 1))
                    (%set-rlc-line-start-byte! lc (+ e-byte 1))
                    (values s-byte e-byte))))))))

;;; --- Lazy Chunk Index for Tree-Sitter TSInput ---

(define (build-rope-chunk-index-full r)
  (let* ((tree (rope-sumtree r))
         (k (sumtree-item-count tree))
         (chunks (make-vector k))
         (ends (make-u32vector k 0))
         (idx 0)
         (acc 0))
    (sumtree-for-each
     (lambda (ch)
       (let ((bv (chunk-bytes ch)))
         (set! acc (+ acc (bytevector-length bv)))
         (vector-set! chunks idx bv)
         (u32vector-set! ends idx acc)
         (set! idx (+ idx 1))))
     tree)
    (cons chunks ends)))

(define (rope-chunk-index r)
  "Return lazily-cached `(cons chunks-vec ends-u32)' for R, or `#f' if R exceeds
uint32 byte addressing (> 4 GiB - 1). If R carries a lazy `'splice' recipe
inherited from an indexed parent rope (P1), materializes it via C11
`gm-chunk-index-splice' and atomically caches the materialized pair."
  (assert-rope 'rope-chunk-index r)
  (let* ((box (%rope-chunk-index-box r))
         (cached (atomic-box-ref box)))
    (cond
     ((> (rope-byte-length r) %u32-max) #f)
     ((pair? cached) cached)
     ((chunk-index-recipe? cached)
      (let ((mat (or (materialize-chunk-index-recipe cached)
                     (build-rope-chunk-index-full r))))
        (atomic-box-compare-and-swap! box cached mat)
        (let ((now (atomic-box-ref box)))
          (if (pair? now) now mat))))
     (else
      (let ((built (build-rope-chunk-index-full r)))
        (atomic-box-compare-and-swap! box #f built)
        (let ((now (atomic-box-ref box)))
          (if (pair? now) now built)))))))

;;; --- Structural & deep C11 invariant checker (H3) ---

(define (rope-inv-fail! msg . args)
  (raise-assertion-error 'rope-check-invariants! (apply format #f msg args)))

(define (analyze-slice-summary bv sum-bv mask-80)
  (gm-chunk-analyze! bv mask-80 sum-bv)
  (decode-summary-at sum-bv 0))

(define* (rope-check-invariants! r #:key (deep? #f))
  "Verify SumTree B+ structure, INV-R1 leaf chunk bounds, cached mask lengths,
and cached `rope-chunk-index' parity for R. When `#:deep? #t', additionally
re-analyzes every leaf chunk via fresh `gm-chunk-analyze!' to verify cached
`<text-summary>', cached and lazy `u128[5]' masks (without mutating lazy
`%chunk-masks-box' state), C bitmap query totals, and raw-byte cross-chunk
UTF-8 seam integrity (H3). Returns `#t' or raises `&assertion'."
  (assert-rope 'rope-check-invariants! r)
  (let ((tree (rope-sumtree r)))
    (with-exception-handler
      (lambda (ex)
        (if (assertion-failure? ex)
            (raise-exception ex)
            (rope-inv-fail! "~a"
                            (if (exception-with-message? ex)
                                (exception-message ex)
                                ex))))
      (lambda ()
        (sumtree-check-invariants! tree #:summary=? text-summary=?))
      #:unwind? #t)
    (let* ((n (sumtree-item-count tree))
           (cached-idx (atomic-box-ref (%rope-chunk-index-box r)))
           (verify-idx #f)
           (sum-bv (and deep? (make-bytevector 88 0)))
           (mask-80 (and deep? (make-bytevector GM_CHUNK_BLOCK_MASKS_LEN 0)))
           (scratch-masks (and deep? (make-vector 8 #f)))
           (idx 0)
           (acc-bytes 0)
           (prev-bv #f))
      (define (scratch-masks-for blen)
        (let* ((mlen (masks-len-for-bytes blen))
               (slot (- (quotient mlen GM_CHUNK_BLOCK_MASKS_LEN) 1)))
          (or (vector-ref scratch-masks slot)
              (let ((buf (make-bytevector mlen 0)))
                (vector-set! scratch-masks slot buf)
                buf))))
      (when cached-idx
        (cond
         ((pair? cached-idx)
          (unless (and (vector? (car cached-idx))
                       (u32vector? (cdr cached-idx))
                       (= (vector-length (car cached-idx)) n)
                       (= (u32vector-length (cdr cached-idx)) n))
            (rope-inv-fail! "cached rope-chunk-index shape mismatch for ~a chunks" n))
          (set! verify-idx cached-idx))
         ((chunk-index-recipe? cached-idx)
          (let ((depth (vector-ref cached-idx 1))
                (base-chunks (vector-ref cached-idx 2))
                (base-ends (vector-ref cached-idx 3))
                (ops-rev (vector-ref cached-idx 4)))
            (unless (and (exact-integer? depth)
                         (>= depth 1)
                         (<= depth %max-chunk-index-splice-depth)
                         (vector? base-chunks)
                         (u32vector? base-ends)
                         (= (vector-length base-chunks) (u32vector-length base-ends))
                         (list? ops-rev)
                         (= (length ops-rev) depth))
              (rope-inv-fail! "cached rope-chunk-index splice recipe malformed"))
            (for-each
             (lambda (op)
               (unless (and (vector? op)
                            (= (vector-length op) 3)
                            (exact-integer? (vector-ref op 0))
                            (exact-integer? (vector-ref op 1))
                            (<= 0 (vector-ref op 0) (vector-ref op 1))
                            (vector? (vector-ref op 2)))
                 (rope-inv-fail! "cached rope-chunk-index splice op malformed: ~s" op)))
             ops-rev)
            (when deep?
              (let ((mat (materialize-chunk-index-recipe cached-idx)))
                (unless (and (pair? mat)
                             (vector? (car mat))
                             (u32vector? (cdr mat))
                             (= (vector-length (car mat)) n)
                             (= (u32vector-length (cdr mat)) n))
                  (rope-inv-fail! "materialized rope-chunk-index splice recipe mismatch for ~a chunks" n))
                (set! verify-idx mat)))))
         (else
          (rope-inv-fail! "cached rope-chunk-index invalid state: ~s" cached-idx))))
      (sumtree-for-each
       (lambda (ch)
         (unless (chunk? ch)
           (rope-inv-fail! "non-chunk leaf in rope SumTree: ~s" ch))
         (let ((bv (chunk-bytes ch)))
           (unless (bytevector? bv)
             (rope-inv-fail! "chunk-bytes must be a bytevector, got ~s" bv))
           (let* ((len (bytevector-length bv))
                  (exp-mlen (masks-len-for-bytes len))
                  (cached-m (atomic-box-ref (%chunk-masks-box ch)))
                  (max-b (current-chunk-max-bytes))
                  (min-b (current-chunk-min-bytes)))
             (unless (and (>= len 1) (<= len max-b))
               (rope-inv-fail! "INV-R1: chunk length ~a out of [1, ~a]" len max-b))
             (when (and (> n 1) (< len min-b))
               (rope-inv-fail! "INV-R1: multi-chunk leaf length ~a below ~a bytes" len min-b))
             (when cached-m
               (unless (and (bytevector? cached-m)
                            (= (bytevector-length cached-m) exp-mlen))
                 (rope-inv-fail! "cached chunk masks length mismatch for ~aB chunk" len)))
             (set! acc-bytes (+ acc-bytes len))
             (when verify-idx
               (unless (eq? (vector-ref (car verify-idx) idx) bv)
                 (rope-inv-fail! "cached rope-chunk-index vector mismatch at chunk ~a" idx))
               (unless (= (u32vector-ref (cdr verify-idx) idx) acc-bytes)
                 (rope-inv-fail! "cached rope-chunk-index end mismatch at chunk ~a: got ~a, expected ~a"
                                 idx (u32vector-ref (cdr verify-idx) idx) acc-bytes)))
             (set! idx (+ idx 1))
             (when deep?
               (let ((fresh-masks (scratch-masks-for len)))
                 (gm-chunk-analyze! bv fresh-masks sum-bv)
                 (let ((fresh-sum (decode-summary-at sum-bv 0)))
                   (unless (text-summary=? (chunk-summary ch) fresh-sum)
                     (rope-inv-fail! "chunk summary mismatch vs gm-chunk-analyze!: cached ~s != fresh ~s"
                                     (chunk-summary ch) fresh-sum))
                   (when cached-m
                     (unless (bytevector=? cached-m fresh-masks)
                       (rope-inv-fail! "cached chunk masks differ from fresh gm-chunk-analyze!")))
                   (let ((lazy-m (gm-chunk-build-masks bv)))
                     (unless (and (bytevector? lazy-m)
                                  (= (bytevector-length lazy-m) exp-mlen)
                                  (bytevector=? lazy-m fresh-masks))
                       (rope-inv-fail! "gm-chunk-build-masks differs from fresh gm-chunk-analyze!")))
                   (let* ((pk (gm-chunk-byte->counts fresh-masks len))
                          (mc (unpack-hi11 pk))
                          (mu16 (unpack-lo11 pk)))
                     (unless (and (= mc (text-summary-chars fresh-sum))
                                  (= mu16 (text-summary-utf16 fresh-sum)))
                       (rope-inv-fail! "mask popcount totals (~a, ~a) != summary (~a, ~a)"
                                       mc mu16
                                       (text-summary-chars fresh-sum)
                                       (text-summary-utf16 fresh-sum)))
                     (unless (and (= (gm-chunk-byte->count fresh-masks 0 len) mc)
                                  (= (gm-chunk-byte->count fresh-masks 1 len) mu16))
                       (rope-inv-fail! "gm-chunk-byte->count mismatch vs gm-chunk-byte->counts")))
                   (let* ((pk (gm-chunk-byte->point fresh-masks len))
                          (mr (unpack-hi11 pk))
                          (mcol (unpack-lo11 pk)))
                     (unless (and (= mr (text-summary-lines-row fresh-sum))
                                  (= mcol (text-summary-lines-col-bytes fresh-sum)))
                       (rope-inv-fail! "mask byte->point at len (~a, ~a) != summary (~a, ~a)"
                                       mr mcol
                                       (text-summary-lines-row fresh-sum)
                                       (text-summary-lines-col-bytes fresh-sum))))
                   (unless (= (gm-chunk-count->byte fresh-masks 0 (text-summary-chars fresh-sum) len) len)
                     (rope-inv-fail! "gm-chunk-count->byte(chars) at end != chunk length ~a" len))
                   (unless (= (gm-chunk-count->byte fresh-masks 1 (text-summary-utf16 fresh-sum) len) len)
                     (rope-inv-fail! "gm-chunk-count->byte(utf16) at end != chunk length ~a" len))
                   (unless (= (gm-chunk-point->byte fresh-masks
                                                    (text-summary-lines-row fresh-sum)
                                                    (text-summary-lines-col-bytes fresh-sum)
                                                    len)
                              len)
                     (rope-inv-fail! "gm-chunk-point->byte at end != chunk length ~a" len))
                   (let* ((pk (gm-chunk-byte->point-utf16 fresh-masks len))
                          (mr (unpack-hi11 pk))
                          (mu16col (unpack-lo11 pk)))
                     (unless (and (= mr (text-summary-lines-row fresh-sum))
                                  (= mu16col (text-summary-last-line-utf16 fresh-sum)))
                       (rope-inv-fail! "mask byte->point-utf16 at len (~a, ~a) != summary (~a, ~a)"
                                       mr mu16col
                                       (text-summary-lines-row fresh-sum)
                                       (text-summary-last-line-utf16 fresh-sum)))
                     (unless (= (gm-chunk-clip-point-utf16 fresh-masks
                                                           (text-summary-lines-row fresh-sum)
                                                           (text-summary-last-line-utf16 fresh-sum)
                                                           len)
                                pk)
                       (rope-inv-fail! "gm-chunk-clip-point-utf16 at end != byte->point-utf16")))
                   (unless (= (gm-chunk-point-utf16->byte fresh-masks
                                                          (text-summary-lines-row fresh-sum)
                                                          (text-summary-last-line-utf16 fresh-sum)
                                                          len)
                              len)
                     (rope-inv-fail! "gm-chunk-point-utf16->byte at end != chunk length ~a" len))))
               (when prev-bv
                 (let* ((prev-len (bytevector-length prev-bv))
                        (tail (gm-utf8-trailing-incomplete prev-bv 0 prev-len)))
                   (when (> tail 0)
                     (let* ((head-n (min 3 len))
                            (left-tail (make-bytevector tail 0))
                            (right-head (make-bytevector head-n 0))
                            (seam-bv (make-bytevector (+ tail head-n) 0)))
                       (bytevector-copy! prev-bv (- prev-len tail) left-tail 0 tail)
                       (bytevector-copy! prev-bv (- prev-len tail) seam-bv 0 tail)
                       (bytevector-copy! bv 0 right-head 0 head-n)
                       (bytevector-copy! bv 0 seam-bv tail head-n)
                       (let ((ls (analyze-slice-summary left-tail sum-bv mask-80))
                             (rs (analyze-slice-summary right-head sum-bv mask-80))
                             (ss (analyze-slice-summary seam-bv sum-bv mask-80)))
                         (unless (text-summary=? ss (text-summary-add ls rs))
                           (rope-inv-fail!
                            "INV-R1 violation: valid multi-byte UTF-8 sequence split across chunk boundary")))))))
               (set! prev-bv bv)))))
       tree)))
  #t)
