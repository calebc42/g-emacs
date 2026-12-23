;;; guixmacs --- Persistent Copy-on-Write SumTree Rope with C11 u128 bitmasks
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs rope)
  #:use-module (srfi srfi-4)
  #:use-module (srfi srfi-9)
  #:use-module (srfi srfi-9 gnu)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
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
            rope->string
            rope-read-file
            rope-equal?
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
            rope-valid-char-boundary?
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
            ;; O(log N) coordinate conversions & line access
            rope-byte->point
            rope-point->byte
            rope-byte->char
            rope-char->byte
            rope-byte->utf16
            rope-utf16->byte
            rope-line-byte-range
            rope-line->string
            ;; Lazy Tree-sitter chunk index & invariant validation
            rope-chunk-index
            rope-check-invariants!))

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

(define (chunk-slice-from-bv src-bv start count)
  (let* ((res (gm-rope-chunk-bytevector src-bv start count))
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
         (rl (bytevector-length rb)))
    (if (and (>= ll GM_CHUNK_MIN_BYTES)
             (>= rl GM_CHUNK_MIN_BYTES)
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

(define (wrap-sumtree tree)
  (%make-rope tree (make-atomic-box #f)))

(define-once rope-empty
  (wrap-sumtree (sumtree-empty %rope-sumtree-spec)))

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

(define (rope-equal? a b)
  (assert-rope 'rope-equal? a)
  (assert-rope 'rope-equal? b)
  (or (eq? a b)
      (and (= (rope-byte-length a) (rope-byte-length b))
           (text-summary=? (rope-summary a) (rope-summary b))
           (bytevector=? (rope->bytevector a) (rope->bytevector b)))))

;;; --- Zero-allocation unboxed-fixnum boundary check & coordinate lookups ---

(define (rope-valid-char-boundary? r byte-off)
  (assert-rope 'rope-valid-char-boundary? r)
  (let ((total (rope-byte-length r)))
    (cond
     ((not (exact-nonneg-int? byte-off)) #f)
     ((> byte-off total) #f)
     ((or (= byte-off 0) (= byte-off total)) #t)
     (else
      (let descend ((node (%sumtree-root (rope-sumtree r))) (acc-b 0))
        (let ((h (node-height node))
              (ch (node-children node))
              (sums (node-child-summaries node)))
          (let loop ((i 0) (ab acc-b))
            (let* ((cs (vector-ref sums i))
                   (nb (+ ab (text-summary-bytes cs))))
              (if (> nb byte-off)
                  (if (= h 1)
                      (let* ((leaf-ch (vector-ref ch i))
                             (rel (- byte-off ab)))
                        (gm-chunk-char-boundary? (chunk-masks leaf-ch)
                                                 rel
                                                 (bytevector-length (chunk-bytes leaf-ch))))
                      (descend (vector-ref ch i) ab))
                  (loop (+ i 1) nb))))))))))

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

(define (rope-split-byte r byte-off)
  (assert-rope 'rope-split-byte r)
  (assert-rope-byte-boundary 'rope-split-byte r byte-off)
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

(define (rope-slice r start-byte end-byte)
  (assert-rope 'rope-slice r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-slice "start-byte" start-byte 0 total)
    (assert-exact-int-range 'rope-slice "end-byte" end-byte start-byte total)
    (assert-rope-byte-boundary 'rope-slice r start-byte)
    (assert-rope-byte-boundary 'rope-slice r end-byte)
    (cond
     ((= start-byte end-byte) rope-empty)
     ((and (= start-byte 0) (= end-byte total)) r)
     (else
      (call-with-values (lambda () (rope-split-byte r start-byte))
        (lambda (_left rest)
          (call-with-values (lambda () (rope-split-byte rest (- end-byte start-byte)))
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
            (sumtree-for-each-range
             (lambda (ch prefix)
               (let* ((c-start (text-summary-bytes prefix))
                      (bv (chunk-bytes ch))
                      (c-len (bytevector-length bv))
                      (c-end (+ c-start c-len))
                      (lo (max start-byte c-start))
                      (hi (min end-byte c-end))
                      (take (- hi lo)))
                 (when (> take 0)
                   (bytevector-copy! bv (- lo c-start) out dst-off take)
                   (set! dst-off (+ dst-off take)))))
             (rope-sumtree r)
             (lambda (s) (> (text-summary-bytes s) start-byte))
             (lambda (s) (>= (text-summary-bytes s) end-byte)))
            out)))))

(define* (rope-slice->string r start-byte end-byte #:key (lossy? #t))
  (let ((bv (rope-slice->bytevector r start-byte end-byte)))
    (if lossy?
        (utf8->string-lossy bv)
        (utf8->string-strict bv))))

;;; --- Fast single-pass path-copy point edit + general split/concat fallback ---

(define (->rope who x)
  (cond
   ((rope? x) x)
   ((string? x) (string->rope x))
   ((bytevector? x) (bytevector->rope x))
   (else
    (raise-assertion-error who (format #f "expected rope, string, or bytevector, got ~s" x)))))

(define (bv-point-extent bv)
  ;; Fast pure-fixnum newline scan for small inserted bytevectors (<= 1024 B).
  (let ((len (bytevector-length bv)))
    (let loop ((i 0) (row 0) (last-nl -1))
      (if (>= i len)
          (cons row (if (= row 0) len (- len (+ last-nl 1))))
          (if (= (bytevector-u8-ref bv i) 10)
              (loop (+ i 1) (+ row 1) i)
              (loop (+ i 1) row last-nl))))))

(define (vec-replace-1 vec idx val)
  (let* ((n (vector-length vec))
         (out (make-vector n)))
    (do ((k 0 (+ k 1))) ((>= k n))
      (vector-set! out k (vector-ref vec k)))
    (vector-set! out idx val)
    out))

(define (vec-replace-1->2 vec idx v1 v2)
  (let* ((n (vector-length vec))
         (out (make-vector (+ n 1))))
    (do ((k 0 (+ k 1))) ((>= k idx))
      (vector-set! out k (vector-ref vec k)))
    (vector-set! out idx v1)
    (vector-set! out (+ idx 1) v2)
    (do ((k (+ idx 1) (+ k 1))) ((>= k n) out)
      (vector-set! out (+ k 1) (vector-ref vec k)))))

(define (vec-slice-local vec start end)
  (let* ((len (- end start))
         (out (make-vector len)))
    (do ((k 0 (+ k 1))) ((>= k len) out)
      (vector-set! out k (vector-ref vec (+ start k))))))

(define (split-or-wrap-leaf items sums)
  (let ((n (vector-length items)))
    (if (<= n %sumtree-max-children)
        (values (make-leaf-node/summaries %rope-sumtree-spec items sums) #f)
        (let ((mid (quotient n 2)))
          (values (make-leaf-node/summaries %rope-sumtree-spec
                                            (vec-slice-local items 0 mid)
                                            (vec-slice-local sums 0 mid))
                  (make-leaf-node/summaries %rope-sumtree-spec
                                            (vec-slice-local items mid n)
                                            (vec-slice-local sums mid n)))))))

(define (split-or-wrap-internal h children)
  (let ((n (vector-length children)))
    (if (<= n %sumtree-max-children)
        (values (make-internal-node %rope-sumtree-spec h children) #f)
        (let ((mid (quotient n 2)))
          (values (make-internal-node %rope-sumtree-spec h (vec-slice-local children 0 mid))
                  (make-internal-node %rope-sumtree-spec h (vec-slice-local children mid n)))))))

(define (rope-replace/delta r start-byte old-end-byte replacement)
  "Replace byte range [START-BYTE, OLD-END-BYTE) of R with REPLACEMENT (rope,
string, or bytevector). Returns `(values new-rope delta)' in O(log N) with zero
rescanning."
  (assert-rope 'rope-replace/delta r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-replace/delta "start-byte" start-byte 0 total)
    (assert-exact-int-range 'rope-replace/delta "old-end-byte" old-end-byte start-byte total)
    (let* ((fast-bv
            (cond
             ((string? replacement)
              (let ((bv (string->utf8 replacement)))
                (and (<= (bytevector-length bv) GM_CHUNK_MAX_BYTES) bv)))
             ((bytevector? replacement)
              (and (<= (bytevector-length replacement) GM_CHUNK_MAX_BYTES) replacement))
             ((rope? replacement)
              (cond
               ((rope-empty? replacement) (make-bytevector 0))
               ((= (sumtree-item-count (rope-sumtree replacement)) 1)
                (chunk-bytes (sumtree-first-item (rope-sumtree replacement))))
               (else #f)))
             (else
              (raise-assertion-error
               'rope-replace/delta
               (format #f "expected rope, string, or bytevector, got ~s" replacement)))))
           (ins-valid? (or (string? replacement)
                           (and (rope? replacement) (not (rope-has-raw-bytes? replacement))))))
      (let ((fast-res (and fast-bv (not (rope-empty? r))
                           (try-single-chunk-replace/boxed r start-byte old-end-byte
                                                           fast-bv ins-valid?))))
        (if fast-res
            (values (car fast-res) (cdr fast-res))
            ;; General path (multi-chunk edits, large inserts, empty rope, or underflow coalesce)
            (let ((ins (->rope 'rope-replace/delta replacement)))
              (assert-rope-byte-boundary 'rope-replace/delta r start-byte)
              (assert-rope-byte-boundary 'rope-replace/delta r old-end-byte)
              (call-with-values (lambda () (rope-split-byte r start-byte))
                (lambda (prefix rest)
                  (call-with-values (lambda () (rope-split-byte rest (- old-end-byte start-byte)))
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
                        (values new-rope delta))))))))))))

(define (try-single-chunk-replace/boxed r start-byte old-end-byte ins-bv ins-valid-utf8?)
  ;; Returns (cons new-rope delta) on fast-path hit, or #f to fall back to general split/concat.
  (let* ((tree (rope-sumtree r))
         (root (%sumtree-root tree))
         (total-chunks (sumtree-item-count tree))
         (ins-len (bytevector-length ins-bv))
         (has-raw? (rope-has-raw-bytes? r))
         (delta-out #f))
    (call-with-values
      (lambda ()
        (let descend ((node root) (acc-b 0) (acc-row 0) (acc-col 0))
          (let* ((h (node-height node))
                 (ch (node-children node))
                 (sums (node-child-summaries node))
                 (n (vector-length ch)))
            (let loop ((i 0) (ab acc-b) (ar acc-row) (ac acc-col))
              (let* ((cs (vector-ref sums i))
                     (cbytes (text-summary-bytes cs))
                     (nb (+ ab cbytes))
                     (hit? (or (> nb start-byte)
                               (and (= i (- n 1)) (= nb start-byte)))))
                (if hit?
                    (if (= h 1)
                        (let* ((leaf-ch (vector-ref ch i))
                               (rel-start (- start-byte ab))
                               (rel-end (- old-end-byte ab))
                               (clen cbytes)
                               (del-len (- old-end-byte start-byte))
                               (new-len (+ (- clen del-len) ins-len)))
                          (cond
                           ((> old-end-byte nb)
                            (values #f #f))
                           ((and (or has-raw? (not ins-valid-utf8?))
                                 (> total-chunks 1)
                                 (or (< rel-start 3) (> rel-end (- clen 3))))
                            (values #f #f))
                           ((and (> total-chunks 1) (< new-len GM_CHUNK_MIN_BYTES))
                            (values #f #f))
                           (else
                            (let ((masks (chunk-masks leaf-ch)))
                              (unless (gm-chunk-char-boundary? masks rel-start clen)
                                (raise-assertion-error
                                 'rope-replace/delta
                                 (format #f "byte offset ~a splits a multi-byte UTF-8 codepoint"
                                         start-byte)))
                              (unless (gm-chunk-char-boundary? masks rel-end clen)
                                (raise-assertion-error
                                 'rope-replace/delta
                                 (format #f "byte offset ~a splits a multi-byte UTF-8 codepoint"
                                         old-end-byte)))
                              (let* ((start-pt
                                      (if (= rel-start 0)
                                          (cons ar ac)
                                          (call-with-values
                                            (lambda () (gm-chunk-byte->point masks rel-start))
                                            (lambda (cr cc)
                                              (if (= cr 0)
                                                  (cons ar (+ ac cc))
                                                  (cons (+ ar cr) cc))))))
                                     (old-end-pt
                                      (if (= rel-end rel-start)
                                          start-pt
                                          (call-with-values
                                            (lambda () (gm-chunk-byte->point masks rel-end))
                                            (lambda (cr cc)
                                              (if (= cr 0)
                                                  (cons ar (+ ac cc))
                                                  (cons (+ ar cr) cc))))))
                                     (ins-pt (if (= ins-len 0)
                                                 '(0 . 0)
                                                 (bv-point-extent ins-bv)))
                                     (new-end-pt (point-add start-pt ins-pt))
                                     (new-end-byte (+ start-byte ins-len)))
                                (set! delta-out
                                      (make-rope-edit-delta start-byte old-end-byte new-end-byte
                                                            start-pt old-end-pt new-end-pt))
                                (cond
                                 ((and (= del-len 0) (= ins-len 0))
                                  (values node #f))
                                 ((= new-len 0)
                                  (values 'empty #f))
                                 (else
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
                                    (if (<= new-len GM_CHUNK_MAX_BYTES)
                                        (let* ((new-ch (make-chunk-from-bv spliced))
                                               (new-items (vec-replace-1 ch i new-ch))
                                               (new-sums (vec-replace-1 sums i (chunk-summary new-ch))))
                                          (values (make-leaf-node/summaries %rope-sumtree-spec
                                                                            new-items new-sums)
                                                  #f))
                                        (let ((cvec (chunk-slice-from-bv spliced 0 new-len)))
                                          (if (= (vector-length cvec) 2)
                                              (let* ((c0 (vector-ref cvec 0))
                                                     (c1 (vector-ref cvec 1))
                                                     (new-items (vec-replace-1->2 ch i c0 c1))
                                                     (new-sums (vec-replace-1->2 sums i
                                                                                 (chunk-summary c0)
                                                                                 (chunk-summary c1))))
                                                (split-or-wrap-leaf new-items new-sums))
                                              (values #f #f))))))))))))
                        (call-with-values
                          (lambda () (descend (vector-ref ch i) ab ar ac))
                          (lambda (n1 n2)
                            (cond
                             ((not n1) (values #f #f))
                             ((eq? n1 'empty) (values 'empty #f))
                             ((not n2)
                              (values (make-internal-node %rope-sumtree-spec h
                                                          (vec-replace-1 ch i n1))
                                      #f))
                             (else
                              (split-or-wrap-internal h (vec-replace-1->2 ch i n1 n2)))))))
                    (let ((crow (text-summary-lines-row cs))
                          (ccol (text-summary-lines-col-bytes cs)))
                      (loop (+ i 1)
                            nb
                            (+ ar crow)
                            (if (= crow 0) (+ ac ccol) ccol)))))))))
      (lambda (n1 n2)
        (cond
         ((not n1) #f)
         ((eq? n1 'empty) (cons rope-empty delta-out))
         (n2
          (let ((new-root (make-internal-node %rope-sumtree-spec
                                              (+ (node-height n1) 1)
                                              (vector n1 n2))))
            (cons (wrap-sumtree (%make-sumtree %rope-sumtree-spec new-root))
                  delta-out)))
         (else
          (cons (wrap-sumtree (%make-sumtree %rope-sumtree-spec n1))
                delta-out)))))))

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
      (let descend ((node (%sumtree-root (rope-sumtree r)))
                    (acc-b 0) (acc-row 0) (acc-col 0))
        (let ((h (node-height node))
              (ch (node-children node))
              (sums (node-child-summaries node)))
          (let loop ((i 0) (ab acc-b) (ar acc-row) (ac acc-col))
            (let* ((cs (vector-ref sums i))
                   (nb (+ ab (text-summary-bytes cs))))
              (if (> nb byte-off)
                  (if (= h 1)
                      (let ((rel (- byte-off ab)))
                        (if (= rel 0)
                            (values ar ac)
                            (call-with-values
                              (lambda () (gm-chunk-byte->point (chunk-masks (vector-ref ch i)) rel))
                              (lambda (cr cc)
                                (if (= cr 0)
                                    (values ar (+ ac cc))
                                    (values (+ ar cr) cc))))))
                      (descend (vector-ref ch i) ab ar ac))
                  (let ((crow (text-summary-lines-row cs))
                        (ccol (text-summary-lines-col-bytes cs)))
                    (loop (+ i 1)
                          nb
                          (+ ar crow)
                          (if (= crow 0) (+ ac ccol) ccol))))))))))))

(define (rope-point->byte r target-row target-col-bytes)
  "Convert 0-based `(TARGET-ROW, TARGET-COL-BYTES)' to a valid UTF-8 byte offset
(clamping column to the line's end and row to EOF)."
  (assert-rope 'rope-point->byte r)
  (unless (exact-nonneg-int? target-row)
    (raise-assertion-error 'rope-point->byte
                           (format #f "row must be non-negative exact integer, got ~s" target-row)))
  (unless (exact-nonneg-int? target-col-bytes)
    (raise-assertion-error 'rope-point->byte
                           (format #f "col-bytes must be non-negative exact integer, got ~s"
                                   target-col-bytes)))
  (let ((s (rope-summary r)))
    (cond
     ((= (text-summary-bytes s) 0) 0)
     ((and (= target-row 0) (= target-col-bytes 0)) 0)
     ((point<=? (text-summary-lines-row s) (text-summary-lines-col-bytes s)
                target-row target-col-bytes)
      (text-summary-bytes s))
     (else
      (let descend ((node (%sumtree-root (rope-sumtree r)))
                    (acc-b 0) (acc-row 0) (acc-col 0))
        (let ((h (node-height node))
              (ch (node-children node))
              (sums (node-child-summaries node)))
          (let loop ((i 0) (ab acc-b) (ar acc-row) (ac acc-col))
            (let* ((cs (vector-ref sums i))
                   (crow (text-summary-lines-row cs))
                   (ccol (text-summary-lines-col-bytes cs))
                   (nr (+ ar crow))
                   (nc (if (= crow 0) (+ ac ccol) ccol)))
              (if (not (point<=? nr nc target-row target-col-bytes))
                  (if (= h 1)
                      (let* ((leaf-ch (vector-ref ch i))
                             (rel-row (- target-row ar))
                             (rel-col (if (= rel-row 0)
                                          (- target-col-bytes ac)
                                          target-col-bytes))
                             (clen (bytevector-length (chunk-bytes leaf-ch))))
                        (+ ab (gm-chunk-point->byte (chunk-masks leaf-ch) rel-row rel-col clen)))
                      (descend (vector-ref ch i) ab ar ac))
                  (loop (+ i 1) (+ ab (text-summary-bytes cs)) nr nc))))))))))

(define (rope-byte->char r byte-off)
  (assert-rope 'rope-byte->char r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-byte->char "byte-offset" byte-off 0 total)
    (cond
     ((= byte-off 0) 0)
     ((= byte-off total) (rope-char-length r))
     (else
      (let descend ((node (%sumtree-root (rope-sumtree r))) (acc-b 0) (acc-c 0))
        (let ((h (node-height node))
              (ch (node-children node))
              (sums (node-child-summaries node)))
          (let loop ((i 0) (ab acc-b) (ac acc-c))
            (let* ((cs (vector-ref sums i))
                   (nb (+ ab (text-summary-bytes cs))))
              (if (> nb byte-off)
                  (if (= h 1)
                      (let ((rel (- byte-off ab)))
                        (if (= rel 0)
                            ac
                            (call-with-values
                              (lambda () (gm-chunk-byte->counts (chunk-masks (vector-ref ch i)) rel))
                              (lambda (cc _cu16) (+ ac cc)))))
                      (descend (vector-ref ch i) ab ac))
                  (loop (+ i 1) nb (+ ac (text-summary-chars cs))))))))))))

(define (rope-char->byte r char-off)
  (assert-rope 'rope-char->byte r)
  (let ((total (rope-char-length r)))
    (assert-exact-int-range 'rope-char->byte "char-offset" char-off 0 total)
    (cond
     ((= char-off 0) 0)
     ((= char-off total) (rope-byte-length r))
     (else
      (let descend ((node (%sumtree-root (rope-sumtree r))) (acc-b 0) (acc-c 0))
        (let ((h (node-height node))
              (ch (node-children node))
              (sums (node-child-summaries node)))
          (let loop ((i 0) (ab acc-b) (ac acc-c))
            (let* ((cs (vector-ref sums i))
                   (nc (+ ac (text-summary-chars cs))))
              (if (> nc char-off)
                  (if (= h 1)
                      (let* ((leaf-ch (vector-ref ch i))
                             (rel (- char-off ac))
                             (clen (bytevector-length (chunk-bytes leaf-ch))))
                        (+ ab (gm-chunk-count->byte (chunk-masks leaf-ch) 0 rel clen)))
                      (descend (vector-ref ch i) ab ac))
                  (loop (+ i 1) (+ ab (text-summary-bytes cs)) nc))))))))))

(define (rope-byte->utf16 r byte-off)
  (assert-rope 'rope-byte->utf16 r)
  (let ((total (rope-byte-length r)))
    (assert-exact-int-range 'rope-byte->utf16 "byte-offset" byte-off 0 total)
    (cond
     ((= byte-off 0) 0)
     ((= byte-off total) (rope-utf16-length r))
     (else
      (let descend ((node (%sumtree-root (rope-sumtree r))) (acc-b 0) (acc-u 0))
        (let ((h (node-height node))
              (ch (node-children node))
              (sums (node-child-summaries node)))
          (let loop ((i 0) (ab acc-b) (au acc-u))
            (let* ((cs (vector-ref sums i))
                   (nb (+ ab (text-summary-bytes cs))))
              (if (> nb byte-off)
                  (if (= h 1)
                      (let ((rel (- byte-off ab)))
                        (if (= rel 0)
                            au
                            (call-with-values
                              (lambda () (gm-chunk-byte->counts (chunk-masks (vector-ref ch i)) rel))
                              (lambda (_cc cu16) (+ au cu16)))))
                      (descend (vector-ref ch i) ab au))
                  (loop (+ i 1) nb (+ au (text-summary-utf16 cs))))))))))))

(define (rope-utf16->byte r utf16-off)
  (assert-rope 'rope-utf16->byte r)
  (let ((total (rope-utf16-length r)))
    (assert-exact-int-range 'rope-utf16->byte "utf16-offset" utf16-off 0 total)
    (cond
     ((= utf16-off 0) 0)
     ((= utf16-off total) (rope-byte-length r))
     (else
      (let descend ((node (%sumtree-root (rope-sumtree r))) (acc-b 0) (acc-u 0))
        (let ((h (node-height node))
              (ch (node-children node))
              (sums (node-child-summaries node)))
          (let loop ((i 0) (ab acc-b) (au acc-u))
            (let* ((cs (vector-ref sums i))
                   (nu (+ au (text-summary-utf16 cs))))
              (if (> nu utf16-off)
                  (if (= h 1)
                      (let* ((leaf-ch (vector-ref ch i))
                             (rel (- utf16-off au))
                             (clen (bytevector-length (chunk-bytes leaf-ch))))
                        (+ ab (gm-chunk-count->byte (chunk-masks leaf-ch) 1 rel clen)))
                      (descend (vector-ref ch i) ab au))
                  (loop (+ i 1) (+ ab (text-summary-bytes cs)) nu))))))))))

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

;;; --- Lazy Chunk Index for Tree-Sitter TSInput ---

(define %u32-max #xFFFFFFFF)

(define (rope-chunk-index r)
  "Return lazily-cached `(cons chunks-vec ends-u32)' for R, or `#f' if R exceeds
uint32 byte addressing (> 4 GiB - 1)."
  (assert-rope 'rope-chunk-index r)
  (let* ((box (%rope-chunk-index-box r))
         (cached (atomic-box-ref box)))
    (cond
     (cached cached)
     ((> (rope-byte-length r) %u32-max) #f)
     (else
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
        (let ((pair (cons chunks ends)))
          (atomic-box-compare-and-swap! box #f pair)
          (atomic-box-ref box)))))))

;;; --- Structural invariant checker ---

(define (rope-check-invariants! r)
  (assert-rope 'rope-check-invariants! r)
  (sumtree-check-invariants! (rope-sumtree r) #:summary=? text-summary=?)
  (let ((n (sumtree-item-count (rope-sumtree r))))
    (sumtree-for-each
     (lambda (ch)
       (let ((len (bytevector-length (chunk-bytes ch))))
         (unless (and (>= len 1) (<= len GM_CHUNK_MAX_BYTES))
           (error "rope invariant INV-R1: chunk length out of [1, 1024]" len))
         (when (> n 1)
           (unless (>= len GM_CHUNK_MIN_BYTES)
             (error "rope invariant INV-R1: multi-chunk leaf below 508 bytes" len)))))
     (rope-sumtree r)))
  #t)
