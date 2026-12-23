;;; guixmacs --- Milestone 1A SRFI-64 unit & property tests for SumTree & Rope
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-4)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 exceptions)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs env)
             (guixmacs sumtree)
             (guixmacs rope)
             (guixmacs image)
             (guixmacs inspect))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-rope.scm"))
                "/test-support.scm"))

;;; --- Deterministic splitmix64-like PRNG (exact Guile integers) ---

(define %u64-mask (- (ash 1 64) 1))

(define (make-prng seed)
  (let ((state (logand seed %u64-mask)))
    (lambda (bound)
      (set! state (logand (+ state #x9e3779b97f4a7c15) %u64-mask))
      (let* ((z state)
             (z (logand (* (logxor z (ash z -30)) #xbf58476d1ce4e5b9) %u64-mask))
             (z (logand (* (logxor z (ash z -27)) #x94d049bb133111eb) %u64-mask))
             (z (logxor z (ash z -31))))
        (if (<= bound 0) z (modulo z bound))))))

;;; --- Flat bytevector reference oracle for point/char/utf16 ---

(define (flat-byte->point bv byte-off)
  (let loop ((i 0) (row 0) (col 0))
    (if (>= i byte-off)
        (cons row col)
        (if (= (bytevector-u8-ref bv i) 10)
            (loop (+ i 1) (+ row 1) 0)
            (loop (+ i 1) row (+ col 1))))))

(define (flat-replace bv start end ins-bv)
  (let* ((len (bytevector-length bv))
         (ins-len (bytevector-length ins-bv))
         (tail-len (- len end))
         (out (make-bytevector (+ start ins-len tail-len) 0)))
    (when (> start 0)
      (bytevector-copy! bv 0 out 0 start))
    (when (> ins-len 0)
      (bytevector-copy! ins-bv 0 out start ins-len))
    (when (> tail-len 0)
      (bytevector-copy! bv end out (+ start ins-len) tail-len))
    out))

(test-begin "guixmacs-rope")

;;; ============================================================================
;;; Group 1: C11 Leaf Chunk Bitmask Primitives
;;; ============================================================================

(test-group "chunk-c11"
  (let ((bv (string->utf8 "a\tλ😀\r\nb"))
        (masks (make-bytevector GM_CHUNK_MASKS_LEN 0))
        (sum (make-bytevector 88 0)))
    ;; "a"(1) "\t"(1) "λ"(2) "😀"(4) "\r"(1) "\n"(1) "b"(1) => 11 bytes, 7 chars, 8 utf16
    (gm-chunk-analyze! bv masks sum)
    (test-equal "chunk bytes" 11 (bytevector-u64-native-ref sum 0))
    (test-equal "chunk chars" 7 (bytevector-u64-native-ref sum 8))
    (test-equal "chunk utf16" 8 (bytevector-u64-native-ref sum 16))
    (test-equal "chunk lines-row" 1 (bytevector-u64-native-ref sum 24))
    (test-equal "chunk lines-col-bytes" 1 (bytevector-u64-native-ref sum 32))
    (test-equal "chunk first-line-chars" 5 (bytevector-u64-native-ref sum 40))
    (test-equal "chunk last-line-chars" 1 (bytevector-u64-native-ref sum 48))
    (test-equal "chunk last-line-utf16" 1 (bytevector-u64-native-ref sum 56))
    (test-equal "chunk longest-row" 0 (bytevector-u64-native-ref sum 64))
    (test-equal "chunk longest-row-chars" 5 (bytevector-u64-native-ref sum 72))
    (let ((flags (bytevector-u64-native-ref sum 80)))
      (test-assert "flag non-ascii" (logtest flags GM_CHUNK_FLAG_NON_ASCII))
      (test-assert "flag tabs" (logtest flags GM_CHUNK_FLAG_TABS))
      (test-assert "flag cr" (logtest flags GM_CHUNK_FLAG_CR))
      (test-assert "no raw bytes" (not (logtest flags GM_CHUNK_FLAG_RAW_BYTES))))
    ;; Char/UTF-16 boundaries:
    ;; offsets: 0:'a', 1:'\t', 2:'λ'(2..3), 4:'😀'(4..7), 8:'\r', 9:'\n', 10:'b'
    (test-assert "boundary 0" (gm-chunk-char-boundary? masks 0 11))
    (test-assert "boundary 2" (gm-chunk-char-boundary? masks 2 11))
    (test-assert "not boundary 3 (inside λ)" (not (gm-chunk-char-boundary? masks 3 11)))
    (test-assert "boundary 4" (gm-chunk-char-boundary? masks 4 11))
    (test-assert "not boundary 5 (inside 😀)" (not (gm-chunk-char-boundary? masks 5 11)))
    (test-assert "not boundary 6 (inside 😀)" (not (gm-chunk-char-boundary? masks 6 11)))
    (test-assert "not boundary 7 (inside 😀)" (not (gm-chunk-char-boundary? masks 7 11)))
    (test-assert "boundary 8" (gm-chunk-char-boundary? masks 8 11))
    (test-equal "valid split inside 😀 snaps back to 4"
                4 (gm-chunk-valid-split-offset masks 6 11))
    ;; Mid-surrogate UTF-16 lookup (u16=4 is low surrogate of 😀 at byte 4..7) clamps to byte 4
    (test-equal "utf16->byte 3 -> 4 (start of 😀)" 4 (gm-chunk-count->byte masks 1 3 11))
    (test-equal "utf16->byte 4 -> 4 (mid-surrogate clamps to start of 😀)"
                4 (gm-chunk-count->byte masks 1 4 11))
    (test-equal "utf16->byte 5 -> 8 ('\\r')" 8 (gm-chunk-count->byte masks 1 5 11))
    ;; Point round-trips
    (call-with-values (lambda () (gm-chunk-byte->point masks 10))
      (lambda (r c)
        (test-equal "byte 10 -> row 1" 1 r)
        (test-equal "byte 10 -> col 0" 0 c)))
    (test-equal "point (0, 999) clamps to newline at byte 9"
                9 (gm-chunk-point->byte masks 0 999 11))
    (test-equal "point (0, 6) inside 😀 clamps to byte 4"
                4 (gm-chunk-point->byte masks 0 6 11)))

  ;; Invalid raw bytes + embedded NUL
  (let ((raw #vu8(#x00 #xE2 #x82 #x20 #xFF #x80))
        (masks (make-bytevector GM_CHUNK_MASKS_LEN 0))
        (sum (make-bytevector 88 0)))
    (gm-chunk-analyze! raw masks sum)
    (test-equal "raw bytes length" 6 (bytevector-u64-native-ref sum 0))
    (test-equal "each raw byte counts as 1 char" 6 (bytevector-u64-native-ref sum 8))
    (test-equal "each raw byte counts as 1 utf16" 6 (bytevector-u64-native-ref sum 16))
    (test-assert "RAW_BYTES flag set"
                 (logtest (bytevector-u64-native-ref sum 80) GM_CHUNK_FLAG_RAW_BYTES))
    (do ((i 0 (+ i 1))) ((> i 6))
      (test-assert (format #f "raw byte boundary ~a" i)
                   (gm-chunk-char-boundary? masks i 6))))

  ;; Boundary at 64-bit word seam (bit 63 -> bit 64)
  (let* ((s (string-append (make-string 62 #\a) "😀" (make-string 60 #\b) "\n"))
         (bv (string->utf8 s)) ; 62 + 4 + 60 + 1 = 127 bytes; 😀 spans bytes 62..65!
         (masks (make-bytevector GM_CHUNK_MASKS_LEN 0))
         (sum (make-bytevector 88 0)))
    (gm-chunk-analyze! bv masks sum)
    (test-equal "127B crossing lo/hi seam bytes" 127 (bytevector-u64-native-ref sum 0))
    (test-equal "127B crossing lo/hi seam chars" 124 (bytevector-u64-native-ref sum 8))
    (test-equal "127B crossing lo/hi seam utf16" 125 (bytevector-u64-native-ref sum 16))
    ;; 😀 starts at 62, so utf16 low-surrogate bit is 64 (bit 0 of hi!)
    (test-equal "utf16->byte 62 -> 62" 62 (gm-chunk-count->byte masks 1 62 127))
    (test-equal "utf16->byte 63 -> 62 (mid-surrogate across lo/hi seam)"
                62 (gm-chunk-count->byte masks 1 63 127))
    (test-equal "utf16->byte 64 -> 66" 66 (gm-chunk-count->byte masks 1 64 127))
    (test-equal "char->byte 63 -> 66" 66 (gm-chunk-count->byte masks 0 63 127)))

  ;; Multi-block 128B sub-block seam: 300B chunk with 4-byte 😀 straddling bytes 126..129
  (let* ((s (string-append (make-string 126 #\a) "😀" (make-string 169 #\b) "\n"))
         (bv (string->utf8 s)) ; 126 + 4 + 169 + 1 = 300 bytes -> 3 mask blocks (240 B)
         (masks (make-bytevector (* 3 GM_CHUNK_BLOCK_MASKS_LEN) 0))
         (sum (make-bytevector 88 0)))
    (gm-chunk-analyze! bv masks sum)
    (test-equal "300B multi-block bytes" 300 (bytevector-u64-native-ref sum 0))
    (test-equal "300B multi-block chars" 297 (bytevector-u64-native-ref sum 8))
    (test-equal "300B multi-block utf16" 298 (bytevector-u64-native-ref sum 16))
    ;; 😀 starts at 126, so its utf16 low-surrogate bit is 128 (bit 0 of block[1]!)
    (test-equal "multi-block utf16->byte 126 -> 126" 126 (gm-chunk-count->byte masks 1 126 300))
    (test-equal "multi-block utf16->byte 127 -> 126 (mid-surrogate across block seam)"
                126 (gm-chunk-count->byte masks 1 127 300))
    (test-equal "multi-block utf16->byte 128 -> 130" 130 (gm-chunk-count->byte masks 1 128 300))
    (test-equal "multi-block char->byte 127 -> 130" 130 (gm-chunk-count->byte masks 0 127 300))
    (test-equal "multi-block valid split inside 😀 at 128 snaps back to 126"
                126 (gm-chunk-valid-split-offset masks 128 300))))

;;; ============================================================================
;;; Group 2: Generic B+ SumTree Invariants
;;; ============================================================================

(test-group "sumtree-generic"
  (let* ((int-spec (make-sumtree-spec
                    #:empty-summary 0
                    #:add-summary +
                    #:item-summary identity))
         (empty (sumtree-empty int-spec)))
    (test-assert "empty?" (sumtree-empty? empty))
    (test-equal "empty summary" 0 (sumtree-summary empty))
    (test-equal "empty height" 0 (sumtree-height empty))
    (test-assert "empty invariants" (sumtree-check-invariants! empty))

    ;; Bulk construction across sizes 1..1500
    (for-each
     (lambda (n)
       (let* ((xs (let loop ((i 1) (acc '()))
                    (if (> i n) (reverse acc) (loop (+ i 1) (cons i acc)))))
              (t (sumtree-from-list int-spec xs)))
         (test-assert (format #f "invariants n=~a" n) (sumtree-check-invariants! t))
         (test-equal (format #f "count n=~a" n) n (sumtree-item-count t))
         (test-equal (format #f "sum n=~a" n) (/ (* n (+ n 1)) 2) (sumtree-summary t))
         (test-equal (format #f "roundtrip n=~a" n) xs (sumtree->list t))))
     '(1 5 6 12 13 18 19 72 150 500 1500))

    ;; Sequential push, push-front, split, concat
    (let* ((t1 (let loop ((i 1) (t empty))
                 (if (> i 300) t (loop (+ i 1) (sumtree-push t i)))))
           (t2 (let loop ((i 300) (t empty))
                 (if (< i 1) t (loop (- i 1) (sumtree-push-front t i))))))
      (test-assert "push invariants" (sumtree-check-invariants! t1))
      (test-assert "push-front invariants" (sumtree-check-invariants! t2))
      (test-equal "push == push-front" (sumtree->list t1) (sumtree->list t2))
      ;; Split at every 17th cumulative sum and re-concat
      (let loop ((target 0))
        (when (<= target (sumtree-summary t1))
          (call-with-values
            (lambda ()
              (sumtree-split-at t1 (lambda (s) (> s target))))
            (lambda (l r)
              (test-assert "split left inv" (sumtree-check-invariants! l))
              (test-assert "split right inv" (sumtree-check-invariants! r))
              (let ((joined (sumtree-concat l r)))
                (test-assert "rejoined inv" (sumtree-check-invariants! joined))
                (test-equal "rejoined sum" (sumtree-summary t1) (sumtree-summary joined))
                (test-equal "rejoined list" (sumtree->list t1) (sumtree->list joined)))))
          (loop (+ target 1000)))))))

;;; ============================================================================
;;; Group 3: <text-summary> Monoid Associativity (INV-R3)
;;; ============================================================================

(test-group "text-summary-monoid"
  (let* ((rng (make-prng 42))
         (samples (vector "" "\n" "\n\n" "a" "hello" "abc\ndef" "abcdef\nx" "x\nabcdef"
                          "a\tb\tc\n" "λ😀€\n日本語\n" "short\nmedium\nlonger line\n"
                          "\r\n\r\n" "equal\nlines\nequal")))
    ;; Two-sided identity
    (do ((i 0 (+ i 1))) ((>= i (vector-length samples)))
      (let ((s (rope-summary (string->rope (vector-ref samples i)))))
        (test-assert "left identity"
                     (text-summary=? (text-summary-add %empty-text-summary s) s))
        (test-assert "right identity"
                     (text-summary=? (text-summary-add s %empty-text-summary) s))))
    ;; 200 random 3-way associativity checks
    (let ((ok-count 0))
      (do ((i 0 (+ i 1))) ((>= i 200))
        (let* ((a (vector-ref samples (rng (vector-length samples))))
               (b (vector-ref samples (rng (vector-length samples))))
               (c (vector-ref samples (rng (vector-length samples))))
               (sa (rope-summary (string->rope a)))
               (sb (rope-summary (string->rope b)))
               (sc (rope-summary (string->rope c)))
               (lhs (text-summary-add (text-summary-add sa sb) sc))
               (rhs (text-summary-add sa (text-summary-add sb sc)))
               (direct (rope-summary (string->rope (string-append a b c)))))
          (when (and (text-summary=? lhs rhs)
                     (text-summary=? lhs direct))
            (set! ok-count (+ ok-count 1)))))
      (test-equal "200/200 3-way associativity & concat parity" 200 ok-count))))

;;; ============================================================================
;;; Group 4: Rope UTF-8 Edge Cases, Raw-Byte Healing & Boundary Safety
;;; ============================================================================

(test-group "rope-utf8-and-raw-bytes"
  ;; Empty rope
  (test-assert "rope-empty?" (rope-empty? rope-empty))
  (test-equal "empty bytes" 0 (rope-byte-length rope-empty))
  (test-equal "empty lines" 1 (rope-line-count rope-empty))
  (test-equal "empty -> string" "" (rope->string rope-empty))

  ;; Splitting mid-valid-UTF-8 raises &assertion (INV-E2)
  (let ((r (string->rope "aλ😀z")))
    (test-assert "valid boundary 0" (rope-valid-char-boundary? r 0))
    (test-assert "valid boundary 1" (rope-valid-char-boundary? r 1))
    (test-assert "invalid boundary 2 (inside λ)" (not (rope-valid-char-boundary? r 2)))
    (test-assert "valid boundary 3" (rope-valid-char-boundary? r 3))
    (test-assert "invalid boundary 5 (inside 😀)" (not (rope-valid-char-boundary? r 5)))
    (test-assert "rope-insert mid-λ raises assertion"
                 (raises-assertion? (lambda () (rope-insert r 2 "x"))))
    (test-assert "rope-delete mid-😀 raises assertion"
                 (raises-assertion? (lambda () (rope-delete r 3 5))))
    (test-assert "rope-slice mid-😀 raises assertion"
                 (raises-assertion? (lambda () (rope-slice r 0 6)))))

  ;; Raw invalid bytes remain editable byte-by-byte AND heal when completed across seam!
  (let* ((prefix (make-bytevector 520 65)) ; 520 'A's (>= GM_CHUNK_MIN_BYTES)
         (part1 (bv-concat prefix #vu8(#xE2 #x82))) ; incomplete '€' at end of chunk
         (part2 (bv-concat #vu8(#xAC) (make-bytevector 520 66))) ; completion byte + 520 'B's
         (r1 (bytevector->rope part1))
         (r2 (bytevector->rope part2)))
    (test-assert "r1 has raw bytes" (rope-has-raw-bytes? r1))
    (test-assert "r2 has raw bytes" (rope-has-raw-bytes? r2))
    (let ((healed (rope-concat r1 r2)))
      (test-assert "healed rope invariants" (rope-check-invariants! healed))
      (test-assert "healed has NO raw bytes" (not (rope-has-raw-bytes? healed)))
      (test-equal "healed char count = 520 + 1 + 520" 1041 (rope-char-length healed))
      (test-equal "healed strict UTF-8 decode"
                  (string-append (make-string 520 #\A) "€" (make-string 520 #\B))
                  (ok-value (rope->string healed #:lossy? #f)))))

  ;; Embedded NUL preservation
  (let* ((bv #vu8(97 0 98 0 10 99 0))
         (r (bytevector->rope bv)))
    (test-equal "embedded NUL round-trip" bv (rope->bytevector r))
    (test-equal "embedded NUL lines" 2 (rope-line-count r))
    (test-equal "embedded NUL chars" 7 (rope-char-length r))))

;;; ============================================================================
;;; Group 5: Multi-Chunk Coordinates, Lines & 10,000-Op Oracle Fuzz
;;; ============================================================================

(test-group "rope-oracle-fuzz"
  ;; Long single line spanning multiple 1024B chunks
  (let* ((long-line (string-append (make-string 600 #\a) "λ" (make-string 600 #\b)
                                   "😀" (make-string 600 #\c) "\nsecond\nthird"))
         (r (string->rope long-line)))
    (test-assert "multi-chunk line invariants" (rope-check-invariants! r))
    (test-equal "line count" 3 (rope-line-count r))
    (test-equal "line 0 text"
                (string-append (make-string 600 #\a) "λ" (make-string 600 #\b)
                               "😀" (make-string 600 #\c))
                (rope-line->string r 0))
    (test-equal "line 1 text" "second" (rope-line->string r 1))
    (test-equal "line 2 text" "third" (rope-line->string r 2))
    ;; Overshoot column clamps to line 0's '\n'
    (call-with-values (lambda () (rope-line-byte-range r 0))
      (lambda (_s e)
        (test-equal "point->byte column overshoot clamps to line end"
                    e (rope-point->byte r 0 999999))))
    ;; Exhaustive byte <-> point <-> char <-> utf16 round-trip on every char boundary
    (let ((total (rope-byte-length r))
          (bv (rope->bytevector r))
          (checked 0))
      (do ((b 0 (+ b 1))) ((> b total))
        (when (rope-valid-char-boundary? r b)
          (call-with-values (lambda () (rope-byte->point r b))
            (lambda (row col)
              (let ((exp (flat-byte->point bv b)))
                (unless (and (= row (car exp)) (= col (cdr exp)))
                  (error "byte->point mismatch" b row col exp))
                (unless (= (rope-point->byte r row col) b)
                  (error "point->byte round-trip mismatch" b row col)))))
          (let ((c (rope-byte->char r b))
                (u (rope-byte->utf16 r b)))
            (unless (= (rope-char->byte r c) b)
              (error "char->byte round-trip mismatch" b c))
            (unless (= (rope-utf16->byte r u) b)
              (error "utf16->byte round-trip mismatch" b u)))
          (set! checked (+ checked 1))))
      (test-equal "all char boundaries verified" (+ (rope-char-length r) 1) checked)))

  ;; 10,000-op deterministic PRNG edit + delta + chunk-index oracle fuzz
  (let* ((rng (make-prng #x123456789ABCDEF))
         (fragments (vector "hello " "world\n" "λx." "😀\n" "\tindent\n"
                            (make-string 75 #\x)
                            (make-string 1300 #\z)
                            (string-append (make-string 40 #\a) "\n" (make-string 40 #\b))
                            ""))
         (r (string->rope "initial buffer content\nline 2\n"))
         (flat (rope->bytevector r))
         (ops 10000)
         (delta-ok 0))
    (do ((step 0 (+ step 1))) ((>= step ops))
      (let* ((len (bytevector-length flat))
             (kind (rng 3))
             (p1 (if (= len 0) 0 (rng (+ len 1))))
             ;; Align p1 to a valid UTF-8 boundary
             (p1 (let align ((b p1))
                   (if (rope-valid-char-boundary? r b) b (align (- b 1)))))
             (max-del (min 1500 (- len p1)))
             (p2 (if (= kind 0)
                     p1
                     (let align ((b (+ p1 (if (= max-del 0) 0 (rng (+ max-del 1))))))
                       (if (rope-valid-char-boundary? r b) b (align (- b 1))))))
             (ins-str (if (= kind 1)
                          ""
                          (vector-ref fragments (rng (vector-length fragments)))))
             (ins-bv (string->utf8 ins-str))
             (exp-start-pt (flat-byte->point flat p1))
             (exp-old-end-pt (flat-byte->point flat p2))
             (new-flat (flat-replace flat p1 p2 ins-bv))
             (exp-new-end-byte (+ p1 (bytevector-length ins-bv)))
             (exp-new-end-pt (flat-byte->point new-flat exp-new-end-byte)))
        (call-with-values (lambda () (rope-replace/delta r p1 p2 ins-str))
          (lambda (new-r delta)
            (when (and (= (rope-edit-delta-start-byte delta) p1)
                       (= (rope-edit-delta-old-end-byte delta) p2)
                       (= (rope-edit-delta-new-end-byte delta) exp-new-end-byte)
                       (equal? (rope-edit-delta-start-point delta) exp-start-pt)
                       (equal? (rope-edit-delta-old-end-point delta) exp-old-end-pt)
                       (equal? (rope-edit-delta-new-end-point delta) exp-new-end-pt))
              (set! delta-ok (+ delta-ok 1)))
            (set! r new-r)
            (set! flat new-flat)))
        (when (= (modulo step 500) 0)
          (rope-check-invariants! r)
          (unless (bytevector=? (rope->bytevector r) flat)
            (error "rope diverged from flat oracle at step" step)))))
    (test-equal "10000/10000 exact <rope-edit-delta> oracle matches" ops delta-ok)
    (test-assert "final rope invariants" (rope-check-invariants! r))
    (test-assert "final rope matches flat oracle" (bytevector=? (rope->bytevector r) flat))
    ;; Verify lazy rope-chunk-index parity & caching
    (let ((idx1 (rope-chunk-index r))
          (idx2 (rope-chunk-index r)))
      (test-assert "chunk-index cached eq?" (eq? idx1 idx2))
      (let* ((cvec (car idx1))
             (ends (cdr idx1))
             (k (vector-length cvec))
             (rebuilt (make-bytevector (rope-byte-length r) 0)))
        (test-equal "ends length matches chunks length" k (u32vector-length ends))
        (let loop ((i 0) (prev 0))
          (when (< i k)
            (let* ((cbv (vector-ref cvec i))
                   (clen (bytevector-length cbv))
                   (end-b (u32vector-ref ends i)))
              (unless (= end-b (+ prev clen))
                (error "chunk-index cumulative end mismatch" i end-b prev clen))
              (bytevector-copy! cbv 0 rebuilt prev clen)
              (loop (+ i 1) end-b))))
        (test-assert "chunk-index reconstructs exact bytes" (bytevector=? rebuilt flat))))))

;;; ============================================================================
;;; Group 6: (guixmacs inspect) Describers for M1A Records
;;; ============================================================================

(test-group "rope-inspect-describers"
  (let* ((img (make-live-image))
         (r (string->rope "hello\nworld\nλ😀"))
         (ref (image-register-object! img r))
         (dres (describe-object img (object-ref-id ref))))
    (test-assert "describe rope ok" (ok? dres))
    (let ((desc (ok-value dres)))
      (test-equal "rope desc kind" 'rope (description-kind desc))
      (test-equal "rope desc meta bytes" (rope-byte-length r)
                  (assq-ref (description-meta desc) 'bytes))
      (test-equal "rope desc meta lines" 3
                  (assq-ref (description-meta desc) 'lines))
      ;; Drill into 'summary and 'sumtree slots
      (let ((sres (inspect-slot img (object-ref-id ref) 'summary))
            (tres (inspect-slot img (object-ref-id ref) 'sumtree)))
        (test-assert "inspect summary slot ok" (ok? sres))
        (test-equal "summary slot kind" 'text-summary (description-kind (ok-value sres)))
        (test-assert "inspect sumtree slot ok" (ok? tres))
        (test-equal "sumtree slot kind" 'sumtree (description-kind (ok-value tres)))))))

(finish-test-suite! "guixmacs-rope")
