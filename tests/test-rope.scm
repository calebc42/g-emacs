;;; guixmacs --- Milestone 1A SRFI-64 unit & property tests for SumTree & Rope
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-4)
             (srfi srfi-11)
             (srfi srfi-13)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 exceptions)
             (ice-9 threads)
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
    ;; Point round-trips (packed fixnum: (row << 11) | col)
    (let* ((pk (gm-chunk-byte->point masks 10))
           (r (ash pk -11))
           (c (logand pk #x7FF)))
      (test-equal "byte 10 -> row 1" 1 r)
      (test-equal "byte 10 -> col 0" 0 c))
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
  (let* ((rng (make-prng (derive-seed (test-seed) 'monoid)))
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
      (test-assert "healed rope invariants" (rope-check-invariants! healed #:deep? #t))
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
    (test-assert "multi-chunk line invariants" (rope-check-invariants! r #:deep? #t))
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

  ;; 10,000-op environment-seeded PRNG edit + delta + chunk-index oracle fuzz (T2/G9)
  (call-with-seed-iterations
   "rope-oracle-fuzz"
   (lambda (iter-seed iter-idx)
     (let* ((rng (make-prng (derive-seed iter-seed 'rope-oracle)))
            (fragments (vector "hello " "world\n" "λx." "😀\n" "\tindent\n"
                               (make-string 75 #\x)
                               (make-string 1300 #\z)
                               (string-append (make-string 40 #\a) "\n" (make-string 40 #\b))
                               ""))
            (init-str "initial buffer content\nline 2\n")
            (ops (test-operations 10000))
            (op-vec (make-vector ops #f))
            (r (string->rope init-str))
            (flat (rope->bytevector r))
            (delta-ok 0)
            (noop-eq-failures 0)
            (failed-at #f))
       (define (replay-rope-ops-ok? cand-ops)
         (let ((cr (string->rope init-str))
               (cf (string->utf8 init-str))
               (ok? #t))
           (rope-chunk-index cr)
           (let loop ((rest cand-ops) (s 0))
             (cond
              ((not ok?) #f)
              ((null? rest)
               (and (false-if-exception (rope-check-invariants! cr #:deep? #t))
                    (bytevector=? (rope->bytevector cr) cf)))
              (else
               (let* ((op (car rest))
                      (kind (vector-ref op 0))
                      (raw-p1 (vector-ref op 1))
                      (raw-del (vector-ref op 2))
                      (ins-str (vector-ref op 3))
                      (ins-bv (string->utf8 ins-str))
                      (len (bytevector-length cf))
                      (p1 (rope-clip-offset cr (min raw-p1 len) 'left))
                      (p2 (if (= kind 0)
                              p1
                              (rope-clip-offset cr (min (+ p1 raw-del) len) 'left)))
                      (exp-start-pt (flat-byte->point cf p1))
                      (exp-old-end-pt (flat-byte->point cf p2))
                      (new-cf (flat-replace cf p1 p2 ins-bv))
                      (exp-new-end-byte (+ p1 (bytevector-length ins-bv)))
                      (exp-new-end-pt (flat-byte->point new-cf exp-new-end-byte)))
                 (call-with-values (lambda () (rope-replace/delta cr p1 p2 ins-str))
                   (lambda (new-r delta)
                     (when (or (and (= p1 p2) (= (bytevector-length ins-bv) 0)
                                    (not (eq? new-r cr)))
                               (not (= (rope-edit-delta-start-byte delta) p1))
                               (not (= (rope-edit-delta-old-end-byte delta) p2))
                               (not (= (rope-edit-delta-new-end-byte delta) exp-new-end-byte))
                               (not (equal? (rope-edit-delta-start-point delta) exp-start-pt))
                               (not (equal? (rope-edit-delta-old-end-point delta) exp-old-end-pt))
                               (not (equal? (rope-edit-delta-new-end-point delta) exp-new-end-pt)))
                       (set! ok? #f))
                     (set! cr new-r)
                     (set! cf new-cf)))
                 (loop (cdr rest) (+ s 1))))))))
       (rope-chunk-index r)
       (do ((step 0 (+ step 1))) ((or (>= step ops) failed-at))
         (let* ((len (bytevector-length flat))
                (kind (rng 3))
                (raw-p1 (if (= len 0) 0 (rng (+ len 1))))
                ;; Align p1 to a valid UTF-8 boundary in O(log N) (H4)
                (p1 (rope-clip-offset r raw-p1 'left))
                (max-del (min 1500 (- len p1)))
                (raw-del (if (= max-del 0) 0 (rng (+ max-del 1))))
                (p2 (if (= kind 0)
                        p1
                        (rope-clip-offset r (+ p1 raw-del) 'left)))
                (ins-str (if (= kind 1)
                             ""
                             (vector-ref fragments (rng (vector-length fragments)))))
                (ins-bv (string->utf8 ins-str))
                (exp-start-pt (flat-byte->point flat p1))
                (exp-old-end-pt (flat-byte->point flat p2))
                (new-flat (flat-replace flat p1 p2 ins-bv))
                (exp-new-end-byte (+ p1 (bytevector-length ins-bv)))
                (exp-new-end-pt (flat-byte->point new-flat exp-new-end-byte)))
           (vector-set! op-vec step (vector kind p1 (- p2 p1) ins-str))
           (call-with-values (lambda () (rope-replace/delta r p1 p2 ins-str))
             (lambda (new-r delta)
               (when (and (= p1 p2) (= (bytevector-length ins-bv) 0)
                          (not (eq? new-r r)))
                 (set! noop-eq-failures (+ noop-eq-failures 1)))
               (if (and (= (rope-edit-delta-start-byte delta) p1)
                        (= (rope-edit-delta-old-end-byte delta) p2)
                        (= (rope-edit-delta-new-end-byte delta) exp-new-end-byte)
                        (equal? (rope-edit-delta-start-point delta) exp-start-pt)
                        (equal? (rope-edit-delta-old-end-point delta) exp-old-end-pt)
                        (equal? (rope-edit-delta-new-end-point delta) exp-new-end-pt))
                   (set! delta-ok (+ delta-ok 1))
                   (set! failed-at step))
               (set! r new-r)
               (set! flat new-flat)))
           (when (= (modulo step 500) 495)
             ;; Seed materialized index 5 steps before checkpoint so deep invariant
             ;; checks exercise unmaterialized multi-op 'splice recipe chains.
             (rope-chunk-index r))
           (when (and (not failed-at) (= (modulo step 500) 0))
             (unless (and (false-if-exception (rope-check-invariants! r #:deep? #t))
                          (begin
                            (when (= (modulo step 1000) 0)
                              (rope-chunk-index r))
                            (false-if-exception (rope-check-invariants! r #:deep? #t)))
                          (bytevector=? (rope->bytevector r) flat))
               (set! failed-at step)))))
       (when failed-at
         (let* ((prefix (vector->list (vector-copy op-vec 0 (+ failed-at 1))))
                (shrunk (shrink-failing-ops
                         prefix
                         (lambda (cand) (not (replay-rope-ops-ok? cand))))))
           (report-shrunk-ops! "rope-oracle-fuzz" iter-seed (length prefix) shrunk)))
       (test-equal (format #f "rope oracle iter ~a: exact <rope-edit-delta> matches" iter-idx)
         ops delta-ok)
       (test-equal (format #f "rope oracle iter ~a: no-op edits preserve rope eq? (H2)" iter-idx)
         0 noop-eq-failures)
       (test-assert (format #f "rope oracle iter ~a: final rope invariants" iter-idx)
         (and (not failed-at) (rope-check-invariants! r #:deep? #t)))
       (test-assert (format #f "rope oracle iter ~a: final rope matches flat oracle" iter-idx)
         (bytevector=? (rope->bytevector r) flat))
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
           (test-assert "chunk-index reconstructs exact bytes" (bytevector=? rebuilt flat))))))))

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

;;; ============================================================================
;;; Group 7: Slice H2 C11 Chunk & Lossless File Reader Adversarial Tests
;;; ============================================================================

(test-group "h2-c11-chunk-and-file-reader"
  (define (raises-any-error? thunk)
    (guard (ex (else #t))
      (thunk)
      #f))

  ;; C-14: gm-chunk-analyze! rejects aliased bytevectors
  (let ((bv80 (make-bytevector GM_CHUNK_BLOCK_MASKS_LEN 65))
        (bv88 (make-bytevector 88 65))
        (masks80 (make-bytevector GM_CHUNK_BLOCK_MASKS_LEN 0))
        (sum88 (make-bytevector 88 0)))
    (test-assert "gm-chunk-analyze! rejects bytes==masks aliasing (C-14)"
      (raises-any-error? (lambda () (gm-chunk-analyze! bv80 bv80 sum88))))
    (test-assert "gm-chunk-analyze! rejects bytes==summary aliasing (C-14)"
      (raises-any-error? (lambda () (gm-chunk-analyze! bv88 masks80 bv88)))))

  ;; C-14: Crafted all-0xFF masks clamp returned byte offsets to chunk_len
  (let ((bad-masks (make-bytevector GM_CHUNK_BLOCK_MASKS_LEN #xFF)))
    (test-assert "gm-chunk-point->byte clamps crafted masks to chunk_len (C-14)"
      (<= (gm-chunk-point->byte bad-masks 50 99 10) 10))
    (test-assert "gm-chunk-count->byte (chars) clamps crafted masks to chunk_len (C-14)"
      (<= (gm-chunk-count->byte bad-masks 0 50 10) 10))
    (test-assert "gm-chunk-count->byte (utf16) clamps crafted masks to chunk_len (C-14)"
      (<= (gm-chunk-count->byte bad-masks 1 50 10) 10)))

  ;; C-07: Single-pass gm-rope-chunk-bytevector > 256 chunks (heap cuts[] realloc path)
  (let* ((big (make-bytevector (* 300 1024) 97))
         (pair (gm-rope-chunk-bytevector big))
         (cvec (car pair))
         (k (vector-length cvec))
         (rebuilt (make-bytevector (bytevector-length big) 0)))
    (test-assert "300 KiB chunking produces > 256 chunks (heap cuts[] path)" (> k 256))
    (let loop ((i 0) (off 0))
      (when (< i k)
        (let* ((c (vector-ref cvec i))
               (clen (bytevector-length c)))
          (bytevector-copy! c 0 rebuilt off clen)
          (loop (+ i 1) (+ off clen)))))
    (test-assert "single-pass >256 chunking reconstructs exact 300 KiB bytes (C-07)"
      (bytevector=? rebuilt big)))

  ;; S-05 C leaf: gm-read-regular-file-bounded lossless raw-byte path + directory/size checks
  (let* ((tmpdir (format #f "/tmp/guixmacs-h2-rawpath-~a" (getpid)))
         (_ (mkdir tmpdir))
         (raw-path (bv-concat (string->utf8 (string-append tmpdir "/raw-"))
                              #vu8(#xFF #x80)
                              (string->utf8 ".bin")))
         (payload #vu8(0 1 2 #xFE #xFF 10 65 66 67))
         (pool (gm-pool-create 1)))
    (dynamic-wind
      (lambda () #f)
      (lambda ()
        ;; Write non-UTF-8 raw-byte filename via C11 worker pool
        (gm-pool-submit-write-file! pool raw-path payload)
        (let wait ((tries 0))
          (let ((done (gm-pool-poll! pool)))
            (when (and (not done) (< tries 200))
              (usleep 5000)
              (wait (+ tries 1)))))
        (gm-pool-destroy! pool)
        ;; Read back losslessly via gm-read-regular-file-bounded
        (let ((got (gm-read-regular-file-bounded raw-path 4096)))
          (test-assert "gm-read-regular-file-bounded reads non-UTF-8 raw path losslessly (S-05)"
            (and (bytevector? got) (bytevector=? got payload))))
        ;; Reject oversize file with -GM_EFBIG
        (test-equal "gm-read-regular-file-bounded returns -EFBIG on oversize file (S-05)"
          (- GM_EFBIG) (gm-read-regular-file-bounded raw-path 4))
        ;; Reject directory with -GM_EINVAL
        (test-equal "gm-read-regular-file-bounded returns -EINVAL on directory (S-05)"
          (- GM_EINVAL) (gm-read-regular-file-bounded (string->utf8 tmpdir) 4096))
        ;; Missing file returns -GM_ENOENT
        (test-equal "gm-read-regular-file-bounded returns -ENOENT on missing file (S-05)"
          (- GM_ENOENT) (gm-read-regular-file-bounded
                         (string->utf8 (string-append tmpdir "/no-such-file")) 4096))
        ;; Embedded NUL in path rejected
        (test-assert "gm-read-regular-file-bounded rejects embedded NUL in path"
          (raises-any-error?
           (lambda () (gm-read-regular-file-bounded #vu8(47 116 109 112 0 97) 4096)))))
      (lambda ()
        (system* "rm" "-rf" tmpdir)))))

;;; ============================================================================
;;; Group 8: Slice H3 SumTree, Rope UTF-8 Seams, Atomic Masks & Lossless File
;;; ============================================================================

(test-group "h3-sumtree-rope-adversarial"
  ;; S-01: k=0 annihilation bidirectional cascade (both from-list and concat)
  (let* ((annihilate-spec
          (make-sumtree-spec
           #:empty-summary 0
           #:add-summary +
           #:item-summary identity
           #:coalesce-items (lambda (a b) (if (= (+ a b) 0) '() #f))))
         (t-empty (sumtree-from-list annihilate-spec '(1 2 -2 -1)))
         (t-left  (sumtree-from-list annihilate-spec '(5 1 2)))
         (t-right (sumtree-from-list annihilate-spec '(-2 -1 6)))
         (t-joined (sumtree-concat t-left t-right)))
    (test-assert "k=0 annihilation from-list collapses to empty (S-01)"
      (sumtree-empty? t-empty))
    (test-assert "k=0 annihilation from-list invariants"
      (sumtree-check-invariants! t-empty))
    (test-equal "k=0 annihilation concat cascades bidirectionally (S-01)"
      '(5 6) (sumtree->list t-joined))
    (test-assert "k=0 annihilation concat invariants"
      (sumtree-check-invariants! t-joined)))

  ;; S-01: k=3 expansion + leftward AND rightward cascade (both from-list and concat)
  (let* ((k3-spec
          (make-sumtree-spec
           #:empty-summary 0
           #:add-summary +
           #:item-summary identity
           #:coalesce-items
           (lambda (a b)
             (cond
              ((and (= a 100) (= b 100)) '(1 2 3))
              ((and (= a 1) (= b 1)) '(9))
              ((and (= a 3) (= b 3)) '(8))
              (else #f)))))
         (t-bulk (sumtree-from-list k3-spec '(1 100 100 3)))
         (t-cat  (sumtree-concat (sumtree-from-list k3-spec '(1 100))
                                 (sumtree-from-list k3-spec '(100 3)))))
    (test-equal "k=3 bidirectional cascade in sumtree-from-list (S-01)"
      '(9 2 8) (sumtree->list t-bulk))
    (test-assert "k=3 from-list invariants" (sumtree-check-invariants! t-bulk))
    (test-equal "k=3 bidirectional cascade in sumtree-concat (S-01)"
      '(9 2 8) (sumtree->list t-cat))
    (test-assert "k=3 concat invariants" (sumtree-check-invariants! t-cat)))

  ;; S-09: sumtree-for-each / sumtree-fold / sumtree-for-each-range procedure assertions
  (let ((empty-st (rope-sumtree rope-empty)))
    (test-assert "sumtree-for-each rejects non-procedure on empty tree (S-09)"
      (raises-assertion? (lambda () (sumtree-for-each 'not-a-proc empty-st))))
    (test-assert "sumtree-fold rejects non-procedure on empty tree (S-09)"
      (raises-assertion? (lambda () (sumtree-fold 'not-a-proc 0 empty-st))))
    (test-assert "sumtree-for-each-range rejects non-procedure on empty tree (S-09)"
      (raises-assertion? (lambda () (sumtree-for-each-range 'bad empty-st identity identity))))
    (test-assert "sumtree-for-each-range rejects non-procedure start-pred (S-09)"
      (raises-assertion? (lambda () (sumtree-for-each-range (lambda _ #f) empty-st 'bad identity))))
    (test-assert "sumtree-for-each-range rejects non-procedure end-pred (S-09)"
      (raises-assertion? (lambda () (sumtree-for-each-range (lambda _ #f) empty-st identity 'bad)))))

  ;; S-02: 2048B two-chunk raw-lead + continuation 3-way coalesce-chunks heals €
  (let* ((part1 (bv-concat (make-bytevector 1022 65) #vu8(#xE2 #x82))) ; 1024B
         (part2 (bv-concat #vu8(#xAC) (make-bytevector 1023 66)))      ; 1024B
         (r1 (bytevector->rope part1))
         (r2 (bytevector->rope part2))
         (healed (rope-concat r1 r2)))
    (test-assert "2048B 3-way seam concat satisfies invariants (S-02)"
      (rope-check-invariants! healed #:deep? #t))
    (test-assert "2048B 3-way seam concat heals € with zero raw bytes (S-02)"
      (not (rope-has-raw-bytes? healed)))
    (test-equal "2048B 3-way seam concat produces 3 balanced chunks"
      3 (sumtree-item-count (rope-sumtree healed)))
    (test-equal "2048B 3-way seam concat char count = 1022 + 1 + 1023"
      2046 (rope-char-length healed))
    (test-equal "2048B 3-way seam concat strict UTF-8 parity"
      (string-append (make-string 1022 #\A) "€" (make-string 1023 #\B))
      (ok-value (rope->string healed #:lossy? #f))))

  ;; S-03: Multi-chunk rope-replace/delta fast-path 3-byte seam guard heals €
  (let* ((c0 (bv-concat (make-bytevector 600 65) #vu8(#xE2 120 #x82))) ; 603B, 'x' at 601 (rel-end=clen-1)
         (c1 (bv-concat #vu8(#xAC) (make-bytevector 600 66)))          ; 601B
         (r (rope-concat (bytevector->rope c0) (bytevector->rope c1))))
    (test-assert "pre-edit rope has 2 chunks and raw bytes"
      (and (= (sumtree-item-count (rope-sumtree r)) 2)
           (rope-has-raw-bytes? r)))
    (call-with-values (lambda () (rope-replace/delta r 601 602 ""))
      (lambda (r2 _delta)
        (test-assert "post-edit rope satisfies invariants (S-03)"
          (rope-check-invariants! r2 #:deep? #t))
        (test-assert "deleting 'x' at rel-end=clen-1 heals € across seam (S-03)"
          (not (rope-has-raw-bytes? r2)))
        (test-equal "healed strict UTF-8 matches expected string (S-03)"
          (string-append (make-string 600 #\A) "€" (make-string 600 #\B))
          (ok-value (rope->string r2 #:lossy? #f))))))

  ;; S-07: Multi-thread concurrent lazy chunk-masks population on shared MVCC rope
  (let* ((big-str (string-concatenate (make-list 3000 "hello world λ😀 line\n")))
         (shared-rope (string->rope big-str))
         (total (rope-byte-length shared-rope))
         (errors (make-atomic-box 0))
         (threads
          (map (lambda (tid)
                 (call-with-new-thread
                  (lambda ()
                    (do ((k 0 (+ k 1))) ((>= k 400))
                      (let ((off (modulo (+ (* k 173) (* tid 97)) total)))
                        (call-with-values (lambda () (rope-byte->point shared-rope off))
                          (lambda (row col)
                            (unless (and (>= row 0) (>= col 0))
                              (atomic-box-set! errors (+ (atomic-box-ref errors) 1))))))))))
               '(0 1 2 3))))
    (for-each join-thread threads)
    (test-equal "4-thread concurrent lazy chunk-masks lookup has 0 errors (S-07)"
      0 (atomic-box-ref errors)))

  ;; S-05: Lossless rope-read-file on non-UTF-8 <os-path> + INV-E2 assertions
  (let* ((tmpdir (format #f "/tmp/guixmacs-h3-rope-read-~a" (getpid)))
         (_ (mkdir tmpdir))
         (raw-path (bv-concat (string->utf8 (string-append tmpdir "/lossless-"))
                              #vu8(#xFF #xFE)
                              (string->utf8 ".txt")))
         (os-p (bytevector->os-path raw-path))
         (payload (string->utf8 "hello λ😀\nline2\n"))
         (pool (gm-pool-create 1)))
    (dynamic-wind
      (lambda () #f)
      (lambda ()
        (gm-pool-submit-write-file! pool raw-path payload)
        (let wait ((tries 0))
          (let ((done (gm-pool-poll! pool)))
            (when (and (not done) (< tries 200))
              (usleep 5000)
              (wait (+ tries 1)))))
        (gm-pool-destroy! pool)
        (let ((res (rope-read-file os-p)))
          (test-assert "rope-read-file reads non-UTF-8 <os-path> losslessly (S-05)"
            (and (ok? res)
                 (bytevector=? (rope->bytevector (ok-value res)) payload))))
        (let ((big-res (rope-read-file os-p #:max-bytes 4)))
          (test-assert "rope-read-file returns (err GM_EFBIG) on oversize file (S-05)"
            (and (err? big-res)
                 (= (kernel-error-errno (err-error big-res)) GM_EFBIG))))
        (let ((dir-res (rope-read-file tmpdir)))
          (test-assert "rope-read-file returns (err GM_EINVAL) on directory (S-05)"
            (and (err? dir-res)
                 (= (kernel-error-errno (err-error dir-res)) GM_EINVAL))))
        (test-assert "rope-read-file rejects non-string/non-os-path (S-05)"
          (raises-assertion? (lambda () (rope-read-file 42))))
        (test-assert "rope-read-file rejects empty string path (S-05)"
          (raises-assertion? (lambda () (rope-read-file ""))))
        (test-assert "rope-read-file rejects NUL-containing string path (S-05)"
          (raises-assertion? (lambda () (rope-read-file "bad\x00path"))))
        (test-assert "rope-read-file rejects negative max-bytes (S-05)"
          (raises-assertion? (lambda () (rope-read-file tmpdir #:max-bytes -1)))))
      (lambda ()
        (system* "rm" "-rf" tmpdir)))))

;;; ============================================================================
;;; Group 8: Finding H2 — No-Op Edit Short-Circuit & Identity Preservation
;;; ============================================================================

(test-group "h2-rope-noop-identity"
  ;; Empty rope no-ops return rope-empty eq?
  (for-each
   (lambda (empty-rep)
     (call-with-values (lambda () (rope-replace/delta rope-empty 0 0 empty-rep))
       (lambda (new-r delta)
         (test-assert "H2 rope-empty no-op returns rope-empty eq?"
           (eq? new-r rope-empty))
         (test-equal "H2 rope-empty no-op delta bytes" 0 (rope-edit-delta-start-byte delta))
         (test-equal "H2 rope-empty no-op delta point" '(0 . 0) (rope-edit-delta-start-point delta)))))
   (list "" (make-bytevector 0) rope-empty))

  ;; Single-chunk & multi-chunk ropes preserve rope eq? and cached chunk-index eq?
  (let* ((r-small (string->rope "hello\nλ😀\nworld"))
         (r-multi (string->rope
                   (apply string-append (make-list 300 "abcdefghij\nλ😀\n")))))
    (test-assert "H2 multi-chunk fixture has > 4 chunks"
      (> (sumtree-item-count (rope-sumtree r-multi)) 4))
    (for-each
     (lambda (pair)
       (let* ((label (car pair))
              (r (cdr pair))
              (total (rope-byte-length r))
              (idx0 (rope-chunk-index r))
              (mid (rope-clip-offset r (quotient total 2) 'left)))
         (for-each
          (lambda (off)
            (let ((exp-pt (call-with-values (lambda () (rope-byte->point r off)) cons)))
              (for-each
               (lambda (empty-rep)
                 (call-with-values (lambda () (rope-replace/delta r off off empty-rep))
                   (lambda (new-r delta)
                     (test-assert (format #f "H2 ~a off=~a no-op preserves rope eq?" label off)
                       (eq? new-r r))
                     (test-assert (format #f "H2 ~a off=~a no-op preserves chunk-index eq?" label off)
                       (eq? (rope-chunk-index new-r) idx0))
                     (test-equal (format #f "H2 ~a off=~a no-op delta start/end" label off)
                       (list off off off exp-pt exp-pt exp-pt)
                       (list (rope-edit-delta-start-byte delta)
                             (rope-edit-delta-old-end-byte delta)
                             (rope-edit-delta-new-end-byte delta)
                             (rope-edit-delta-start-point delta)
                             (rope-edit-delta-old-end-point delta)
                             (rope-edit-delta-new-end-point delta))))))
               (list "" (make-bytevector 0) rope-empty))
              (test-assert (format #f "H2 ~a off=~a rope-replace no-op eq?" label off)
                (eq? (rope-replace r off off "") r))
              (test-assert (format #f "H2 ~a off=~a rope-insert no-op eq?" label off)
                (eq? (rope-insert r off "") r))
              (test-assert (format #f "H2 ~a off=~a rope-delete no-op eq?" label off)
                (eq? (rope-delete r off off) r))))
          (list 0 mid total))))
     (list (cons "small" r-small) (cons "multi" r-multi))))

  ;; Bounds, UTF-8 char-boundary, and replacement-type validation still enforced on no-op
  (let ((r-utf8 (string->rope "λ😀")))
    (test-assert "H2 rope-insert empty mid-λ still raises &assertion"
      (raises-assertion? (lambda () (rope-insert r-utf8 1 ""))))
    (test-assert "H2 rope-delete 0-len mid-😀 still raises &assertion"
      (raises-assertion? (lambda () (rope-delete r-utf8 4 4))))
    (test-assert "H2 rope-replace/delta negative offset no-op raises &assertion"
      (raises-assertion? (lambda () (rope-replace/delta r-utf8 -1 -1 ""))))
    (test-assert "H2 rope-replace/delta past-EOF offset no-op raises &assertion"
      (raises-assertion? (lambda () (rope-replace/delta r-utf8 7 7 ""))))
    (test-assert "H2 rope-replace/delta inverted range empty raises &assertion"
      (raises-assertion? (lambda () (rope-replace/delta r-utf8 2 0 ""))))
    (test-assert "H2 rope-replace/delta bad replacement type at 0..0 raises &assertion"
      (raises-assertion? (lambda () (rope-replace/delta r-utf8 0 0 123))))))

;;; ============================================================================
;;; Group 9: Finding H3 — Deep <chunk> Summary, Mask & Seam Invariant Checks
;;; ============================================================================

(test-group "h3-rope-deep-invariants"
  (let ((mk-chunk (@@ (guixmacs rope) %make-chunk))
        (mk-chunk-bv (@@ (guixmacs rope) make-chunk-from-bv))
        (mk-rope (@@ (guixmacs rope) %make-rope))
        (masks-box-of (@@ (guixmacs rope) %chunk-masks-box))
        (idx-box-of (@@ (guixmacs rope) %rope-chunk-index-box)))

    ;; Positive: empty rope
    (test-assert "H3 rope-empty passes #:deep? #t"
      (rope-check-invariants! rope-empty #:deep? #t))

    ;; Positive: multi-chunk lazy-mask rope mixing ASCII, tabs, CRLF, UTF-8, NUL & raw bytes
    ;; Verify #:deep? #t does NOT mutate lazy %chunk-masks-box from #f!
    (let* ((piece (bv-concat (string->utf8 "hello\tworld\r\nλ€😀\n")
                             #vu8(0 #x80 #xC0 #xE2 #x82 #x20 #xF0 #xFF)))
           (big-bv (apply bv-concat (make-list 140 piece)))
           (r-lazy (bytevector->rope big-bv))
           (first-ch (sumtree-first-item (rope-sumtree r-lazy))))
      (test-assert "H3 fixture is multi-chunk with raw bytes"
        (and (> (sumtree-item-count (rope-sumtree r-lazy)) 3)
             (rope-has-raw-bytes? r-lazy)))
      (test-assert "H3 lazy chunk starts with #f masks-box"
        (not (atomic-box-ref (masks-box-of first-ch))))
      (test-assert "H3 multi-chunk lazy raw-byte rope passes #:deep? #t"
        (rope-check-invariants! r-lazy #:deep? #t))
      (test-assert "H3 #:deep? #t leaves lazy chunk masks-box unmutated (#f)"
        (not (atomic-box-ref (masks-box-of first-ch))))
      ;; Materialize masks and chunk-index, then re-verify #:deep? #t
      (rope-byte->char r-lazy 10)
      (rope-chunk-index r-lazy)
      (test-assert "H3 lazy chunk masks-box materialized after query"
        (bytevector? (atomic-box-ref (masks-box-of first-ch))))
      (test-assert "H3 materialized masks + chunk-index pass #:deep? #t"
        (rope-check-invariants! r-lazy #:deep? #t)))

    ;; Positive: eager-mask chunk produced by single-chunk rope-replace (make-chunk-from-bv)
    (let* ((r-eager (rope-replace (string->rope "hello") 5 5 " λ😀\t\r\n"))
           (ch0 (sumtree-first-item (rope-sumtree r-eager))))
      (test-assert "H3 single-chunk edit chunk has eager masks-box"
        (bytevector? (atomic-box-ref (masks-box-of ch0))))
      (test-assert "H3 eager-mask rope passes #:deep? #t"
        (rope-check-invariants! r-eager #:deep? #t)))

    ;; Negative 1: Forged <text-summary> on a leaf chunk (passes #:deep? #f, caught by #:deep? #t)
    (let* ((valid-ch (mk-chunk-bv (string->utf8 "hello λ😀")))
           (s0 (chunk-summary valid-ch))
           (bad-sum (make-text-summary (text-summary-bytes s0)
                                       (+ (text-summary-chars s0) 1)
                                       (text-summary-utf16 s0)
                                       (text-summary-lines-row s0)
                                       (text-summary-lines-col-bytes s0)
                                       (text-summary-first-line-chars s0)
                                       (text-summary-last-line-chars s0)
                                       (text-summary-last-line-utf16 s0)
                                       (text-summary-longest-row s0)
                                       (text-summary-longest-row-chars s0)
                                       (text-summary-flags s0)))
           (bad-ch (mk-chunk (chunk-bytes valid-ch)
                             (make-atomic-box (chunk-masks valid-ch))
                             bad-sum))
           (bad-r (mk-rope (sumtree-push (sumtree-empty %rope-sumtree-spec) bad-ch)
                           (make-atomic-box #f))))
      (test-assert "H3 setup: forged summary passes shallow rope-check-invariants!"
        (rope-check-invariants! bad-r))
      (test-assert "H3 #:deep? #t catches forged chunk <text-summary>"
        (raises-assertion? (lambda () (rope-check-invariants! bad-r #:deep? #t)))))

    ;; Negative 2: Corrupted bit in cached %chunk-masks-box (passes #:deep? #f, caught by #:deep? #t)
    (let* ((valid-ch (mk-chunk-bv (string->utf8 "hello λ😀")))
           (good-m (chunk-masks valid-ch))
           (bad-m (bytevector-copy good-m)))
      (bytevector-u8-set! bad-m 0 (logxor (bytevector-u8-ref bad-m 0) 1))
      (let* ((bad-ch (mk-chunk (chunk-bytes valid-ch)
                               (make-atomic-box bad-m)
                               (chunk-summary valid-ch)))
             (bad-mask-r (mk-rope (sumtree-push (sumtree-empty %rope-sumtree-spec) bad-ch)
                                  (make-atomic-box #f))))
        (test-assert "H3 setup: flipped mask bit passes shallow rope-check-invariants!"
          (rope-check-invariants! bad-mask-r))
        (test-assert "H3 #:deep? #t catches flipped bit in cached masks"
          (raises-assertion? (lambda () (rope-check-invariants! bad-mask-r #:deep? #t))))))

    ;; Negative 3: Wrong-length bytevector in cached %chunk-masks-box (caught even shallow)
    (let* ((valid-ch (mk-chunk-bv (string->utf8 "short chunk")))
           (bad-ch (mk-chunk (chunk-bytes valid-ch)
                             (make-atomic-box (make-bytevector 160 0))
                             (chunk-summary valid-ch)))
           (bad-len-r (mk-rope (sumtree-push (sumtree-empty %rope-sumtree-spec) bad-ch)
                               (make-atomic-box #f))))
      (test-assert "H3 catches wrong-length cached masks bytevector"
        (raises-assertion? (lambda () (rope-check-invariants! bad-len-r)))))

    ;; Negative 4: Split UTF-8 '€' across chunk seam hidden by forged flags
    (let* ((left-bv (bv-concat (make-bytevector 520 65) #vu8(#xE2 #x82)))
           (right-bv (bv-concat #vu8(#xAC) (make-bytevector 520 66)))
           (left-real (mk-chunk-bv left-bv))
           (right-real (mk-chunk-bv right-bv))
           (ls0 (chunk-summary left-real))
           ;; Clear GM_CHUNK_FLAG_RAW_BYTES so chunk-ends-with-raw-lead? is fooled
           (forged-ls (make-text-summary (text-summary-bytes ls0)
                                         (text-summary-chars ls0)
                                         (text-summary-utf16 ls0)
                                         (text-summary-lines-row ls0)
                                         (text-summary-lines-col-bytes ls0)
                                         (text-summary-first-line-chars ls0)
                                         (text-summary-last-line-chars ls0)
                                         (text-summary-last-line-utf16 ls0)
                                         (text-summary-longest-row ls0)
                                         (text-summary-longest-row-chars ls0)
                                         0))
           (left-forged (mk-chunk left-bv (make-atomic-box #f) forged-ls))
           (split-tree (sumtree-push
                        (sumtree-push (sumtree-empty %rope-sumtree-spec) left-forged)
                        right-real))
           (split-r (mk-rope split-tree (make-atomic-box #f))))
      (test-assert "H3 setup: forged flags hide split UTF-8 seam from standalone sumtree-check-invariants!"
        (sumtree-check-invariants! split-tree #:summary=? text-summary=?))
      (test-assert "H3 #:deep? #t catches forged summary / split UTF-8 seam"
        (raises-assertion? (lambda () (rope-check-invariants! split-r #:deep? #t)))))

    ;; Negative 5: Corrupted cached %rope-chunk-index-box ends-u32
    (let* ((r-ok (string->rope "hello world"))
           (idx (rope-chunk-index r-ok))
           (bad-ends (u32vector 999))
           (bad-idx-r (mk-rope (rope-sumtree r-ok)
                               (make-atomic-box (cons (car idx) bad-ends)))))
      (test-assert "H3 catches corrupted cached rope-chunk-index ends-u32"
        (raises-assertion? (lambda () (rope-check-invariants! bad-idx-r))))
      ;; Verify clean rope-chunk-index-box is untouched
      (test-assert "H3 original rope chunk-index still clean"
        (and (pair? (atomic-box-ref (idx-box-of r-ok)))
             (rope-check-invariants! r-ok #:deep? #t))))))

;;; ============================================================================
;;; Group 10: Finding H4 — Public O(log N) Clip / Floor / Ceil Boundary APIs
;;; ============================================================================

(test-group "h4-rope-clip-and-boundaries"
  ;; 1. C11 gm-chunk-clip-offset edge cases (chunk-initial back==0, chunk-end, lo/hi & 128B seams)
  (let ((sum (make-bytevector 88 0)))
    ;; Chunk starting with 4-byte 😀 (0..3) + "hello" (4..8): dir=0 MUST snap to 0, dir=1 to 4!
    (let* ((bv (string->utf8 "😀hello"))
           (m (make-bytevector GM_CHUNK_BLOCK_MASKS_LEN 0)))
      (gm-chunk-analyze! bv m sum)
      (test-equal "H4 chunk-initial 😀 off=0 left -> 0" 0 (gm-chunk-clip-offset m 0 9 0))
      (test-equal "H4 chunk-initial 😀 off=1 left -> 0 (not 4!)" 0 (gm-chunk-clip-offset m 1 9 0))
      (test-equal "H4 chunk-initial 😀 off=2 left -> 0" 0 (gm-chunk-clip-offset m 2 9 0))
      (test-equal "H4 chunk-initial 😀 off=3 left -> 0" 0 (gm-chunk-clip-offset m 3 9 0))
      (test-equal "H4 chunk-initial 😀 off=1 right -> 4" 4 (gm-chunk-clip-offset m 1 9 1))
      (test-equal "H4 chunk-initial 😀 off=3 right -> 4" 4 (gm-chunk-clip-offset m 3 9 1))
      (test-equal "H4 chunk-initial 😀 off=4 left/right -> 4"
        '(4 4) (list (gm-chunk-clip-offset m 4 9 0) (gm-chunk-clip-offset m 4 9 1))))
    ;; Chunk ending with 4-byte 😀 (5..8)
    (let* ((bv (string->utf8 "hello😀"))
           (m (make-bytevector GM_CHUNK_BLOCK_MASKS_LEN 0)))
      (gm-chunk-analyze! bv m sum)
      (test-equal "H4 chunk-end 😀 off=6 left -> 5" 5 (gm-chunk-clip-offset m 6 9 0))
      (test-equal "H4 chunk-end 😀 off=8 left -> 5" 5 (gm-chunk-clip-offset m 8 9 0))
      (test-equal "H4 chunk-end 😀 off=6 right -> 9" 9 (gm-chunk-clip-offset m 6 9 1))
      (test-equal "H4 chunk-end 😀 off=8 right -> 9" 9 (gm-chunk-clip-offset m 8 9 1)))
    ;; 64-bit lo/hi word seam (62..65) & 128-byte sub-block seam (126..129)
    (let* ((bv64 (string->utf8 (string-append (make-string 62 #\a) "😀" (make-string 60 #\b) "\n")))
           (m64 (make-bytevector GM_CHUNK_BLOCK_MASKS_LEN 0))
           (bv128 (string->utf8 (string-append (make-string 126 #\a) "😀" (make-string 169 #\b) "\n")))
           (m128 (make-bytevector (* 3 GM_CHUNK_BLOCK_MASKS_LEN) 0)))
      (gm-chunk-analyze! bv64 m64 sum)
      (gm-chunk-analyze! bv128 m128 sum)
      (test-equal "H4 64-bit seam off=64 left -> 62" 62 (gm-chunk-clip-offset m64 64 127 0))
      (test-equal "H4 64-bit seam off=64 right -> 66" 66 (gm-chunk-clip-offset m64 64 127 1))
      (test-equal "H4 128B block seam off=128 left -> 126" 126 (gm-chunk-clip-offset m128 128 300 0))
      (test-equal "H4 128B block seam off=128 right -> 130" 130 (gm-chunk-clip-offset m128 128 300 1))))

  ;; 2. Exhaustive floor/ceil sandwich property across empty, single-chunk, multi-chunk & raw-byte ropes
  (define (verify-clip-sandwich label r)
    (let ((total (rope-byte-length r))
          (bad 0))
      (do ((off 0 (+ off 1))) ((> off (+ total 8)))
        (let* ((fl (rope-floor-char-boundary r off))
               (cl (rope-ceil-char-boundary r off))
               (cl-def (rope-clip-offset r off))
               (cl-l (rope-clip-offset r off 'left))
               (cl-r (rope-clip-offset r off 'right))
               (clamped (min off total)))
          (unless (and (= fl cl-def) (= fl cl-l) (= cl cl-r)
                       (rope-valid-char-boundary? r fl)
                       (rope-valid-char-boundary? r cl)
                       (<= fl clamped)
                       (<= clamped cl)
                       (if (>= off total)
                           (and (= fl total) (= cl total))
                           (eq? (= fl cl) (rope-valid-char-boundary? r off))))
            (set! bad (+ bad 1)))
          ;; Strictly no valid char boundary between fl and cl
          (do ((k (+ fl 1) (+ k 1))) ((>= k cl))
            (when (rope-valid-char-boundary? r k)
              (set! bad (+ bad 1))))))
      (test-equal (format #f "H4 exhaustive clip sandwich property: ~a" label) 0 bad)))

  (verify-clip-sandwich "rope-empty" rope-empty)
  (verify-clip-sandwich "single-chunk-utf8" (string->rope "😀aλ€\n\t\r\n𐍈"))
  (verify-clip-sandwich "raw-bytes-and-utf8"
                        (bytevector->rope
                         (bv-concat #vu8(0 #xFF #xE2 #x82)
                                    (string->utf8 "😀λ€")
                                    #vu8(#x80 #xF0 #xFF))))
  ;; Multi-chunk lazy rope: verify exact chunk-seam clip does NOT materialize lazy masks!
  (let* ((r-multi (string->rope
                   (apply string-append
                          (make-list 120 "😀helloλworld€\n"))))
         (masks-box-of (@@ (guixmacs rope) %chunk-masks-box))
         (ch0 (sumtree-first-item (rope-sumtree r-multi)))
         (seam-off (bytevector-length (chunk-bytes ch0)))
         (ch1 (let ((found #f) (idx 0))
                (sumtree-for-each (lambda (c)
                                    (when (= idx 1) (set! found c))
                                    (set! idx (+ idx 1)))
                                  (rope-sumtree r-multi))
                found)))
    (test-assert "H4 multi-chunk seam fixture has lazy chunk 1"
      (and (> (sumtree-item-count (rope-sumtree r-multi)) 2)
           (not (atomic-box-ref (masks-box-of ch1)))))
    (test-equal "H4 clip at exact chunk seam returns seam (left)"
      seam-off (rope-clip-offset r-multi seam-off 'left))
    (test-equal "H4 clip at exact chunk seam returns seam (right)"
      seam-off (rope-clip-offset r-multi seam-off 'right))
    (test-assert "H4 clipping at exact chunk seam keeps chunk 1 lazy (#f)"
      (not (atomic-box-ref (masks-box-of ch1))))
    (verify-clip-sandwich "multi-chunk-utf8" r-multi))

  ;; 3. Biased rope-point->byte & rope-clip-point (single-chunk and multi-chunk lines)
  (let ((r (string->rope "λ😀\nabc")))
    ;; Row 0: λ (0..2), 😀 (2..6), \n (6); Row 1: abc (7..10)
    (test-equal "H4 point->byte (0,1) default/left -> 0" 0 (rope-point->byte r 0 1))
    (test-equal "H4 point->byte (0,1) right -> 2" 2 (rope-point->byte r 0 1 'right))
    (test-equal "H4 point->byte (0,4) left -> 2" 2 (rope-point->byte r 0 4 'left))
    (test-equal "H4 point->byte (0,4) right -> 6" 6 (rope-point->byte r 0 4 'right))
    (test-equal "H4 point->byte (0,999) right clamps before \\n -> 6" 6 (rope-point->byte r 0 999 'right))
    (test-equal "H4 clip-point (0,1) left -> (0 . 0)"
      '(0 . 0) (call-with-values (lambda () (rope-clip-point r 0 1 'left)) cons))
    (test-equal "H4 clip-point (0,1) right -> (0 . 2)"
      '(0 . 2) (call-with-values (lambda () (rope-clip-point r 0 1 'right)) cons))
    (test-equal "H4 clip-point (0,4) left -> (0 . 2)"
      '(0 . 2) (call-with-values (lambda () (rope-clip-point r 0 4 'left)) cons))
    (test-equal "H4 clip-point (0,4) right -> (0 . 6)"
      '(0 . 6) (call-with-values (lambda () (rope-clip-point r 0 4 'right)) cons))
    (test-equal "H4 clip-point col overshoot -> (0 . 6)"
      '(0 . 6) (call-with-values (lambda () (rope-clip-point r 0 999 'right)) cons))
    (test-equal "H4 clip-point row overshoot -> EOF (1 . 3)"
      '(1 . 3) (call-with-values (lambda () (rope-clip-point r 99 5 'right)) cons)))

  ;; Multi-chunk single line with 😀 straddling chunk boundary region
  (let ((r-line (string->rope
                 (string-append (make-string 600 #\a) "😀" (make-string 600 #\b) "\nsecond"))))
    (test-equal "H4 multi-chunk line clip-point (0,602) left -> (0 . 600)"
      '(0 . 600) (call-with-values (lambda () (rope-clip-point r-line 0 602 'left)) cons))
    (test-equal "H4 multi-chunk line clip-point (0,602) right -> (0 . 604)"
      '(0 . 604) (call-with-values (lambda () (rope-clip-point r-line 0 602 'right)) cons))
    (test-equal "H4 multi-chunk line clip-point col overshoot -> (0 . 1204)"
      '(0 . 1204) (call-with-values (lambda () (rope-clip-point r-line 0 9999 'right)) cons)))

  ;; 4. INV-E2 &assertion validation
  (let ((r (string->rope "λ😀")))
    (test-assert "H4 rope-clip-offset rejects non-rope"
      (raises-assertion? (lambda () (rope-clip-offset "bad" 0 'left))))
    (test-assert "H4 rope-clip-offset rejects negative offset"
      (raises-assertion? (lambda () (rope-clip-offset r -1 'left))))
    (test-assert "H4 rope-clip-offset rejects non-integer offset"
      (raises-assertion? (lambda () (rope-clip-offset r 1.5 'left))))
    (test-assert "H4 rope-clip-offset rejects invalid bias"
      (raises-assertion? (lambda () (rope-clip-offset r 1 'center))))
    (test-assert "H4 rope-floor-char-boundary rejects negative offset"
      (raises-assertion? (lambda () (rope-floor-char-boundary r -1))))
    (test-assert "H4 rope-ceil-char-boundary rejects negative offset"
      (raises-assertion? (lambda () (rope-ceil-char-boundary r -1))))
    (test-assert "H4 rope-point->byte rejects invalid bias"
      (raises-assertion? (lambda () (rope-point->byte r 0 1 'middle))))
    (test-assert "H4 rope-clip-point rejects negative row"
      (raises-assertion? (lambda () (rope-clip-point r -1 0 'left))))
    (test-assert "H4 rope-clip-point rejects invalid bias"
      (raises-assertion? (lambda () (rope-clip-point r 0 1 'middle))))))

;;; ============================================================================
;;; Group 11: Finding P1 — Incremental Lazy Chunk-Index Splicing
;;; ============================================================================

(test-group "p1-incremental-chunk-index"
  (define (raises-any-error? thunk)
    (guard (ex (else #t))
      (thunk)
      #f))
  (let ((idx-box-of (@@ (guixmacs rope) %rope-chunk-index-box))
        (recipe? (@@ (guixmacs rope) chunk-index-recipe?))
        (mk-rope (@@ (guixmacs rope) %make-rope)))
    (define (idx-matches-rope? r idx)
      (and (pair? idx)
           (let* ((cvec (car idx))
                  (ends (cdr idx))
                  (k (vector-length cvec))
                  (total (rope-byte-length r))
                  (rebuilt (make-bytevector total 0)))
             (and (= k (sumtree-item-count (rope-sumtree r)))
                  (= (u32vector-length ends) k)
                  (let loop ((i 0) (prev 0))
                    (if (>= i k)
                        (and (= prev total)
                             (bytevector=? rebuilt (rope->bytevector r)))
                        (let* ((cbv (vector-ref cvec i))
                               (clen (bytevector-length cbv))
                               (end-b (u32vector-ref ends i)))
                          (and (= end-b (+ prev clen))
                               (begin
                                 (bytevector-copy! cbv 0 rebuilt prev clen)
                                 (loop (+ i 1) end-b))))))))))

    ;; 1. Non-indexed rope edits stay #f (zero overhead on unindexed ropes)
    (let* ((r-unindexed (string->rope
                         (apply string-append (make-list 320 "(define (f x) (+ x 1))\n"))))
           (r-fast (rope-replace r-unindexed 1000 1001 "Y"))
           (r-gen (rope-insert r-unindexed 1000 (make-string 2200 #\Z))))
      (test-assert "P1 unindexed fast-path edit keeps chunk-index-box #f"
        (not (atomic-box-ref (idx-box-of r-fast))))
      (test-assert "P1 unindexed general-path edit keeps chunk-index-box #f"
        (not (atomic-box-ref (idx-box-of r-gen)))))

    ;; 2. Indexed multi-chunk rope: fast 1->1, fast 1->2 split, general delete, general >1KiB paste
    (let* ((r0 (string->rope
                (apply string-append (make-list 400 "(define (fn x) (+ x 1234))\n"))))
           (idx0 (rope-chunk-index r0))
           (k0 (vector-length (car idx0))))
      (test-assert "P1 fixture has >= 10 chunks" (>= k0 10))

      ;; 2a. Fast-path 1->1 single-chunk replace
      (let ((r1 (rope-replace r0 4000 4001 "X")))
        (test-assert "P1 fast 1->1 edit produces lazy 'splice recipe"
          (recipe? (atomic-box-ref (idx-box-of r1))))
        (test-assert "P1 fast 1->1 recipe passes deep invariants"
          (rope-check-invariants! r1 #:deep? #t))
        (test-assert "P1 deep invariants remain observer-pure on 'splice recipe"
          (recipe? (atomic-box-ref (idx-box-of r1))))
        (let ((idx1 (rope-chunk-index r1)))
          (test-assert "P1 fast 1->1 materializes to cached pair"
            (pair? (atomic-box-ref (idx-box-of r1))))
          (test-assert "P1 fast 1->1 materialized index matches rope bytes"
            (idx-matches-rope? r1 idx1))
          (test-assert "P1 fast 1->1 materialized rope passes deep invariants"
            (rope-check-invariants! r1 #:deep? #t))))

      ;; 2b. Fast-path 1->2 chunk split (insert 700 bytes inside an ~800-1000B chunk)
      (let* ((ch4-start (u32vector-ref (cdr idx0) 3))
             (r2 (rope-insert r0 (+ ch4-start 100) (make-string 700 #\q))))
        (test-assert "P1 fast 1->2 split increases chunk count by 1"
          (= (sumtree-item-count (rope-sumtree r2)) (+ k0 1)))
        (test-assert "P1 fast 1->2 split produces lazy 'splice recipe"
          (recipe? (atomic-box-ref (idx-box-of r2))))
        (test-assert "P1 fast 1->2 split passes deep invariants observer-purely"
          (and (rope-check-invariants! r2 #:deep? #t)
               (recipe? (atomic-box-ref (idx-box-of r2)))))
        (let ((idx2 (rope-chunk-index r2)))
          (test-assert "P1 fast 1->2 split materialized index matches rope bytes"
            (idx-matches-rope? r2 idx2))
          (test-assert "P1 fast 1->2 materialized rope passes deep invariants"
            (rope-check-invariants! r2 #:deep? #t))))

      ;; 2c. General-path multi-chunk delete/coalesce
      (let ((r3 (rope-delete r0 3500 5200)))
        (test-assert "P1 general multi-chunk delete produces lazy 'splice recipe"
          (recipe? (atomic-box-ref (idx-box-of r3))))
        (test-assert "P1 general delete passes deep invariants observer-purely"
          (and (rope-check-invariants! r3 #:deep? #t)
               (recipe? (atomic-box-ref (idx-box-of r3)))))
        (let ((idx3 (rope-chunk-index r3)))
          (test-assert "P1 general delete materialized index matches rope bytes"
            (idx-matches-rope? r3 idx3))))

      ;; 2d. General-path large (> 1 KiB) paste
      (let ((r4 (rope-insert r0 4200 (make-string 2500 #\p))))
        (test-assert "P1 general >1KiB paste produces lazy 'splice recipe"
          (recipe? (atomic-box-ref (idx-box-of r4))))
        (test-assert "P1 general >1KiB paste passes deep invariants observer-purely"
          (and (rope-check-invariants! r4 #:deep? #t)
               (recipe? (atomic-box-ref (idx-box-of r4)))))
        (let ((idx4 (rope-chunk-index r4)))
          (test-assert "P1 general >1KiB paste materialized index matches rope bytes"
            (idx-matches-rope? r4 idx4))))

      ;; 2e. Whole-rope replacement with existing <rope> does NOT clobber replacement's box
      (let* ((other (string->rope "replacement rope content"))
             (other-idx (rope-chunk-index other))
             (r-rep (rope-replace r0 0 (rope-byte-length r0) other)))
        (test-assert "P1 whole-rope replacement preserves replacement's cached index eq?"
          (and (eq? r-rep other)
               (eq? (atomic-box-ref (idx-box-of other)) other-idx))))

      ;; 2f. Deleting entire indexed rope returns rope-empty without corrupting rope-empty's box
      (let ((r-del-all (rope-delete r0 0 (rope-byte-length r0))))
        (test-assert "P1 delete-all returns rope-empty with clean chunk-index-box"
          (and (eq? r-del-all rope-empty)
               (not (recipe? (atomic-box-ref (idx-box-of rope-empty)))))))

      ;; 3. Depth-cap rollover (> 16 chained unmaterialized fast-path edits)
      (let loop ((i 0) (cur r0))
        (if (< i 16)
            (loop (+ i 1) (rope-replace cur (+ 3000 (* i 2)) (+ 3001 (* i 2)) "A"))
            (let ((r16 cur)
                  (r17 (rope-replace cur 3040 3041 "B")))
              (test-assert "P1 16th chained edit holds depth-16 'splice recipe"
                (let ((st (atomic-box-ref (idx-box-of r16))))
                  (and (recipe? st) (= (vector-ref st 1) 16))))
              (test-assert "P1 16-op recipe passes deep invariants observer-purely"
                (and (rope-check-invariants! r16 #:deep? #t)
                     (recipe? (atomic-box-ref (idx-box-of r16)))))
              (test-assert "P1 16-op recipe materializes accurately"
                (idx-matches-rope? r16 (rope-chunk-index r16)))
              (test-assert "P1 17th chained edit cleanly rolls over box to #f"
                (not (atomic-box-ref (idx-box-of r17))))
              (test-assert "P1 post-rollover rope-chunk-index matches rope bytes"
                (idx-matches-rope? r17 (rope-chunk-index r17)))))))

    ;; 4. Direct C11 gm-chunk-index-splice boundary & error tests
    (let* ((bv-a (string->utf8 "abc"))
           (bv-b (string->utf8 "defg"))
           (bv-c (string->utf8 "hi"))
           (bv-x (string->utf8 "XY"))
           (bv-y (string->utf8 "Z"))
           (c0 (vector bv-a bv-b bv-c))
           (e0 (u32vector 3 7 9)))
      ;; Prefix insert
      (let ((res (gm-chunk-index-splice c0 e0 0 0 (vector bv-x))))
        (test-equal "P1 C splice prefix ends" '(2 5 9 11) (u32vector->list (cdr res)))
        (test-assert "P1 C splice prefix eq? sharing" (eq? (vector-ref (car res) 2) bv-b)))
      ;; Middle 1->2 replace
      (let ((res (gm-chunk-index-splice c0 e0 1 2 (vector bv-x bv-y))))
        (test-equal "P1 C splice middle 1->2 ends" '(3 5 6 8) (u32vector->list (cdr res)))
        (test-assert "P1 C splice middle preserves suffix eq?" (eq? (vector-ref (car res) 3) bv-c)))
      ;; Suffix delete
      (let ((res (gm-chunk-index-splice c0 e0 2 3 #())))
        (test-equal "P1 C splice suffix delete ends" '(3 7) (u32vector->list (cdr res))))
      ;; Delete all -> empty
      (let ((res (gm-chunk-index-splice c0 e0 0 3 #())))
        (test-equal "P1 C splice delete-all lengths" '(0 0)
          (list (vector-length (car res)) (u32vector-length (cdr res)))))
      ;; > 4 GiB (0xFFFFFFFF) cumulative overflow returns #f
      (test-equal "P1 C splice >4GiB overflow returns #f"
        #f
        (gm-chunk-index-splice (vector #vu8(65)) (u32vector #xFFFFFFFE)
                               1 1 (vector #vu8(66 67))))
      ;; Error validation
      (test-assert "P1 C splice rejects del-start > del-end"
        (raises-any-error? (lambda () (gm-chunk-index-splice c0 e0 2 1 #()))))
      (test-assert "P1 C splice rejects del-end > len"
        (raises-any-error? (lambda () (gm-chunk-index-splice c0 e0 0 4 #()))))
      (test-assert "P1 C splice rejects non-bytevector in mid-chunks"
        (raises-any-error? (lambda () (gm-chunk-index-splice c0 e0 0 1 (vector 'bad)))))
      (test-assert "P1 C splice rejects mismatched old-chunks/old-ends lengths"
        (raises-any-error? (lambda () (gm-chunk-index-splice c0 (u32vector 3 7) 0 1 #())))))

    ;; 5. Malformed 'splice recipe rejected by rope-check-invariants!
    (let* ((r-ok (string->rope "hello world"))
           (bad-r (mk-rope (rope-sumtree r-ok)
                           (make-atomic-box (vector 'splice 99 #() #u32() '())))))
      (test-assert "P1 malformed 'splice recipe rejected by rope-check-invariants!"
        (raises-assertion? (lambda () (rope-check-invariants! bad-r)))))))

;;; ============================================================================
;;; Group 12: Finding R1 — Zero-Allocation SumTree Descent Macros & Encapsulation
;;; ============================================================================

(test-group "r1-sumtree-descender-macros"
  (define (raises-any-error? thunk)
    (guard (ex (else #t))
      (thunk)
      #f))

  ;; 1. Public interface encapsulation: all 9 low-level B+ node internals are sealed
  (let ((iface (resolve-interface '(guixmacs sumtree))))
    (for-each
     (lambda (sym)
       (test-assert (format #f "R1 (guixmacs sumtree) does NOT export ~a" sym)
         (not (module-variable iface sym))))
     '(%sumtree-root %make-sumtree node-height node-children node-child-summaries
                     node-summary node-count make-leaf-node/summaries make-internal-node))
    (for-each
     (lambda (sym)
       (test-assert (format #f "R1 (guixmacs sumtree) exports ~a" sym)
         (and (module-variable iface sym) #t)))
     '(sumtree-descend define-sumtree-descender sumtree-walk-range sumtree-replace-at)))

  ;; 2. sumtree-descend & define-sumtree-descender: multi-acc + #:index parity vs sumtree-seek
  (let* ((pair-spec (make-sumtree-spec
                     #:empty-summary '(0 . 0)
                     #:add-summary (lambda (a b) (cons (+ (car a) (car b)) (+ (cdr a) (cdr b))))
                     #:item-summary (lambda (x) (cons x 1))))
         (empty (sumtree-empty pair-spec))
         (xs (let lp ((i 1) (acc '()))
               (if (> i 500) (reverse acc) (lp (+ i 1) (cons i acc)))))
         (t500 (sumtree-from-list pair-spec xs)))
    (define-sumtree-descender (seek-by-count tree target-idx)
      ((acc-sum 0) (acc-cnt 0))
      #:index idx
      #:empty (list 'empty 0 0)
      #:exhausted (list 'exhausted idx acc-sum acc-cnt)
      #:child (cs)
      #:let ((next-cnt (+ acc-cnt (cdr cs))))
      #:hit? (> next-cnt target-idx)
      #:advance ((+ acc-sum (car cs)) next-cnt)
      #:leaf (item)
      (list 'found item idx acc-sum acc-cnt))

    (test-assert "R1 height >= 3 for 500-item test tree" (>= (sumtree-height t500) 3))
    (test-equal "R1 #:empty clause on empty tree" '(empty 0 0) (seek-by-count empty 0))
    (test-equal "R1 #:exhausted clause past end"
      (list 'exhausted 500 (/ (* 500 501) 2) 500)
      (seek-by-count t500 500))
    (let ((ok-all #t))
      (do ((k 0 (+ k 1))) ((>= k 500))
        (call-with-values (lambda () (sumtree-seek t500 (lambda (s) (> (cdr s) k))))
          (lambda (s-item s-idx s-pref)
            (let ((got (seek-by-count t500 k)))
              (unless (equal? got (list 'found s-item s-idx (car s-pref) (cdr s-pref)))
                (set! ok-all #f))))))
      (test-assert "R1 500/500 multi-acc + #:index parity against sumtree-seek" ok-all))

    ;; #:child (cs last?) clamping + #:leaf () item-free leaf body
    (define-sumtree-descender (clamp-prefix-sum tree target-sum)
      ((acc-sum 0))
      #:child (cs last?)
      #:let ((next-sum (+ acc-sum (car cs))))
      #:hit? (or (>= next-sum target-sum) last?)
      #:advance (next-sum)
      #:leaf ()
      acc-sum)
    (test-equal "R1 #:child (cs last?) + #:leaf () clamps past total to last item's prefix"
      (- (/ (* 500 501) 2) 500)
      (clamp-prefix-sum t500 999999999))

    ;; Hygiene stress test: caller lexical names collide with every macro-internal name
    (let ((node 11) (h 22) (ch 33) (sums 44) (n 55)
          (i 66) (root 77) (t 88) (descend 99) (loop 100))
      (let ((res
             (sumtree-descend t500
               ((acc 0))
               #:child (cs)
               #:let ((next (+ acc (cdr cs)))
                      (bonus (+ node h ch)))
               #:hit? (> next 10)
               #:advance-let ((step (cdr cs)))
               #:advance ((+ acc step))
               #:leaf (item)
               (list item acc bonus sums n i root t descend loop))))
        (test-equal "R1 macro hygiene preserves all caller lexical bindings"
          (list 11 10 (+ 11 22 33) 44 55 66 77 88 99 100)
          res))))

  ;; 3. #:prune early subtree cutoff visits 0 leaves for out-of-range / gap queries
  (let* ((range-spec (make-sumtree-spec
                      #:empty-summary #f
                      #:add-summary (lambda (a b)
                                      (cond ((not a) b)
                                            ((not b) a)
                                            (else (cons (car a) (cdr b)))))
                      #:item-summary (lambda (x) (cons x x))))
         (evens (let lp ((i 2) (acc '()))
                  (if (> i 1000) (reverse acc) (lp (+ i 2) (cons i acc)))))
         (t-evens (sumtree-from-list range-spec evens))
         (leaf-visits 0))
    (define (lookup-even target)
      (sumtree-descend t-evens
        ((visited-before 0))
        #:empty #f
        #:exhausted #f
        #:child (cs)
        #:prune (< target (car cs)) 'pruned
        #:hit? (<= target (cdr cs))
        #:advance ((+ visited-before 1))
        #:leaf (item)
        (set! leaf-visits (+ leaf-visits 1))
        (and (= item target) item)))
    (test-equal "R1 #:prune skips subtree before min (target=1)" 'pruned (lookup-even 1))
    (test-equal "R1 #:prune skips gap between leaves (target=501)" 'pruned (lookup-even 501))
    (test-equal "R1 #:prune visited 0 leaves on pruned queries" 0 leaf-visits)
    (test-equal "R1 #:prune finds exact leaf hit (target=500)" 500 (lookup-even 500))
    (test-equal "R1 #:prune hit visited exactly 1 leaf" 1 leaf-visits))

  ;; 4. sumtree-walk-range exact half-open [lo, hi) parity across empty, height-1, height-3
  (let* ((pair-spec (make-sumtree-spec
                     #:empty-summary '(0 . 0)
                     #:add-summary (lambda (a b) (cons (+ (car a) (car b)) (+ (cdr a) (cdr b))))
                     #:item-summary (lambda (x) (cons x 1))))
         (empty (sumtree-empty pair-spec))
         (t5 (sumtree-from-list pair-spec '(10 20 30 40 50)))
         (t400 (sumtree-from-list pair-spec
                                  (let lp ((i 1) (acc '()))
                                    (if (> i 400) (reverse acc) (lp (+ i 1) (cons i acc)))))))
    (define (collect-range tree lo hi)
      (let ((out '()))
        (sumtree-walk-range tree
          ((acc-sum 0) (acc-idx 0))
          #:while (< acc-idx hi)
          #:child (cs)
          #:let ((next-idx (+ acc-idx (cdr cs))))
          #:visit? (> next-idx lo)
          #:advance ((+ acc-sum (car cs)) next-idx)
          #:leaf (item)
          (set! out (cons (list acc-idx item acc-sum) out)))
        (reverse out)))
    (test-equal "R1 sumtree-walk-range empty tree" '() (collect-range empty 0 10))
    (test-equal "R1 sumtree-walk-range height-1 slice [1, 4)"
      '((1 20 10) (2 30 30) (3 40 60))
      (collect-range t5 1 4))
    (let ((got (collect-range t400 100 150)))
      (test-equal "R1 sumtree-walk-range height-3 visited exactly 50 items" 50 (length got))
      (test-equal "R1 sumtree-walk-range first item [100]"
        (list 100 101 (/ (* 100 101) 2))
        (car got))
      (test-equal "R1 sumtree-walk-range last item [149]"
        (list 149 150 (/ (* 149 150) 2))
        (list-ref got 49))))

  ;; 5. sumtree-replace-at: bailout, 1->1, 1->2 split cascade, 1->empty & underflow guard
  (let* ((cnt-spec (make-sumtree-spec
                    #:empty-summary '(0 . 0)
                    #:add-summary (lambda (a b) (cons (+ (car a) (car b)) (+ (cdr a) (cdr b))))
                    #:item-summary (lambda (x) (cons x 1))))
         (t1 (sumtree-from-list cnt-spec '(42)))
         (t12 (sumtree-from-list cnt-spec '(1 2 3 4 5 6 7 8 9 10 11 12)))
         (t100 (sumtree-from-list cnt-spec
                                  (let lp ((i 0) (acc '()))
                                    (if (>= i 100) (reverse acc) (lp (+ i 1) (cons i acc))))))
         (t144 (sumtree-from-list cnt-spec
                                  (let lp ((i 0) (acc '()))
                                    (if (>= i 144) (reverse acc) (lp (+ i 1) (cons i acc)))))))
    (define (replace-idx tree target fn)
      (sumtree-replace-at tree
        ((acc-cnt 0))
        #:index idx
        #:child (cs)
        #:let ((next-cnt (+ acc-cnt (cdr cs))))
        #:hit? (> next-cnt target)
        #:advance (next-cnt)
        #:leaf (item)
        (fn item idx)))

    ;; Bailout returns #f without mutating original tree
    (test-equal "R1 sumtree-replace-at bailout returns #f"
      #f (replace-idx t12 5 (lambda (_item _idx) (values #f #f))))
    (test-equal "R1 sumtree-replace-at bailout preserves original tree"
      '(1 2 3 4 5 6 7 8 9 10 11 12) (sumtree->list t12))

    ;; 1 -> 1 across all 100 indices
    (let ((ok-100 #t))
      (do ((k 0 (+ k 1))) ((>= k 100))
        (let ((t-new (replace-idx t100 k (lambda (item idx)
                                           (unless (= idx k) (set! ok-100 #f))
                                           (values (+ item 1000) #f)))))
          (unless (and (sumtree-check-invariants! t-new)
                       (= (car (sumtree-summary t-new))
                          (+ (car (sumtree-summary t100)) 1000))
                       (= (list-ref (sumtree->list t-new) k) (+ k 1000)))
            (set! ok-100 #f))))
      (test-assert "R1 sumtree-replace-at 1->1 verified at all 100 indices" ok-100))

    ;; 1 -> 2 split cascade: 12 -> 13 (grows height 1 -> 2) and 144 -> 145 (internal splits)
    (let ((t13 (replace-idx t12 6 (lambda (item _idx) (values (* item 10) (+ (* item 10) 1))))))
      (test-assert "R1 sumtree-replace-at 12->13 invariants" (sumtree-check-invariants! t13))
      (test-equal "R1 sumtree-replace-at 12->13 grows height 1 -> 2" 2 (sumtree-height t13))
      (test-equal "R1 sumtree-replace-at 12->13 exact items"
        '(1 2 3 4 5 6 70 71 8 9 10 11 12) (sumtree->list t13)))
    (let ((t145 (replace-idx t144 72 (lambda (item _idx) (values (+ item 500) (+ item 600))))))
      (test-assert "R1 sumtree-replace-at 144->145 invariants" (sumtree-check-invariants! t145))
      (test-equal "R1 sumtree-replace-at 144->145 count" 145 (sumtree-item-count t145))
      (test-equal "R1 sumtree-replace-at 144->145 split items"
        '(572 672)
        (let ((lst (sumtree->list t145)))
          (list (list-ref lst 72) (list-ref lst 73)))))

    ;; 1 -> 'empty on 1-item tree vs multi-item underflow guard
    (let ((t-empty (replace-idx t1 0 (lambda (_item _idx) (values 'empty #f)))))
      (test-assert "R1 sumtree-replace-at 1->'empty on 1-item tree returns empty sumtree"
        (and (sumtree? t-empty) (sumtree-empty? t-empty))))
    (test-assert "R1 sumtree-replace-at 1->'empty on multi-item tree raises &assertion"
      (raises-assertion?
       (lambda () (replace-idx t12 0 (lambda (_item _idx) (values 'empty #f))))))

    ;; INV-E2 type validation & compile-time syntax validation
    (test-assert "R1 sumtree-descend rejects non-sumtree with &assertion"
      (raises-assertion?
       (lambda ()
         (sumtree-descend 'not-a-sumtree ((a 0)) #:child (cs) #:hit? #t #:advance (a) #:leaf () a))))
    (test-assert "R1 sumtree-walk-range rejects non-sumtree with &assertion"
      (raises-assertion?
       (lambda ()
         (sumtree-walk-range 'not-a-sumtree ((a 0)) #:while #t #:child (cs) #:visit? #t #:advance (a) #:leaf () a))))
    (test-assert "R1 sumtree-replace-at rejects non-sumtree with &assertion"
      (raises-assertion?
       (lambda ()
         (sumtree-replace-at 'not-a-sumtree ((a 0)) #:child (cs) #:hit? #t #:advance (a) #:leaf () (values #f #f)))))
    (test-assert "R1 sumtree-descend rejects #:advance arity mismatch at expand time"
      (raises-any-error?
       (lambda ()
         (eval '(sumtree-descend (sumtree-empty %rope-sumtree-spec)
                  ((a 0) (b 0))
                  #:child (cs)
                  #:hit? #t
                  #:advance (a)
                  #:leaf () a)
               (current-module)))))))

;;; ============================================================================
;;; Group 12: Finding R2 — Stateful SumTree/Rope Cursors, Streaming & Motion
;;; ============================================================================

(test-group "r2-sumtree-and-rope-cursors"
  ;; 1. <sumtree-cursor>: empty, height-1, height-3, non-invertible monoid,
  ;;    forward/reverse/zig-zag/copy, seek!/seek-forward!, exhaustive slice!/suffix.
  (let* ((pair-spec (make-sumtree-spec
                     #:empty-summary '(0 . 0)
                     #:add-summary (lambda (a b)
                                     (cons (+ (car a) (car b))
                                           (+ (cdr a) (cdr b))))
                     #:item-summary (lambda (x) (cons x 1))))
         ;; Non-invertible monoid: (min . max) or #f for empty.
         (minmax-spec (make-sumtree-spec
                       #:empty-summary #f
                       #:add-summary (lambda (a b)
                                       (cond
                                        ((not a) b)
                                        ((not b) a)
                                        (else (cons (min (car a) (car b))
                                                    (max (cdr a) (cdr b))))))
                       #:item-summary (lambda (x) (cons x x))))
         (mk-range (lambda (n)
                     (let lp ((i 1) (acc '()))
                       (if (> i n) (reverse acc) (lp (+ i 1) (cons i acc))))))
         (t-empty (sumtree-empty pair-spec))
         (t5 (sumtree-from-list pair-spec (mk-range 5)))
         (t12 (sumtree-from-list pair-spec (mk-range 12)))
         (t60 (sumtree-from-list pair-spec (mk-range 60)))
         (t500 (sumtree-from-list pair-spec (mk-range 500)))
         (t-mm (sumtree-from-list minmax-spec
                                  (let lp ((i 0) (acc '()))
                                    (if (>= i 200)
                                        (reverse acc)
                                        (lp (+ i 1)
                                            (cons (modulo (+ (* i 37) 13) 97) acc)))))))

    ;; Empty tree cursor
    (let ((ce (make-sumtree-cursor t-empty)))
      (test-assert "R2 empty cursor predicate" (sumtree-cursor? ce))
      (test-assert "R2 empty cursor starts at-end" (sumtree-cursor-at-end? ce))
      (test-assert "R2 empty cursor not valid" (not (sumtree-cursor-valid? ce)))
      (test-equal "R2 empty cursor index" 0 (sumtree-cursor-index ce))
      (test-equal "R2 empty cursor item" #f (sumtree-cursor-item ce))
      (test-equal "R2 empty cursor item-summary" #f (sumtree-cursor-item-summary ce))
      (test-equal "R2 empty cursor prefix" '(0 . 0) (sumtree-cursor-prefix ce))
      (test-equal "R2 empty cursor end-summary" '(0 . 0) (sumtree-cursor-end-summary ce))
      (test-equal "R2 empty cursor next! stays #f" #f (sumtree-cursor-next! ce))
      (test-equal "R2 empty cursor prev! moves to before-start" #f (sumtree-cursor-prev! ce))
      (test-assert "R2 empty cursor now before-start" (sumtree-cursor-before-start? ce))
      (test-equal "R2 empty cursor index at before-start" -1 (sumtree-cursor-index ce))
      (test-equal "R2 empty cursor next! from before-start hits at-end" #f (sumtree-cursor-next! ce))
      (test-assert "R2 empty cursor back at-end" (sumtree-cursor-at-end? ce))
      (test-assert "R2 empty cursor slice! returns empty"
        (sumtree-empty? (sumtree-cursor-slice! ce (lambda (_) #t))))
      (test-assert "R2 empty cursor suffix returns empty"
        (sumtree-empty? (sumtree-cursor-suffix ce))))

    ;; Full forward and reverse sweep verification across height-1 (5, 12) and height-3 (500)
    (let ((verify-walk
           (lambda (label tree expected-list)
             (let* ((n (length expected-list))
                    (total-sum (apply + expected-list))
                    (c (make-sumtree-cursor tree #:at 'before-start))
                    (fwd-ok #t)
                    (rev-ok #t))
               (unless (and (sumtree-cursor-before-start? c)
                            (= (sumtree-cursor-index c) -1)
                            (equal? (sumtree-cursor-prefix c) '(0 . 0)))
                 (set! fwd-ok #f))
               (let lp ((i 0) (rem expected-list) (ps 0))
                 (if (null? rem)
                     (unless (and (not (sumtree-cursor-next! c))
                                  (sumtree-cursor-at-end? c)
                                  (= (sumtree-cursor-index c) n)
                                  (equal? (sumtree-cursor-prefix c) (cons total-sum n)))
                       (set! fwd-ok #f))
                     (let* ((want (car rem))
                            (got (sumtree-cursor-next! c)))
                       (unless (and (equal? got want)
                                    (sumtree-cursor-valid? c)
                                    (equal? (sumtree-cursor-item c) want)
                                    (equal? (sumtree-cursor-item-summary c) (cons want 1))
                                    (= (sumtree-cursor-index c) i)
                                    (equal? (sumtree-cursor-prefix c) (cons ps i))
                                    (equal? (sumtree-cursor-end-summary c)
                                            (cons (+ ps want) (+ i 1))))
                         (set! fwd-ok #f))
                       (lp (+ i 1) (cdr rem) (+ ps want)))))
               ;; Reverse walk from 'at-end back to 'before-start
               (let lp ((i (- n 1)) (rem (reverse expected-list)) (end-s total-sum))
                 (if (null? rem)
                     (unless (and (not (sumtree-cursor-prev! c))
                                  (sumtree-cursor-before-start? c)
                                  (= (sumtree-cursor-index c) -1)
                                  (equal? (sumtree-cursor-prefix c) '(0 . 0)))
                       (set! rev-ok #f))
                     (let* ((want (car rem))
                            (ps (- end-s want))
                            (got (sumtree-cursor-prev! c)))
                       (unless (and (equal? got want)
                                    (sumtree-cursor-valid? c)
                                    (= (sumtree-cursor-index c) i)
                                    (equal? (sumtree-cursor-prefix c) (cons ps i))
                                    (equal? (sumtree-cursor-end-summary c)
                                            (cons end-s (+ i 1))))
                         (set! rev-ok #f))
                       (lp (- i 1) (cdr rem) ps))))
               (test-assert (string-append "R2 cursor forward walk " label) fwd-ok)
               (test-assert (string-append "R2 cursor reverse walk " label) rev-ok)))))
      (verify-walk "height-1 N=5" t5 (mk-range 5))
      (verify-walk "height-1 N=12" t12 (mk-range 12))
      (verify-walk "height-3 N=500" t500 (mk-range 500)))

    ;; Non-invertible (min . max) monoid reverse walk via prev!
    (let* ((items (sumtree->list t-mm))
           (n (length items))
           (pref-vec (make-vector n #f))
           (c (make-sumtree-cursor t-mm #:at 'start))
           (ok #t))
      (do ((i 0 (+ i 1))) ((>= i n))
        (vector-set! pref-vec i (sumtree-cursor-prefix c))
        (sumtree-cursor-next! c))
      (unless (sumtree-cursor-at-end? c) (set! ok #f))
      (do ((i (- n 1) (- i 1))) ((< i 0))
        (let ((got (sumtree-cursor-prev! c)))
          (unless (and (equal? got (list-ref items i))
                       (= (sumtree-cursor-index c) i)
                       (equal? (sumtree-cursor-prefix c) (vector-ref pref-vec i)))
            (set! ok #f))))
      (unless (and (not (sumtree-cursor-prev! c))
                   (sumtree-cursor-before-start? c))
        (set! ok #f))
      (test-assert "R2 cursor prev! exact on non-invertible (min . max) monoid" ok))

    ;; Copy independence & zig-zag across leaf seams (11 <-> 12, 143 <-> 144)
    (let ((c (make-sumtree-cursor t500)))
      (sumtree-cursor-seek! c (lambda (s) (> (cdr s) 11)))
      (let ((c-copy (sumtree-cursor-copy c)))
        (test-equal "R2 zig-zag at 11" 12 (sumtree-cursor-item c))
        (test-equal "R2 zig-zag 11 -> 12" 13 (sumtree-cursor-next! c))
        (test-equal "R2 zig-zag 12 -> 11" 12 (sumtree-cursor-prev! c))
        (test-equal "R2 zig-zag 11 -> 10" 11 (sumtree-cursor-prev! c))
        (test-equal "R2 zig-zag 10 -> 11" 12 (sumtree-cursor-next! c))
        (test-equal "R2 copy unaffected by original mutation" 11 (sumtree-cursor-index c-copy))
        (sumtree-cursor-seek! c-copy (lambda (s) (> (cdr s) 143)))
        (test-equal "R2 copy zig-zag 143 -> 144" 145 (sumtree-cursor-next! c-copy))
        (test-equal "R2 copy zig-zag 144 -> 143" 144 (sumtree-cursor-prev! c-copy))
        (test-equal "R2 original unaffected by copy seek" 11 (sumtree-cursor-index c))))

    ;; seek! & seek-forward! parity vs sumtree-seek (including custom projection)
    (let ((c (make-sumtree-cursor t500))
          (cf (make-sumtree-cursor t500))
          (cp (make-sumtree-cursor t500
                                   #:empty-acc 0
                                   #:add-acc (lambda (cnt cs) (+ cnt (cdr cs)))))
          (ok #t))
      (for-each
       (lambda (target-idx)
         (let ((pred (lambda (s) (> (cdr s) target-idx)))
               (ppred (lambda (cnt) (> cnt target-idx))))
           (call-with-values (lambda () (sumtree-seek t500 pred))
             (lambda (w-item w-idx w-pref)
               (let ((g1 (sumtree-cursor-seek! c pred))
                     (g2 (sumtree-cursor-seek-forward! cf pred))
                     (g3 (sumtree-cursor-seek-forward! cp ppred)))
                 (unless (and (equal? g1 w-item)
                              (equal? g2 w-item)
                              (equal? g3 w-item)
                              (= (sumtree-cursor-index c) w-idx)
                              (= (sumtree-cursor-index cf) w-idx)
                              (= (sumtree-cursor-index cp) w-idx)
                              (equal? (sumtree-cursor-prefix c) w-pref)
                              (equal? (sumtree-cursor-prefix cf) w-pref)
                              (= (sumtree-cursor-prefix cp) (cdr w-pref)))
                   (set! ok #f)))))))
       '(0 0 1 5 11 12 13 60 143 144 145 250 499 500 999))
      (test-assert "R2 seek! and seek-forward! match sumtree-seek across all boundaries" ok))

    ;; Exhaustive sumtree-cursor-slice! & sumtree-cursor-suffix for ALL 0 <= i <= j <= 60
    (let ((vec60 (list->vector (mk-range 60)))
          (slice-ok #t)
          (suffix-ok #t))
      (define (expected-sublist lo hi)
        (let lp ((k (- hi 1)) (acc '()))
          (if (< k lo) acc (lp (- k 1) (cons (vector-ref vec60 k) acc)))))
      (do ((i 0 (+ i 1))) ((> i 60))
        (let ((c-base (make-sumtree-cursor t60)))
          (sumtree-cursor-seek! c-base (lambda (s) (> (cdr s) i)))
          (let ((suf (sumtree-cursor-suffix c-base)))
            (unless (and (sumtree-check-invariants! suf)
                         (equal? (sumtree->list suf) (expected-sublist i 60)))
              (set! suffix-ok #f)))
          (do ((j i (+ j 1))) ((> j 60))
            (let* ((c (sumtree-cursor-copy c-base))
                   (sl (sumtree-cursor-slice! c (lambda (s) (> (cdr s) j)))))
              (unless (and (sumtree-check-invariants! sl)
                           (equal? (sumtree->list sl) (expected-sublist i j))
                           (= (sumtree-cursor-index c) j)
                           (if (= j 60)
                               (sumtree-cursor-at-end? c)
                               (and (sumtree-cursor-valid? c)
                                    (= (sumtree-cursor-item c) (+ j 1)))))
                (set! slice-ok #f))))))
      (test-assert "R2 exhaustive sumtree-cursor-suffix 0..60 passes invariants & parity" suffix-ok)
      (test-assert "R2 exhaustive sumtree-cursor-slice! all 1891 [i,j) pairs pass invariants & parity"
        slice-ok))

    ;; Height-3 slicing + coalescing spec slicing & suffix
    (let* ((coal-spec (make-sumtree-spec
                       #:empty-summary 0
                       #:add-summary +
                       #:item-summary (lambda (x) x)
                       #:coalesce-items (lambda (a b)
                                          (if (and (< (+ a b) 5) (> (+ a b) 0))
                                              (list (+ a b))
                                              #f))))
           (t-coal (sumtree-from-list coal-spec
                                      (let lp ((i 0) (acc '()))
                                        (if (>= i 120)
                                            (reverse acc)
                                            (lp (+ i 1)
                                                (cons (if (even? i) 2 3) acc))))))
           (c-h3 (make-sumtree-cursor t500))
           (c-coal (make-sumtree-cursor t-coal)))
      (sumtree-cursor-seek! c-h3 (lambda (s) (> (cdr s) 11)))
      (let ((sl1 (sumtree-cursor-slice! c-h3 (lambda (s) (> (cdr s) 310))))
            (sl2 (sumtree-cursor-slice! c-h3 (lambda (s) (> (cdr s) 495))))
            (suf (sumtree-cursor-suffix c-h3)))
        (test-assert "R2 height-3 slice [11,310) invariants & length"
          (and (sumtree-check-invariants! sl1) (= (sumtree-item-count sl1) 299)))
        (test-assert "R2 height-3 slice [310,495) invariants & length"
          (and (sumtree-check-invariants! sl2) (= (sumtree-item-count sl2) 185)))
        (test-assert "R2 height-3 suffix [495,500) invariants & items"
          (and (sumtree-check-invariants! suf)
               (equal? (sumtree->list suf) '(496 497 498 499 500)))))
      ;; Coalescing spec slice & suffix
      (let ((sl-c (sumtree-cursor-slice! c-coal (lambda (s) (> s 80))))
            (suf-c (sumtree-cursor-suffix c-coal)))
        (test-assert "R2 coalescing spec slice! passes invariants"
          (sumtree-check-invariants! sl-c))
        (test-assert "R2 coalescing spec suffix passes invariants"
          (sumtree-check-invariants! suf-c))
        (test-equal "R2 coalescing spec slice + suffix preserves total summary"
          (sumtree-summary t-coal)
          (+ (sumtree-summary sl-c) (sumtree-summary suf-c)))))

    ;; INV-E2 type checks
    (test-assert "R2 make-sumtree-cursor rejects non-sumtree"
      (raises-assertion? (lambda () (make-sumtree-cursor 'bad))))
    (test-assert "R2 make-sumtree-cursor rejects invalid #:at"
      (raises-assertion? (lambda () (make-sumtree-cursor t5 #:at 'middle))))
    (test-assert "R2 sumtree-cursor-seek! rejects non-cursor"
      (raises-assertion? (lambda () (sumtree-cursor-seek! 'bad (lambda (_) #t)))))
    (test-assert "R2 sumtree-cursor-slice! rejects non-procedure pred"
      (raises-assertion? (lambda () (sumtree-cursor-slice! (make-sumtree-cursor t5) 42)))))

  ;; 2. <rope-chunk-cursor> & Zero-Copy Streaming Comparisons
  (let* ((piece (bv-concat (string->utf8 "hello\tworld\r\nλ€😀\n")
                           #vu8(0 #x80 #xE2 #x82 #xFF)))
         (big-bv (apply bv-concat (make-list 160 piece)))
         (r-big (bytevector->rope big-bv))
         (total (bytevector-length big-bv)))
    ;; Empty rope chunk cursor
    (let ((ce (make-rope-chunk-cursor rope-empty)))
      (test-assert "R2 empty rope-chunk-cursor at-end?" (rope-chunk-cursor-at-end? ce))
      (test-equal "R2 empty rope-chunk-cursor byte-offset" 0 (rope-chunk-cursor-byte-offset ce))
      (test-equal "R2 empty rope-chunk-cursor bytes" #f (rope-chunk-cursor-bytes ce))
      (test-equal "R2 empty rope-chunk-cursor prev-chunk! -> before-start"
        #f (rope-chunk-cursor-prev-chunk! ce))
      (test-assert "R2 empty rope-chunk-cursor before-start?"
        (rope-chunk-cursor-before-start? ce)))

    ;; Forward and reverse chunk walk
    (let ((cc (make-rope-chunk-cursor r-big))
          (chunks-fwd '())
          (starts-fwd '()))
      (let lp ()
        (unless (rope-chunk-cursor-at-end? cc)
          (set! chunks-fwd (cons (rope-chunk-cursor-bytes cc) chunks-fwd))
          (set! starts-fwd (cons (rope-chunk-cursor-chunk-start-byte cc) starts-fwd))
          (rope-chunk-cursor-next-chunk! cc)
          (lp)))
      (test-assert "R2 rope-chunk-cursor forward walk exact bytes"
        (bytevector=? (apply bv-concat (reverse chunks-fwd)) big-bv))
      (test-equal "R2 rope-chunk-cursor at-end byte-offset == total"
        total (rope-chunk-cursor-byte-offset cc))
      ;; Reverse walk from at-end
      (let ((chunks-rev '()))
        (let lp ()
          (when (rope-chunk-cursor-prev-chunk! cc)
            (set! chunks-rev (cons (rope-chunk-cursor-bytes cc) chunks-rev))
            (lp)))
        (test-assert "R2 rope-chunk-cursor reverse walk exact bytes"
          (bytevector=? (apply bv-concat chunks-rev) big-bv))
        (test-assert "R2 rope-chunk-cursor ends before-start"
          (rope-chunk-cursor-before-start? cc)))
      ;; Seek & seek-forward across chunk seams and mid-chunk offsets
      (let* ((seam (cadr (reverse starts-fwd)))
             (probes (list 0 1 (- seam 1) seam (+ seam 1)
                           (quotient total 2) (- total 1) total))
             (cf (make-rope-chunk-cursor r-big))
             (seek-ok #t))
        (for-each
         (lambda (off)
           (rope-chunk-cursor-seek-byte! cc off)
           (rope-chunk-cursor-seek-forward-byte! cf off)
           (unless (and (= (rope-chunk-cursor-byte-offset cc) off)
                        (= (rope-chunk-cursor-byte-offset cf) off)
                        (if (= off total)
                            (and (rope-chunk-cursor-at-end? cc)
                                 (rope-chunk-cursor-at-end? cf))
                            (= (bytevector-u8-ref (rope-chunk-cursor-bytes cc)
                                                  (rope-chunk-cursor-local-offset cc))
                               (bytevector-u8-ref big-bv off))))
             (set! seek-ok #f)))
         probes)
        (test-assert "R2 rope-chunk-cursor seek-byte! & seek-forward-byte! exact" seek-ok)
        ;; Backward seek-forward-byte! raises &assertion
        (rope-chunk-cursor-seek-byte! cf 100)
        (test-assert "R2 rope-chunk-cursor-seek-forward-byte! rejects backward offset"
          (raises-assertion? (lambda () (rope-chunk-cursor-seek-forward-byte! cf 99))))))

    ;; Differently-chunked ropes with identical bytes
    (let* ((cut1 (rope-floor-char-boundary r-big 173))
           (cut2 (rope-floor-char-boundary r-big (- total 211)))
           (r-rechunk (rope-concat
                       (rope-concat (rope-slice r-big 0 cut1)
                                    (rope-slice r-big cut1 cut2))
                       (rope-slice r-big cut2 total)))
           (r-diff (rope-replace r-big 0 1 "X")))
      (test-assert "R2 rope-equal? #t across differently-chunked ropes"
        (and (not (eq? r-big r-rechunk))
             (rope-equal? r-big r-rechunk)))
      (test-assert "R2 rope-equal? #f on 1-byte diff"
        (not (rope-equal? r-big r-diff))))

    ;; 64 MiB CoW-shared ropes differing at BOF, middle, or final byte (zero materialization)
    (let* ((block (bytevector->rope (make-bytevector 1024 (char->integer #\a))))
           (r64 (let lp ((k 0) (acc block))
                  (if (= k 16) acc (lp (+ k 1) (rope-concat acc acc)))))
           (n64 (rope-byte-length r64))
           (r64-bof (rope-replace r64 0 1 "b"))
           (r64-mid (rope-replace r64 (quotient n64 2) (+ (quotient n64 2) 1) "b"))
           (r64-end (rope-replace r64 (- n64 1) n64 "b"))
           (r64-eq  (rope-replace r64-end (- n64 1) n64 "a"))
           (t0 (get-internal-real-time))
           (eq-bof (rope-equal? r64 r64-bof))
           (t1 (get-internal-real-time))
           (eq-mid (rope-equal? r64 r64-mid))
           (eq-end (rope-equal? r64 r64-end))
           (eq-same (rope-equal? r64 r64-eq))
           (t2 (get-internal-real-time))
           (bof-ms (* 1000.0 (/ (- t1 t0) internal-time-units-per-second)))
           (total-ms (* 1000.0 (/ (- t2 t0) internal-time-units-per-second))))
      (test-equal "R2 64 MiB fixture exact size" (* 64 1024 1024) n64)
      (test-assert "R2 64 MiB CoW rope-equal? detects BOF/mid/end diffs and identical bytes"
        (and (not eq-bof) (not eq-mid) (not eq-end) eq-same))
      (test-assert (format #f "R2 64 MiB CoW BOF mismatch streaming (~,2f ms < 10 ms)" bof-ms)
        (< bof-ms 10.0))
      (test-assert (format #f "R2 64 MiB CoW 4x full-tree streaming checks (~,2f ms < 100 ms)" total-ms)
        (< total-ms 100.0)))

    ;; rope-starts-with? & rope-ends-with? across string, raw/NUL bytevector, multi-chunk rope
    (let* ((pref-len (rope-floor-char-boundary r-big 1600))
           (suff-start (rope-ceil-char-boundary r-big (- total 1600)))
           (pref-rope (rope-slice r-big 0 pref-len))
           (suff-rope (rope-slice r-big suff-start total))
           (pref-bv (rope->bytevector pref-rope))
           (suff-bv (rope->bytevector suff-rope))
           (bad-pref-bv (bytevector-copy pref-bv))
           (bad-suff-bv (bytevector-copy suff-bv)))
      (bytevector-u8-set! bad-pref-bv (- pref-len 1)
                          (logxor (bytevector-u8-ref bad-pref-bv (- pref-len 1)) 1))
      (bytevector-u8-set! bad-suff-bv 0
                          (logxor (bytevector-u8-ref bad-suff-bv 0) 1))
      (test-assert "R2 rope-starts-with? empty needles on empty/non-empty"
        (and (rope-starts-with? rope-empty "")
             (rope-starts-with? rope-empty #vu8())
             (rope-starts-with? rope-empty rope-empty)
             (rope-starts-with? r-big "")
             (rope-ends-with? rope-empty "")
             (rope-ends-with? r-big rope-empty)
             (not (rope-starts-with? rope-empty "a"))
             (not (rope-ends-with? rope-empty "a"))))
      (test-assert "R2 rope-starts-with? string, raw/NUL bv, multi-chunk rope"
        (and (rope-starts-with? r-big "hello\tworld\r\nλ€😀\n")
             (not (rope-starts-with? r-big "hello\tworld\r\nλ€😀X"))
             (rope-starts-with? r-big pref-bv)
             (not (rope-starts-with? r-big bad-pref-bv))
             (rope-starts-with? r-big pref-rope)
             (not (rope-starts-with? r-big (bytevector->rope bad-pref-bv)))))
      (test-assert "R2 rope-ends-with? string, raw/NUL bv, multi-chunk rope"
        (and (rope-ends-with? (string->rope "abcλ€😀") "€😀")
             (not (rope-ends-with? (string->rope "ab") "€"))
             (rope-ends-with? r-big suff-bv)
             (not (rope-ends-with? r-big bad-suff-bv))
             (rope-ends-with? r-big suff-rope)
             (not (rope-ends-with? r-big (bytevector->rope bad-suff-bv)))))
      ;; Multi-byte string whose char len <= total but UTF-8 byte len > total
      (test-assert "R2 starts/ends-with? rejects multi-byte UTF-8 string longer in bytes than rope"
        (and (not (rope-starts-with? (string->rope "ab") "😀"))
             (not (rope-ends-with? (string->rope "ab") "😀"))))
      ;; INV-E2 type checks
      (test-assert "R2 rope-starts-with? rejects bad needle type"
        (raises-assertion? (lambda () (rope-starts-with? r-big 123))))
      (test-assert "R2 rope-ends-with? rejects bad needle type"
        (raises-assertion? (lambda () (rope-ends-with? r-big 'bad))))))

  ;; 3. <rope-line-cursor>: exhaustive parity vs rope-line-byte-range + 25 KiB line + seeks
  (let ((verify-line-cursor
         (lambda (label r)
           (let ((lc (make-rope-line-cursor r))
                 (rows (rope-line-count r))
                 (ok #t))
             (do ((row 0 (+ row 1))) ((>= row rows))
               (unless (and (not (rope-line-cursor-done? lc))
                            (= (rope-line-cursor-row lc) row))
                 (set! ok #f))
               (call-with-values (lambda () (rope-line-byte-range r row))
                 (lambda (ws we)
                   (unless (= (rope-line-cursor-line-start-byte lc) ws)
                     (set! ok #f))
                   (call-with-values (lambda () (rope-line-cursor-next! lc))
                     (lambda (gs ge)
                       (unless (and (equal? gs ws) (equal? ge we))
                         (set! ok #f)))))))
             (unless (and (rope-line-cursor-done? lc)
                          (= (rope-line-cursor-row lc) rows)
                          (= (rope-line-cursor-line-start-byte lc) (rope-byte-length r)))
               (set! ok #f))
             (call-with-values (lambda () (rope-line-cursor-next! lc))
               (lambda (gs ge)
                 (unless (and (not gs) (not ge))
                   (set! ok #f))))
             (test-assert (string-append "R2 rope-line-cursor parity " label) ok)))))
    (verify-line-cursor "rope-empty" rope-empty)
    (verify-line-cursor "single-newline" (string->rope "\n"))
    (verify-line-cursor "three-newlines" (string->rope "\n\n\n"))
    (verify-line-cursor "no-trailing-nl" (string->rope "abc"))
    (verify-line-cursor "trailing-nl" (string->rope "abc\n"))
    (let* ((piece (bv-concat (string->utf8 "line-λ€😀\t")
                             #vu8(0 #x80 #xFF 10)))
           (r-multi (bytevector->rope (apply bv-concat (make-list 200 piece))))
           ;; Chunk boundary right on '\n' (1023 'a' + '\n' + 'tail')
           (r-seam-nl (bytevector->rope
                       (bv-concat (make-bytevector 1023 97)
                                  #vu8(10)
                                  (make-bytevector 1023 98)
                                  #vu8(10)
                                  (string->utf8 "end"))))
           ;; 25 KiB newline-free single line embedded between normal lines
           (r-longline (bytevector->rope
                        (bv-concat (string->utf8 "hdr0\nhdr1\n\n")
                                   (make-bytevector (* 25 1024) 120)
                                   (string->utf8 "\ntail0\ntail1\n")))))
      (verify-line-cursor "multi-chunk-utf8-raw" r-multi)
      (verify-line-cursor "newline-on-chunk-seam" r-seam-nl)
      (verify-line-cursor "25KiB-newline-free-line" r-longline)

      ;; seek-row! across ALL rows (including from done?=#t) & monotonic seek-forward-row!
      (let* ((rows (rope-line-count r-multi))
             (lc (make-rope-line-cursor r-multi (- rows 1)))
             (seek-ok #t))
        ;; Drain from last row so done? becomes #t, then seek-row! back to every row
        (rope-line-cursor-next! lc)
        (unless (rope-line-cursor-done? lc) (set! seek-ok #f))
        (do ((row (- rows 1) (- row 1))) ((< row 0))
          (let ((sb (rope-line-cursor-seek-row! lc row)))
            (call-with-values (lambda () (rope-line-byte-range r-multi row))
              (lambda (ws we)
                (call-with-values (lambda () (rope-line-cursor-next! lc))
                  (lambda (gs ge)
                    (unless (and (= sb ws) (= gs ws) (= ge we))
                      (set! seek-ok #f))))))))
        (test-assert "R2 rope-line-cursor-seek-row! exact across all rows" seek-ok))

      ;; Monotonic seek-forward-row! across 25 KiB line & backward/done &assertion
      (let ((lc (make-rope-line-cursor r-longline 0))
            (fwd-ok #t))
        (for-each
         (lambda (row)
           (let ((sb (rope-line-cursor-seek-forward-row! lc row)))
             (call-with-values (lambda () (rope-line-byte-range r-longline row))
               (lambda (ws _we)
                 (unless (and (= sb ws) (= (rope-line-cursor-row lc) row))
                   (set! fwd-ok #f))))))
         '(0 0 1 3 4 6))
        (test-assert "R2 rope-line-cursor-seek-forward-row! across 25KiB line" fwd-ok)
        (test-assert "R2 rope-line-cursor-seek-forward-row! rejects backward row"
          (raises-assertion? (lambda () (rope-line-cursor-seek-forward-row! lc 5))))
        (rope-line-cursor-next! lc)
        (test-assert "R2 rope-line-cursor-seek-forward-row! rejects when done?"
          (raises-assertion? (lambda () (rope-line-cursor-seek-forward-row! lc 6)))))))

  ;; 4. rope-byte-ref, rope-char-after, rope-char-before, rope-forward-line
  (let* ((seg "aλ€😀\t\x00\n")
         (big-str (apply string-append (make-list 260 seg)))
         (r-utf8 (string->rope big-str))
         (bv-utf8 (rope->bytevector r-utf8))
         (len-utf8 (bytevector-length bv-utf8)))
    ;; rope-byte-ref exhaustive check
    (let ((ok #t))
      (do ((i 0 (+ i 1))) ((>= i len-utf8))
        (unless (= (rope-byte-ref r-utf8 i) (bytevector-u8-ref bv-utf8 i))
          (set! ok #f)))
      (test-assert "R2 rope-byte-ref exhaustive multi-chunk parity" ok))
    (test-assert "R2 rope-byte-ref rejects empty rope"
      (raises-assertion? (lambda () (rope-byte-ref rope-empty 0))))
    (test-assert "R2 rope-byte-ref rejects out-of-range offset"
      (raises-assertion? (lambda () (rope-byte-ref r-utf8 len-utf8))))

    ;; rope-char-after & rope-char-before exhaustive valid-boundary sweep
    (let ((expected (string->list big-str))
          (after-rev '())
          (before-rev '()))
      (do ((b 0 (+ b 1))) ((> b len-utf8))
        (when (rope-valid-char-boundary? r-utf8 b)
          (when (< b len-utf8)
            (set! after-rev (cons (rope-char-after r-utf8 b) after-rev)))
          (when (> b 0)
            (set! before-rev (cons (rope-char-before r-utf8 b) before-rev)))))
      (test-equal "R2 rope-char-after exhaustive sweep matches rope->string"
        expected (reverse after-rev))
      (test-equal "R2 rope-char-before exhaustive sweep matches rope->string"
        expected (reverse before-rev)))

    ;; BOF/EOF/empty & mid-codepoint errors
    (test-equal "R2 rope-char-after at EOF returns #f" #f (rope-char-after r-utf8 len-utf8))
    (test-equal "R2 rope-char-before at BOF returns #f" #f (rope-char-before r-utf8 0))
    (test-equal "R2 rope-char-after on empty rope returns #f" #f (rope-char-after rope-empty 0))
    (test-equal "R2 rope-char-before on empty rope returns #f" #f (rope-char-before rope-empty 0))
    ;; Byte 2 is inside 2-byte 'λ' at [1..3)
    (test-assert "R2 rope-char-after rejects mid-codepoint offset"
      (raises-assertion? (lambda () (rope-char-after r-utf8 2))))
    (test-assert "R2 rope-char-before rejects mid-codepoint offset"
      (raises-assertion? (lambda () (rope-char-before r-utf8 2))))

    ;; Raw invalid bytes #vu8(#xE2 #x82 #xFF 0) -> #\xFFFD, #\xFFFD, #\xFFFD, #\nul
    (let* ((raw-bv #vu8(#xE2 #x82 #xFF 0))
           (r-raw (bytevector->rope raw-bv))
           (r-raw-multi (rope-concat (bytevector->rope (make-bytevector 600 65))
                                     (rope-concat r-raw
                                                  (bytevector->rope (make-bytevector 600 66))))))
      (test-equal "R2 rope-char-after raw invalid bytes + NUL"
        (list #\xFFFD #\xFFFD #\xFFFD #\nul #f)
        (list (rope-char-after r-raw 0)
              (rope-char-after r-raw 1)
              (rope-char-after r-raw 2)
              (rope-char-after r-raw 3)
              (rope-char-after r-raw 4)))
      (test-equal "R2 rope-char-before raw invalid bytes + NUL"
        (list #f #\xFFFD #\xFFFD #\xFFFD #\nul)
        (list (rope-char-before r-raw 0)
              (rope-char-before r-raw 1)
              (rope-char-before r-raw 2)
              (rope-char-before r-raw 3)
              (rope-char-before r-raw 4)))
      (test-equal "R2 rope-char-before/after raw bytes inside multi-chunk rope"
        (list #\A #\xFFFD #\xFFFD #\xFFFD #\nul #\B)
        (list (rope-char-before r-raw-multi 600)
              (rope-char-before r-raw-multi 601)
              (rope-char-before r-raw-multi 602)
              (rope-char-before r-raw-multi 603)
              (rope-char-before r-raw-multi 604)
              (rope-char-after  r-raw-multi 604))))

    ;; rope-forward-line: negative, 0, positive, BOF/EOF clamp + exact shortfall
    (let ((r-fl (string->rope "aa\nλ€\n\n😀z\n"))
          (fl (lambda (r off d)
                (call-with-values (lambda () (rope-forward-line r off d)) list))))
      ;; Rows: 0:[0..2), 1:[3..8), 2:[9..9), 3:[10..15), 4:[16..16) (total 16, max-row 4)
      (test-equal "R2 rope-forward-line delta=0 from mid-line" '(3 0) (fl r-fl 5 0))
      (test-equal "R2 rope-forward-line delta=1 default"
        '(9 0)
        (call-with-values (lambda () (rope-forward-line r-fl 5)) list))
      (test-equal "R2 rope-forward-line delta=2 to row 3" '(10 0) (fl r-fl 5 2))
      (test-equal "R2 rope-forward-line delta=3 to trailing empty row 4" '(16 0) (fl r-fl 5 3))
      (test-equal "R2 rope-forward-line EOF clamp shortfall +2" '(16 2) (fl r-fl 5 5))
      (test-equal "R2 rope-forward-line delta=-1 to row 0" '(0 0) (fl r-fl 5 -1))
      (test-equal "R2 rope-forward-line BOF clamp shortfall -3" '(0 -3) (fl r-fl 5 -4))
      (test-equal "R2 rope-forward-line empty rope delta=0/+1/-1"
        '((0 0) (0 1) (0 -1))
        (list (fl rope-empty 0 0) (fl rope-empty 0 1) (fl rope-empty 0 -1)))
      (test-assert "R2 rope-forward-line rejects mid-codepoint offset"
        (raises-assertion? (lambda () (rope-forward-line r-fl 4 1))))
      (test-assert "R2 rope-forward-line rejects non-exact-int delta"
        (raises-assertion? (lambda () (rope-forward-line r-fl 0 1.5)))))))

;;; ============================================================================
;;; Group 13: Finding P2 — Zero-Copy & Cursor-Driven Rope Slicing
;;; ============================================================================

(test-group "p2-cursor-slicing"
  (let* ((seg (bv-concat (string->utf8 "alpha\tλ€😀\x00\n")
                         #vu8(#xE2 #x82 #xFF 0)
                         (string->utf8 "omega\n")))
         (big-bv (apply bv-concat (make-list 180 seg)))
         (r-raw (bytevector->rope big-bv))
         (total (bytevector-length big-bv))
         (clean-seg "alpha\tλ€😀\x00\nomega\n")
         (clean-str (apply string-append (make-list 180 clean-seg)))
         (r-clean (string->rope clean-str))
         (clean-bv (rope->bytevector r-clean))
         (clean-total (bytevector-length clean-bv))
         ;; Locate first chunk boundary via chunk cursor
         (cc0 (make-rope-chunk-cursor r-raw 0))
         (seam1 (begin (rope-chunk-cursor-next-chunk! cc0)
                       (rope-chunk-cursor-chunk-start-byte cc0)))
         (seam2 (begin (rope-chunk-cursor-next-chunk! cc0)
                       (rope-chunk-cursor-chunk-start-byte cc0)))
         (raw-spans (list (cons 0 0)
                          (cons seam1 seam1)
                          (cons total total)
                          (cons 0 16)
                          (cons 6 12)
                          (cons (- seam1 12) (+ seam1 12))
                          (cons (- seam1 20) (+ seam2 20))
                          (cons 0 seam1)
                          (cons seam1 seam2)
                          (cons (- total 32) total)
                          (cons 0 total)))
         (clean-cc0 (make-rope-chunk-cursor r-clean 0))
         (clean-seam1 (begin (rope-chunk-cursor-next-chunk! clean-cc0)
                             (rope-chunk-cursor-chunk-start-byte clean-cc0)))
         (clean-seam2 (begin (rope-chunk-cursor-next-chunk! clean-cc0)
                             (rope-chunk-cursor-chunk-start-byte clean-cc0)))
         (clean-spans (list (cons 0 0)
                            (cons clean-seam1 clean-seam1)
                            (cons clean-total clean-total)
                            (cons 0 (rope-ceil-char-boundary r-clean 24))
                            (cons (rope-floor-char-boundary r-clean (- clean-seam1 12))
                                  (rope-ceil-char-boundary r-clean (+ clean-seam1 12)))
                            (cons (rope-floor-char-boundary r-clean (- clean-seam1 20))
                                  (rope-ceil-char-boundary r-clean (+ clean-seam2 20)))
                            (cons 0 clean-seam1)
                            (cons clean-seam1 clean-seam2)
                            (cons (rope-floor-char-boundary r-clean (- clean-total 32)) clean-total)
                            (cons 0 clean-total))))
    ;; Sub-bytevector helper
    (define (bv-sub bv s e)
      (let* ((n (- e s))
             (out (make-bytevector n 0)))
        (when (> n 0) (bytevector-copy! bv s out 0 n))
        out))

    ;; 1. rope-slice->bytevector & cursor slice parity (including raw bytes + seams)
    (let ((cc (make-rope-chunk-cursor r-raw 0))
          (ok-bv #t)
          (ok-lossy #t)
          (ok-strict #t))
      (for-each
       (lambda (sp)
         (let* ((s (car sp))
                (e (cdr sp))
                (want-bv (bv-sub big-bv s e))
                (got-bv1 (rope-slice->bytevector r-raw s e))
                (got-bv2 (rope-chunk-cursor-slice->bytevector! cc s e))
                (cur-off (rope-chunk-cursor-byte-offset cc))
                (at-end? (rope-chunk-cursor-at-end? cc)))
           (unless (and (bytevector=? got-bv1 want-bv)
                        (bytevector=? got-bv2 want-bv)
                        (= cur-off e)
                        (eq? at-end? (= e total)))
             (set! ok-bv #f))
           ;; Lossy string parity
           (let ((want-s (utf8->string-lossy want-bv))
                 (got-s1 (rope-slice->string r-raw s e #:lossy? #t))
                 (got-s2 (rope-chunk-cursor-slice->string! cc s e #:lossy? #t)))
             (unless (and (string=? got-s1 want-s)
                          (string=? got-s2 want-s)
                          (= (rope-chunk-cursor-byte-offset cc) e))
               (set! ok-lossy #f)))
           ;; Strict <result> parity (exact relative utf8-error-offset)
           (let ((want-r (utf8->string-strict want-bv))
                 (got-r1 (rope-slice->string r-raw s e #:lossy? #f))
                 (got-r2 (rope-chunk-cursor-slice->string! cc s e #:lossy? #f)))
             (cond
              ((ok? want-r)
               (unless (and (ok? got-r1) (ok? got-r2)
                            (string=? (ok-value got-r1) (ok-value want-r))
                            (string=? (ok-value got-r2) (ok-value want-r)))
                 (set! ok-strict #f)))
              (else
               (let ((wo (utf8-error-offset (err-error want-r))))
                 (unless (and (err? got-r1) (err? got-r2)
                              (= (utf8-error-offset (err-error got-r1)) wo)
                              (= (utf8-error-offset (err-error got-r2)) wo))
                   (set! ok-strict #f))))))))
       raw-spans)
      (test-assert "P2 raw-byte rope-slice->bytevector & cursor-slice! exact parity" ok-bv)
      (test-assert "P2 raw-byte rope-slice->string & cursor-slice->string! lossy parity" ok-lossy)
      (test-assert "P2 raw-byte strict <result> relative error-offset parity" ok-strict))

    ;; 2. Valid UTF-8 single-chunk, seam-straddling & non-monotonic re-seek parity
    (let ((cc (make-rope-chunk-cursor r-clean 0))
          (ok-clean #t))
      ;; Reverse order forces non-monotonic re-seeks on every step
      (for-each
       (lambda (sp)
         (let* ((s (car sp))
                (e (cdr sp))
                (want-bv (bv-sub clean-bv s e))
                (want-s (utf8->string-lossy want-bv))
                (got-s1 (rope-slice->string r-clean s e #:lossy? #t))
                (got-s2 (rope-chunk-cursor-slice->string! cc s e #:lossy? #t))
                (got-r1 (rope-slice->string r-clean s e #:lossy? #f))
                (got-r2 (rope-chunk-cursor-slice->string! cc s e #:lossy? #f)))
           (unless (and (string=? got-s1 want-s)
                        (string=? got-s2 want-s)
                        (ok? got-r1) (ok? got-r2)
                        (string=? (ok-value got-r1) want-s)
                        (string=? (ok-value got-r2) want-s)
                        (= (rope-chunk-cursor-byte-offset cc) e))
             (set! ok-clean #f))))
       (reverse clean-spans))
      (test-assert "P2 valid UTF-8 slicing parity across seams & non-monotonic re-seeks" ok-clean))

    ;; 3. Sequential line-by-line cursor slicing across entire multi-chunk rope
    (let ((lc (make-rope-line-cursor r-raw 0))
          (cc (make-rope-chunk-cursor r-raw 0))
          (ok-seq #t))
      (let lp ()
        (call-with-values (lambda () (rope-line-cursor-next! lc))
          (lambda (s e)
            (when s
              (let ((got (rope-chunk-cursor-slice->string! cc s e #:lossy? #t))
                    (want (rope-slice->string r-raw s e #:lossy? #t)))
                (unless (and (string=? got want)
                             (= (rope-chunk-cursor-byte-offset cc) e))
                  (set! ok-seq #f)))
              (lp)))))
      (test-assert "P2 sequential line-cursor + chunk-cursor slice! full parity" ok-seq))

    ;; 4. INV-E2 bounds & type validation
    (let ((cc (make-rope-chunk-cursor r-clean 0)))
      (test-assert "P2 cursor-slice->bytevector! rejects non-cursor"
        (raises-assertion? (lambda () (rope-chunk-cursor-slice->bytevector! 'bad 0 0))))
      (test-assert "P2 cursor-slice->string! rejects non-cursor"
        (raises-assertion? (lambda () (rope-chunk-cursor-slice->string! 'bad 0 0))))
      (test-assert "P2 cursor-slice->bytevector! rejects inverted range"
        (raises-assertion? (lambda () (rope-chunk-cursor-slice->bytevector! cc 5 3))))
      (test-assert "P2 cursor-slice->string! rejects past-EOF range"
        (raises-assertion? (lambda () (rope-chunk-cursor-slice->string! cc 0 (+ clean-total 1))))))))

;;; ============================================================================
;;; Group 14: Finding R3 — Persistent <sumtree-map>, <sumtree-set>, G1 & G2
;;; ============================================================================

(test-group "r3-sumtree-map-and-set"
  ;; 1. Empty <sumtree-map> behavior (plain & augmented)
  (let ((me (make-sumtree-map <))
        (ma (make-sumtree-map <
                              #:empty-aug 0
                              #:entry-aug (lambda (_k v) v)
                              #:add-aug +))
        (mf (make-sumtree-map <
                              #:empty-aug #f
                              #:entry-aug (lambda (_k v) v)
                              #:add-aug (lambda (a b) (if (and a b) (max a b) (or a b))))))
    (test-assert "R3 empty map predicate" (sumtree-map? me))
    (test-assert "R3 empty map empty?" (sumtree-map-empty? me))
    (test-equal "R3 empty map size" 0 (sumtree-map-size me))
    (test-assert "R3 empty map key<?" (eq? (sumtree-map-key<? me) <))
    (test-assert "R3 empty map tree is sumtree" (sumtree? (sumtree-map-tree me)))
    (test-assert "R3 empty plain map not augmented" (not (sumtree-map-augmented? me)))
    (test-equal "R3 empty plain aug-summary is #f" #f (sumtree-map-aug-summary me))
    (test-assert "R3 empty aug map augmented?" (sumtree-map-augmented? ma))
    (test-equal "R3 empty aug-summary is empty-aug (0)" 0 (sumtree-map-aug-summary ma))
    (test-assert "R3 empty aug map with #:empty-aug #f is augmented?" (sumtree-map-augmented? mf))
    (test-equal "R3 empty aug map with #:empty-aug #f summary" #f (sumtree-map-aug-summary mf))
    (test-assert "R3 clear on empty preserves eq?" (eq? (sumtree-map-clear me) me))
    (test-equal "R3 empty ref default" 'miss (sumtree-map-ref me 0 'miss))
    (test-equal "R3 empty entry" #f (sumtree-map-entry me 0))
    (test-assert "R3 empty contains?" (not (sumtree-map-contains? me 0)))
    (test-equal "R3 empty min/max" '(#f #f) (list (sumtree-map-min-entry me) (sumtree-map-max-entry me)))
    (test-equal "R3 empty bounds" '(#f #f #f #f)
                (list (sumtree-map-lower-bound me 0)
                      (sumtree-map-upper-bound me 0)
                      (sumtree-map-floor-entry me 0)
                      (sumtree-map-prev-entry me 0)))
    (test-assert "R3 empty delete preserves eq?" (eq? (sumtree-map-delete me 0) me))
    (test-assert "R3 empty delete-range preserves eq?" (eq? (sumtree-map-delete-range me 0 10) me))
    (test-assert "R3 empty update 3-arg preserves eq?"
      (eq? (sumtree-map-update me 0 (lambda (v) (+ v 1))) me))
    (test-equal "R3 empty update 4-arg inserts" '((0 . 1))
                (sumtree-map->alist (sumtree-map-update me 0 (lambda (v) (+ v 1)) 0)))
    (test-assert "R3 empty filter/map preserve eq?"
      (and (eq? (sumtree-map-filter (lambda (_k _v) #t) me) me)
           (eq? (sumtree-map-map (lambda (_k v) v) me) me)))
    (test-assert "R3 empty invariants"
      (and (sumtree-map-check-invariants! me)
           (sumtree-map-check-invariants! ma)
           (sumtree-map-check-invariants! mf))))

  ;; 2. Point insert/update/delete/bounds/cursor/bulk on height-1 & height-3 (N=500, with 0 & negatives)
  (let* ((m0 (make-sumtree-map <))
         ;; Stored #f value at key 0 distinguished from absent key
         (m1 (sumtree-map-insert m0 0 #f))
         (m1-noop (sumtree-map-insert m1 0 #f))
         (m2 (sumtree-map-insert (sumtree-map-insert m1 -10 'neg) 10 'pos))
         (m2-over (sumtree-map-insert m2 0 'zero))
         ;; Update 4-arg with explicit #f default on absent key
         (m3 (sumtree-map-update m2 5 (lambda (v) (if v 'had 'was-false)) #f))
         ;; Build N=500 even keys [-500, 498] in scrambled order (tests prepend, interior, append)
         (m500 (let loop ((i 0) (acc (make-sumtree-map <)))
                 (if (>= i 500)
                     acc
                     (let ((k (* (- (modulo (* i 173) 500) 250) 2)))
                       (loop (+ i 1) (sumtree-map-insert acc k (* k 3))))))))
    (test-assert "R3 key 0 with #f value is present" (sumtree-map-contains? m1 0))
    (test-equal "R3 key 0 entry is (0 . #f)" '(0 . #f) (sumtree-map-entry m1 0))
    (test-equal "R3 key 0 ref returns #f not default" #f (sumtree-map-ref m1 0 'fallback))
    (test-equal "R3 absent key ref returns default" 'fallback (sumtree-map-ref m1 1 'fallback))
    (test-assert "R3 identical insert preserves eq?" (eq? m1-noop m1))
    (test-equal "R3 overwrite updates value" 'zero (sumtree-map-ref m2-over 0))
    (test-equal "R3 original immutable map unchanged" #f (sumtree-map-ref m2 0 'missing))
    (test-equal "R3 update 4-arg with #f default" 'was-false (sumtree-map-ref m3 5))
    (test-assert "R3 update 3-arg absent preserves eq?"
      (eq? (sumtree-map-update m2 99 (lambda (v) v)) m2))
    (test-assert "R3 update 3-arg unchanged eq? value preserves eq?"
      (eq? (sumtree-map-update m2 10 (lambda (v) v)) m2))
    (test-assert "R3 delete absent preserves eq?"
      (eq? (sumtree-map-delete m2 42) m2))
    (test-assert "R3 N=500 map invariants & height >= 3"
      (and (sumtree-map-check-invariants! m500)
           (= (sumtree-map-size m500) 500)
           (>= (sumtree-height (sumtree-map-tree m500)) 3)))
    (test-equal "R3 N=500 min/max" '((-500 . -1500) (498 . 1494))
                (list (sumtree-map-min-entry m500) (sumtree-map-max-entry m500)))

    ;; Exhaustive 4-bound checks on exact hits, odd gaps, < min, > max, and key 0
    (let ((bounds-ok #t))
      (for-each
       (lambda (probe)
         (let* ((want-lb (cond ((> probe 498) #f)
                               ((< probe -500) '(-500 . -1500))
                               (else (let ((k (if (even? probe) probe (+ probe 1))))
                                       (cons k (* k 3))))))
                (want-ub (cond ((>= probe 498) #f)
                               ((< probe -500) '(-500 . -1500))
                               (else (let ((k (if (even? probe) (+ probe 2) (+ probe 1))))
                                       (cons k (* k 3))))))
                (want-fl (cond ((< probe -500) #f)
                               ((> probe 498) '(498 . 1494))
                               (else (let ((k (if (even? probe) probe (- probe 1))))
                                       (cons k (* k 3))))))
                (want-pr (cond ((<= probe -500) #f)
                               ((> probe 498) '(498 . 1494))
                               (else (let ((k (if (even? probe) (- probe 2) (- probe 1))))
                                       (cons k (* k 3)))))))
           (unless (and (equal? (sumtree-map-lower-bound m500 probe) want-lb)
                        (equal? (sumtree-map-upper-bound m500 probe) want-ub)
                        (equal? (sumtree-map-floor-entry m500 probe) want-fl)
                        (equal? (sumtree-map-prev-entry m500 probe) want-pr))
             (set! bounds-ok #f))))
       '(-600 -501 -500 -499 -101 -100 -99 -2 -1 0 1 2 11 12 13 497 498 499 999))
      (test-assert "R3 N=500 all 4 bounds exact across hits/gaps/0/extremes" bounds-ok))

    ;; Cursor: forward, reverse, #:from-key 0 (inclusive & exclusive), seek-forward!
    (let* ((c0 (sumtree-map-cursor m500 #:from-key 0 #:inclusive? #t))
           (c0-ex (sumtree-map-cursor m500 #:from-key 0 #:inclusive? #f))
           (cend (sumtree-map-cursor m500 #:at 'end)))
      (test-equal "R3 cursor #:from-key 0 inclusive" '(0 . 0) (sumtree-cursor-item c0))
      (test-equal "R3 cursor next! after 0" '(2 . 6) (sumtree-cursor-next! c0))
      (test-equal "R3 cursor prev! back to 0" '(0 . 0) (sumtree-cursor-prev! c0))
      (test-equal "R3 cursor prev! before 0" '(-2 . -6) (sumtree-cursor-prev! c0))
      (test-equal "R3 cursor #:from-key 0 exclusive" '(2 . 6) (sumtree-cursor-item c0-ex))
      (test-equal "R3 cursor seek-forward! to >= 100" '(100 . 300)
                  (sumtree-cursor-seek-forward! c0-ex (lambda (k) (>= k 100))))
      (test-equal "R3 cursor from 'end prev! is max" '(498 . 1494)
                  (sumtree-cursor-prev! cend)))

    ;; Range queries & delete-range (open, closed, half-open, key 0, unbounded #f, no-op eq?)
    (test-equal "R3 range->alist [0, 6)" '((0 . 0) (2 . 6) (4 . 12))
                (sumtree-map-range->alist m500 #:start-key 0 #:end-key 6))
    (test-equal "R3 range->alist (0, 6]" '((2 . 6) (4 . 12) (6 . 18))
                (sumtree-map-range->alist m500 #:start-key 0 #:end-key 6
                                          #:start-inclusive? #f #:end-inclusive? #t))
    (test-equal "R3 range->alist [0, 0]" '((0 . 0))
                (sumtree-map-range->alist m500 #:start-key 0 #:end-key 0
                                          #:start-inclusive? #t #:end-inclusive? #t))
    (test-equal "R3 range->alist [0, 0)" '()
                (sumtree-map-range->alist m500 #:start-key 0 #:end-key 0))
    (test-equal "R3 range->alist (-inf, -496)" '((-500 . -1500) (-498 . -1494))
                (sumtree-map-range->alist m500 #:end-key -496))
    (test-equal "R3 range->alist [494, +inf)" '((494 . 1482) (496 . 1488) (498 . 1494))
                (sumtree-map-range->alist m500 #:start-key 494))
    (let* ((d-noop (sumtree-map-delete-range m500 1 2)) ; empty intersection (only even keys)
           (d-mid (sumtree-map-delete-range m500 -10 10 #:start-inclusive? #t #:end-inclusive? #f))
           (d-low (sumtree-map-delete-range m500 #f 0 #:end-inclusive? #f))
           (d-high (sumtree-map-delete-range m500 0 #f #:start-inclusive? #f)))
      (test-assert "R3 delete-range empty intersection preserves eq?" (eq? d-noop m500))
      (test-assert "R3 delete-range [-10, 10) invariants & size 490"
        (and (sumtree-map-check-invariants! d-mid)
             (= (sumtree-map-size d-mid) 490)
             (not (sumtree-map-contains? d-mid -10))
             (not (sumtree-map-contains? d-mid 0))
             (sumtree-map-contains? d-mid 10)))
      (test-assert "R3 delete-range (-inf, 0) keeps >= 0"
        (and (sumtree-map-check-invariants! d-low)
             (equal? (sumtree-map-min-entry d-low) '(0 . 0))
             (= (sumtree-map-size d-low) 250)))
      (test-assert "R3 delete-range (0, +inf) keeps <= 0"
        (and (sumtree-map-check-invariants! d-high)
             (equal? (sumtree-map-max-entry d-high) '(0 . 0))
             (= (sumtree-map-size d-high) 251))))

    ;; Bulk constructors (alist->sumtree-map last-wins, from-sorted-vector) & bulk G1 ops
    (let* ((raw-alist '((3 . a) (1 . x) (2 . m) (1 . y) (3 . b) (0 . z)))
           (raw-copy (map (lambda (p) (cons (car p) (cdr p))) raw-alist))
           (ma (alist->sumtree-map < raw-alist))
           (mv (sumtree-map-from-sorted-vector < '#((0 . z) (1 . y) (2 . m) (3 . b))))
           (f-all (sumtree-map-filter (lambda (_k _v) #t) m500))
           (f-none (sumtree-map-filter (lambda (_k _v) #f) m500))
           (f-pos (sumtree-map-filter (lambda (k _v) (> k 0)) m500))
           (mp-id (sumtree-map-map (lambda (_k v) v) m500))
           (mp-inc (sumtree-map-map (lambda (_k v) (+ v 1)) m500))
           (mg-rw (sumtree-map-merge
                   (alist->sumtree-map < '((1 . 10) (2 . 20) (4 . 40)))
                   (alist->sumtree-map < '((2 . 200) (3 . 300)))))
           (mg-sum (sumtree-map-merge
                    (alist->sumtree-map < '((1 . 10) (2 . 20) (4 . 40)))
                    (alist->sumtree-map < '((2 . 200) (3 . 300)))
                    (lambda (_k v1 v2) (+ v1 v2)))))
      (test-equal "R3 alist->sumtree-map does not mutate input" raw-copy raw-alist)
      (test-equal "R3 alist->sumtree-map last-wins sorted"
                  '((0 . z) (1 . y) (2 . m) (3 . b))
                  (sumtree-map->alist ma))
      (test-equal "R3 from-sorted-vector matches alist"
                  (sumtree-map->alist ma) (sumtree-map->alist mv))
      (test-assert "R3 filter keep-all preserves eq?" (eq? f-all m500))
      (test-assert "R3 filter keep-none returns empty" (sumtree-map-empty? f-none))
      (test-assert "R3 filter G1 positive keys invariants & count"
        (and (sumtree-map-check-invariants! f-pos)
             (= (sumtree-map-size f-pos) 249)
             (equal? (sumtree-map-min-entry f-pos) '(2 . 6))))
      (test-assert "R3 map identity preserves eq?" (eq? mp-id m500))
      (test-assert "R3 map +1 invariants & sample"
        (and (sumtree-map-check-invariants! mp-inc)
             (= (sumtree-map-ref mp-inc 0) 1)
             (= (sumtree-map-ref mp-inc 498) 1495)))
      (test-equal "R3 merge right-wins" '((1 . 10) (2 . 200) (3 . 300) (4 . 40))
                  (sumtree-map->alist mg-rw))
      (test-equal "R3 merge custom resolver" '((1 . 10) (2 . 220) (3 . 300) (4 . 40))
                  (sumtree-map->alist mg-sum))
      (test-equal "R3 keys/values/vector/fold parity"
                  (list '(0 1 2 3) '(z y m b) '#((0 . z) (1 . y) (2 . m) (3 . b)) 6)
                  (list (sumtree-map-keys ma)
                        (sumtree-map-values ma)
                        (sumtree-map->vector ma)
                        (sumtree-map-fold (lambda (k _v acc) (+ k acc)) 0 ma))))

    ;; Augmented map max-value pruning (G2)
    (let* ((mmax (let loop ((i 0) (acc (make-sumtree-map
                                        <
                                        #:empty-aug -1
                                        #:entry-aug (lambda (_k v) v)
                                        #:add-aug max)))
                   (if (>= i 200)
                       acc
                       (let ((val (if (= (modulo i 25) 0) 1000 (modulo i 20))))
                         (loop (+ i 1) (sumtree-map-insert acc i val))))))
           (pruned-hits '())
           (leaf-calls 0))
      (sumtree-map-query-aug
       (lambda (k v)
         (set! leaf-calls (+ leaf-calls 1))
         (set! pruned-hits (cons (cons k v) pruned-hits)))
       mmax
       #:prune-aug? (lambda (sub-max) (< sub-max 500)))
      (test-equal "R3 query-aug max-pruning visits exact 8 high-value entries"
                  '((0 . 1000) (25 . 1000) (50 . 1000) (75 . 1000)
                    (100 . 1000) (125 . 1000) (150 . 1000) (175 . 1000))
                  (reverse pruned-hits))
      (test-equal "R3 query-aug leaf callback count exact" 8 leaf-calls))

    ;; INV-E2 &assertion validation
    (test-assert "R3 make-sumtree-map rejects non-proc key<?"
      (raises-assertion? (lambda () (make-sumtree-map 'bad))))
    (test-assert "R3 make-sumtree-map rejects partial aug kwargs"
      (raises-assertion? (lambda () (make-sumtree-map < #:empty-aug 0 #:entry-aug (lambda (_k v) v)))))
    (test-assert "R3 from-sorted-vector rejects unsorted keys"
      (raises-assertion? (lambda () (sumtree-map-from-sorted-vector < '#((2 . a) (1 . b))))))
    (test-assert "R3 from-sorted-vector rejects duplicate keys"
      (raises-assertion? (lambda () (sumtree-map-from-sorted-vector < '#((1 . a) (1 . b))))))
    (test-assert "R3 query-aug rejects plain map"
      (raises-assertion? (lambda () (sumtree-map-query-aug (lambda (_k _v) #f) m500))))
    (test-assert "R3 merge rejects mismatched comparators"
      (raises-assertion? (lambda () (sumtree-map-merge (make-sumtree-map <) (make-sumtree-map >))))))

  ;; 3. <sumtree-set> operations, string-copy eq? preservation & mismatched comparator rejection
  (let* ((s1 (list->sumtree-set < '(5 1 3 1 9 7 3 0 -2)))
         (s2 (list->sumtree-set < '(0 2 3 4 7 8 10)))
         (ss (list->sumtree-set string<? '("alpha" "beta" "gamma")))
         (ss-dup (sumtree-set-add ss (string-copy "beta")))
         (su (sumtree-set-union s1 s2))
         (si (sumtree-set-intersection s1 s2))
         (sd (sumtree-set-difference s1 s2))
         (sf (sumtree-set-filter even? su))
         (sr (sumtree-set-delete-range su 0 7))
         (range-acc '()))
    (sumtree-set-for-each-range (lambda (k) (set! range-acc (cons k range-acc)))
                                su #:start-key 0 #:end-key 7 #:end-inclusive? #t)
    (test-assert "R3 set predicate & invariants"
      (and (sumtree-set? s1)
           (sumtree-set-check-invariants! s1)
           (sumtree-set-check-invariants! su)
           (sumtree-set-check-invariants! si)
           (sumtree-set-check-invariants! sd)
           (sumtree-set-check-invariants! sf)
           (sumtree-set-check-invariants! sr)))
    (test-equal "R3 set dedup sorted list" '(-2 0 1 3 5 7 9) (sumtree-set->list s1))
    (test-equal "R3 set ->vector" '#(-2 0 1 3 5 7 9) (sumtree-set->vector s1))
    (test-assert "R3 set add fresh equal string preserves eq?" (eq? ss-dup ss))
    (test-equal "R3 set bounds around 3" '(0 9 3 5 3 1)
                (list (sumtree-set-min (sumtree-set-delete s1 -2))
                      (sumtree-set-max s1)
                      (sumtree-set-lower-bound s1 3)
                      (sumtree-set-upper-bound s1 3)
                      (sumtree-set-floor s1 3)
                      (sumtree-set-prev s1 3)))
    (test-equal "R3 set union" '(-2 0 1 2 3 4 5 7 8 9 10) (sumtree-set->list su))
    (test-equal "R3 set intersection" '(0 3 7) (sumtree-set->list si))
    (test-equal "R3 set difference" '(-2 1 5 9) (sumtree-set->list sd))
    (test-equal "R3 set filter even" '(-2 0 2 4 8 10) (sumtree-set->list sf))
    (test-equal "R3 set delete-range [0, 7)" '(-2 7 8 9 10) (sumtree-set->list sr))
    (test-equal "R3 set for-each-range [0, 7]" '(0 1 2 3 4 5 7) (reverse range-acc))
    (test-assert "R3 set subset? & equal?"
      (and (sumtree-set-subset? si s1)
           (sumtree-set-subset? si s2)
           (sumtree-set-subset? s1 su)
           (not (sumtree-set-subset? su s1))
           (sumtree-set-equal? (sumtree-set-union si sd) s1)
           (not (sumtree-set-equal? s1 s2))))
    (test-equal "R3 set fold sum" 23 (sumtree-set-fold + 0 s1))
    (test-assert "R3 set union rejects mismatched comparator"
      (raises-assertion? (lambda () (sumtree-set-union s1 (make-sumtree-set >))))))

  ;; 4. 2,000-op environment-seeded PRNG oracle fuzz on augmented <sumtree-map>
  (let* ((rng (make-prng (derive-seed (test-seed) 'r3-map)))
         (ref-insert (lambda (al k v)
                       (let lp ((xs al))
                         (cond
                          ((null? xs) (list (cons k v)))
                          ((< k (caar xs)) (cons (cons k v) xs))
                          ((= k (caar xs)) (cons (cons k v) (cdr xs)))
                          (else (cons (car xs) (lp (cdr xs))))))))
         (ref-delete (lambda (al k)
                       (let lp ((xs al))
                         (cond
                          ((null? xs) '())
                          ((= k (caar xs)) (cdr xs))
                          (else (cons (car xs) (lp (cdr xs))))))))
         (ref-delete-range (lambda (al lo hi si? ei?)
                             (let lp ((xs al) (acc '()))
                               (if (null? xs)
                                   (reverse acc)
                                   (let* ((p (car xs))
                                          (k (car p))
                                          (in-lo? (or (not lo) (if si? (>= k lo) (> k lo))))
                                          (in-hi? (or (not hi) (if ei? (<= k hi) (< k hi)))))
                                     (if (and in-lo? in-hi?)
                                         (lp (cdr xs) acc)
                                         (lp (cdr xs) (cons p acc))))))))
         (ref-filter (lambda (pred al)
                       (let lp ((xs al) (acc '()))
                         (if (null? xs)
                             (reverse acc)
                             (lp (cdr xs)
                                 (if (pred (caar xs) (cdar xs))
                                     (cons (car xs) acc)
                                     acc))))))
         (ref-merge (lambda (a1 a2 resolve)
                      (let lp ((x a1) (y a2) (acc '()))
                        (cond
                         ((null? x) (append (reverse acc) y))
                         ((null? y) (append (reverse acc) x))
                         ((< (caar x) (caar y)) (lp (cdr x) y (cons (car x) acc)))
                         ((< (caar y) (caar x)) (lp x (cdr y) (cons (car y) acc)))
                         (else (lp (cdr x) (cdr y)
                                   (cons (cons (caar x)
                                               (if resolve
                                                   (resolve (caar x) (cdar x) (cdar y))
                                                   (cdar y)))
                                         acc)))))))
         (ref-sum (lambda (al)
                    (let lp ((xs al) (s 0))
                      (if (null? xs) s (lp (cdr xs) (+ s (cdar xs)))))))
         (ref-lb (lambda (al k)
                   (let lp ((xs al))
                     (cond ((null? xs) #f) ((>= (caar xs) k) (car xs)) (else (lp (cdr xs)))))))
         (ref-ub (lambda (al k)
                   (let lp ((xs al))
                     (cond ((null? xs) #f) ((> (caar xs) k) (car xs)) (else (lp (cdr xs)))))))
         (ref-fl (lambda (al k)
                   (let lp ((xs al) (best #f))
                     (cond ((null? xs) best)
                           ((<= (caar xs) k) (lp (cdr xs) (car xs)))
                           (else best)))))
         (ref-pr (lambda (al k)
                   (let lp ((xs al) (best #f))
                     (cond ((null? xs) best)
                           ((< (caar xs) k) (lp (cdr xs) (car xs)))
                           (else best)))))
         (oracle-ok #t))
    (let loop ((step 0)
               (m (make-sumtree-map <
                                    #:empty-aug 0
                                    #:entry-aug (lambda (_k v) v)
                                    #:add-aug +))
               (ref '()))
      (when (and oracle-ok (< step 2000))
        (let* ((op (rng 100))
               (k (- (rng 241) 120))
               (v (- (rng 201) 100)))
          (call-with-values
            (lambda ()
              (cond
               ((< op 35) ; insert / overwrite
                (values (sumtree-map-insert m k v) (ref-insert ref k v)))
               ((< op 48) ; update 3-arg
                (let ((fn (lambda (old) (+ old 3))))
                  (values (sumtree-map-update m k fn)
                          (let ((found (assv k ref)))
                            (if found (ref-insert ref k (fn (cdr found))) ref)))))
               ((< op 60) ; update 4-arg
                (let ((fn (lambda (old) (- old 2))))
                  (values (sumtree-map-update m k fn v)
                          (let ((found (assv k ref)))
                            (ref-insert ref k (fn (if found (cdr found) v)))))))
               ((< op 78) ; delete
                (values (sumtree-map-delete m k) (ref-delete ref k)))
               ((< op 85) ; delete-range
                (let* ((a (- (rng 241) 120))
                       (b (- (rng 241) 120))
                       (lo (if (= (rng 10) 0) #f (min a b)))
                       (hi (if (= (rng 10) 0) #f (max a b)))
                       (si? (= (rng 2) 0))
                       (ei? (= (rng 2) 0)))
                  (values (sumtree-map-delete-range m lo hi
                                                    #:start-inclusive? si?
                                                    #:end-inclusive? ei?)
                          (ref-delete-range ref lo hi si? ei?))))
               ((< op 90) ; filter
                (let ((mod (+ 2 (rng 4))))
                  (values (sumtree-map-filter (lambda (ek _ev) (not (= (modulo ek mod) 0))) m)
                          (ref-filter (lambda (ek _ev) (not (= (modulo ek mod) 0))) ref))))
               ((< op 95) ; map
                (let ((delta (- (rng 5) 2)))
                  (values (sumtree-map-map (lambda (_ek ev) (+ ev delta)) m)
                          (map (lambda (p) (cons (car p) (+ (cdr p) delta))) ref))))
               (else ; merge with small random map
                (let* ((sz (+ 1 (rng 8)))
                       (pairs (let mk ((j 0) (acc '()))
                                (if (>= j sz)
                                    acc
                                    (mk (+ j 1)
                                        (cons (cons (- (rng 241) 120) (- (rng 201) 100)) acc)))))
                       (m2 (alist->sumtree-map < pairs))
                       (r2 (sumtree-map->alist m2))
                       (res (if (= (rng 2) 0) #f (lambda (_ek v1 v2) (+ v1 v2)))))
                  (values (sumtree-map-merge m m2 res)
                          (ref-merge ref r2 res))))))
            (lambda (m2 ref2)
              (unless (and (sumtree-map-check-invariants! m2)
                           (= (sumtree-map-size m2) (length ref2))
                           (= (sumtree-map-aug-summary m2) (ref-sum ref2)))
                (set! oracle-ok #f))
              (when (and oracle-ok (= (modulo step 25) 0))
                (let* ((p (- (rng 261) 130))
                       (r1 (- (rng 241) 120))
                       (r2 (- (rng 241) 120))
                       (lo (min r1 r2))
                       (hi (max r1 r2))
                       (si? (= (rng 2) 0))
                       (ei? (= (rng 2) 0))
                       (want-range
                        (ref-filter (lambda (ek _ev)
                                      (and (if si? (>= ek lo) (> ek lo))
                                           (if ei? (<= ek hi) (< ek hi))))
                                    ref2)))
                  (unless (and (equal? (sumtree-map->alist m2) ref2)
                               (equal? (sumtree-map-lower-bound m2 p) (ref-lb ref2 p))
                               (equal? (sumtree-map-upper-bound m2 p) (ref-ub ref2 p))
                               (equal? (sumtree-map-floor-entry m2 p) (ref-fl ref2 p))
                               (equal? (sumtree-map-prev-entry m2 p) (ref-pr ref2 p))
                               (equal? (sumtree-map-range->alist m2
                                                                 #:start-key lo #:end-key hi
                                                                 #:start-inclusive? si?
                                                                 #:end-inclusive? ei?)
                                       want-range))
                    (set! oracle-ok #f))))
              (loop (+ step 1) m2 ref2))))))
    (test-assert "R3 2,000-op PRNG oracle fuzz parity on augmented <sumtree-map>" oracle-ok)))

;;; =====================================================================
;;; P4 / P5 / R6 Optimizations: Bulk Fanout-12, Packed In-Place Masks,
;;; and Deduplicated Rope Validation/Encoding
;;; =====================================================================

(test-group "p4-p5-r6-optimizations"
  ;; --- P4: Closed-form cap=12 bulk partitioning in sumtree-from-list/vector ---
  (let ((int-spec (make-sumtree-spec
                   #:empty-summary 0
                   #:add-summary +
                   #:item-summary identity))
        (all-ok #t))
    (for-each
     (lambda (n)
       (let* ((xs (iota n 1))
              (vec (list->vector xs))
              (tl (sumtree-from-list int-spec xs))
              (tv (sumtree-from-vector int-spec vec))
              (want-sum (quotient (* n (+ n 1)) 2)))
         (unless (and (sumtree-check-invariants! tl)
                      (sumtree-check-invariants! tv)
                      (= (sumtree-item-count tl) n)
                      (= (sumtree-item-count tv) n)
                      (= (sumtree-summary tl) want-sum)
                      (= (sumtree-summary tv) want-sum)
                      (equal? (sumtree->list tl) xs)
                      (equal? (sumtree->list tv) xs))
           (set! all-ok #f))))
     (append (iota 40 1) '(144 145 1728 1729)))
    (test-assert "P4 sumtree-from-list/vector invariants & round-trip across 1..40, 144..1729"
                 all-ok)
    (test-equal "P4 cap=12 height at 12^2=144 is 2"
                2 (sumtree-height (sumtree-from-vector int-spec (make-vector 144 1))))
    (test-equal "P4 cap=12 height at 12^2+1=145 is 3"
                3 (sumtree-height (sumtree-from-vector int-spec (make-vector 145 1))))
    (test-equal "P4 cap=12 height at 12^3=1728 is 3"
                3 (sumtree-height (sumtree-from-vector int-spec (make-vector 1728 1))))
    (test-equal "P4 cap=12 height at 12^3+1=1729 is 4"
                4 (sumtree-height (sumtree-from-vector int-spec (make-vector 1729 1))))
    (test-equal "P4 cap=12 height at 12^4=20736 is 4"
                4 (sumtree-height (sumtree-from-vector int-spec (make-vector 20736 1))))
    (test-equal "P4 cap=12 height at 12^4+1=20737 is 5"
                5 (sumtree-height (sumtree-from-vector int-spec (make-vector 20737 1)))))

  ;; --- P5: In-place mask scans, packed fixnum point/counts, single-mask byte->count ---
  (let ((sum-bv (make-bytevector 88 0)))
    ;; 1) Full 1024-newline chunk: row=1024, col=0, chars=1024, utf16=1024
    (let ((bv (make-bytevector 1024 10))
          (masks (make-bytevector (* 8 GM_CHUNK_MASKS_LEN) 0)))
      (gm-chunk-analyze! bv masks sum-bv)
      (test-equal "P5 offset 0 point is 0" 0 (gm-chunk-byte->point masks 0))
      (test-equal "P5 offset 0 counts is 0" 0 (gm-chunk-byte->counts masks 0))
      (test-equal "P5 offset 0 count(0) is 0" 0 (gm-chunk-byte->count masks 0 0))
      (test-equal "P5 offset 0 count(1) is 0" 0 (gm-chunk-byte->count masks 1 0))
      (let ((pt (gm-chunk-byte->point masks 1024))
            (cts (gm-chunk-byte->counts masks 1024)))
        (test-equal "P5 1024-newline packed point == (1024 << 11) | 0"
                    (ash 1024 11) pt)
        (test-equal "P5 1024-newline unpacked (row . col)"
                    '(1024 . 0) (cons (ash pt -11) (logand pt #x7FF)))
        (test-equal "P5 1024-newline unpacked (chars . utf16)"
                    '(1024 . 1024) (cons (ash cts -11) (logand cts #x7FF)))
        (test-equal "P5 1024-newline byte->count chars" 1024 (gm-chunk-byte->count masks 0 1024))
        (test-equal "P5 1024-newline byte->count utf16" 1024 (gm-chunk-byte->count masks 1 1024))))

    ;; 2) Full 1024-ASCII single-line chunk: row=0, col=1024, chars=1024, utf16=1024
    (let ((bv (make-bytevector 1024 97))
          (masks (make-bytevector (* 8 GM_CHUNK_MASKS_LEN) 0)))
      (gm-chunk-analyze! bv masks sum-bv)
      (let ((pt (gm-chunk-byte->point masks 1024))
            (cts (gm-chunk-byte->counts masks 1024)))
        (test-equal "P5 1024-ASCII packed point == (0 << 11) | 1024" 1024 pt)
        (test-equal "P5 1024-ASCII packed counts == (1024 << 11) | 1024"
                    (logior (ash 1024 11) 1024) cts)))

    ;; 3) 256 x 4-byte emoji 1024 B chunk: chars=256, utf16=512
    (let ((bv (string->utf8 (apply string-append (make-list 256 "😀"))))
          (masks (make-bytevector (* 8 GM_CHUNK_MASKS_LEN) 0)))
      (gm-chunk-analyze! bv masks sum-bv)
      (let ((cts (gm-chunk-byte->counts masks 1024)))
        (test-equal "P5 256-emoji unpacked (chars . utf16)"
                    '(256 . 512) (cons (ash cts -11) (logand cts #x7FF)))
        (test-equal "P5 256-emoji byte->count chars at 1024" 256 (gm-chunk-byte->count masks 0 1024))
        (test-equal "P5 256-emoji byte->count utf16 at 1024" 512 (gm-chunk-byte->count masks 1 1024))
        (test-equal "P5 256-emoji byte->count chars at 512" 128 (gm-chunk-byte->count masks 0 512))
        (test-equal "P5 256-emoji byte->count utf16 at 512" 256 (gm-chunk-byte->count masks 1 512))))

    ;; 4) Multi-block 128 B seams on mixed UTF-8 + newlines (1024 B = 64 x 16-byte units)
    ;;    Each 16-byte unit: "abcd" (4B) + "λ" (2B) + "😀" (4B) + "efghi" (5B) + "\n" (1B)
    ;;    = 16 bytes, 12 chars, 13 utf16 units, 1 newline.
    (let* ((unit "abcdλ😀efghi\n")
           (bv (string->utf8 (apply string-append (make-list 64 unit))))
           (masks (make-bytevector (* 8 GM_CHUNK_MASKS_LEN) 0))
           (seam-ok #t))
      (gm-chunk-analyze! bv masks sum-bv)
      (for-each
       (lambda (off)
         (let* ((pt (gm-chunk-byte->point masks off))
                (got-pt (cons (ash pt -11) (logand pt #x7FF)))
                (want-pt (flat-byte->point bv off))
                (cts (gm-chunk-byte->counts masks off))
                (mc (ash cts -11))
                (mu16 (logand cts #x7FF))
                (sc (gm-chunk-byte->count masks 0 off))
                (su16 (gm-chunk-byte->count masks 1 off)))
           (unless (and (equal? got-pt want-pt)
                        (= mc sc)
                        (= mu16 su16))
             (set! seam-ok #f))))
       '(0 1 6 10 15 16 127 128 129 255 256 257 384 512 640 768 896 1023 1024))
      (test-assert "P5 128 B block seams exact parity for point/counts/count" seam-ok)
      (test-equal "P5 mixed 1024 B chunk chars == 768" 768 (gm-chunk-byte->count masks 0 1024))
      (test-equal "P5 mixed 1024 B chunk utf16 == 832" 832 (gm-chunk-byte->count masks 1 1024)))

    ;; 5) Out-of-range checks on gm-chunk-byte->count (including compact 1-block 80 B masks)
    (let ((small-masks (gm-chunk-build-masks (string->utf8 "hello"))))
      (test-assert "P5 byte->count rejects negative kind"
                   (raises-any? (lambda () (gm-chunk-byte->count small-masks -1 0))))
      (test-assert "P5 byte->count rejects kind=2"
                   (raises-any? (lambda () (gm-chunk-byte->count small-masks 2 0))))
      (test-assert "P5 byte->count rejects negative byte_off"
                   (raises-any? (lambda () (gm-chunk-byte->count small-masks 0 -1))))
      (test-assert "P5 byte->count rejects byte_off > 1024"
                   (raises-any? (lambda () (gm-chunk-byte->count small-masks 0 1025))))
      (test-equal "P5 byte->count saturates safely past compact n_blocks*128"
                  5 (gm-chunk-byte->count small-masks 0 129))
      (test-equal "P5 byte->counts saturates safely past compact n_blocks*128"
                  (logior (ash 5 11) 5) (gm-chunk-byte->counts small-masks 129))))

  ;; --- R6: Deduplicated string->utf8 & boundary checks across fast-path and all fallbacks ---
  ;; 1) Single-chunk fast path mid-codepoint rejection
  (let ((r1 (string->rope "abλ😀cd"))) ; a(0) b(1) λ(2..3) 😀(4..7) c(8) d(9)
    (test-assert "R6 fast-path rejects mid-codepoint start-byte"
                 (raises-assertion? (lambda () (rope-replace/delta r1 3 8 "X"))))
    (test-assert "R6 fast-path rejects mid-codepoint old-end-byte"
                 (raises-assertion? (lambda () (rope-replace/delta r1 2 6 "X")))))

  ;; 2) Underflow fallback (multi-chunk rope, deleting inside chunk 1 so new-len < 508)
  (let* ((c0 (string-append (make-string 700 #\a) "\n"))
         ;; Chunk 1 starts at 701: 100 'b' + "😀" (4B at 801..804) + 500 'c' + "λ" (2B at 1305..1306) + 94 'd'
         (c1 (string-append (make-string 100 #\b) "😀" (make-string 500 #\c) "λ" (make-string 94 #\d)))
         (c2 (make-string 700 #\e))
         (r-multi (rope-concat (rope-concat (string->rope c0) (string->rope c1)) (string->rope c2)))
         (bv-multi (rope->bytevector r-multi))
         ;; Locate exact chunk-1 start in r-multi
         (emoji-off 801) ; inside chunk 1: 801 is start of 😀, 802..804 are continuation bytes
         (lam-off 1305)) ; inside chunk 1: 1305 is start of λ, 1306 is continuation byte
    (test-assert "R6 underflow fallback rejects mid-codepoint start-byte"
                 (raises-assertion? (lambda () (rope-replace/delta r-multi (+ emoji-off 1) lam-off ""))))
    (test-assert "R6 underflow fallback rejects mid-codepoint old-end-byte"
                 (raises-assertion? (lambda () (rope-replace/delta r-multi emoji-off (+ lam-off 1) ""))))
    (call-with-values (lambda () (rope-replace/delta r-multi emoji-off lam-off "Z"))
      (lambda (r2 delta)
        (test-assert "R6 underflow fallback valid edit preserves invariants"
                     (rope-check-invariants! r2 #:deep? #t))
        (test-equal "R6 underflow fallback content parity"
                    (flat-replace bv-multi emoji-off lam-off (string->utf8 "Z"))
                    (rope->bytevector r2))
        (test-equal "R6 underflow fallback delta new-end-byte"
                    (+ emoji-off 1) (rope-edit-delta-new-end-byte delta)))))

  ;; 3) Multi-chunk deletion fallback (old-end-byte > nb)
  (let* ((c0-u (string-append (make-string 600 #\a) "😀" (make-string 96 #\b))) ; 700 B, 😀 at 600..603
         (c1-u (string-append (make-string 200 #\c) "😀" (make-string 496 #\d))) ; 700 B, 😀 at 900..903
         (rm (rope-concat (string->rope c0-u) (string->rope c1-u)))
         (bvm (rope->bytevector rm)))
    (test-assert "R6 multi-chunk fallback rejects mid-codepoint start-byte"
                 (raises-assertion? (lambda () (rope-replace/delta rm 602 900 "!"))))
    (test-assert "R6 multi-chunk fallback rejects mid-codepoint old-end-byte"
                 (raises-assertion? (lambda () (rope-replace/delta rm 600 902 "!"))))
    (call-with-values (lambda () (rope-replace/delta rm 600 904 "λ"))
      (lambda (rm2 _d)
        (test-assert "R6 multi-chunk fallback valid edit preserves invariants"
                     (rope-check-invariants! rm2 #:deep? #t))
        (test-equal "R6 multi-chunk fallback content parity"
                    (flat-replace bvm 600 904 (string->utf8 "λ"))
                    (rope->bytevector rm2)))))

  ;; 4) 3-chunk split fallback: 1024 B chunk + 1024 B insert placing 😀 across byte 1024
  ;;    (0..499 from r, 500..1022 = 523 'x', 1023..1026 = 😀 -> chunk 0 snaps to 1023,
  ;;     leaving 2048 - 1023 = 1025 > 1024 -> 3 chunks!)
  (let* ((r-1024 (string->rope (string-append (make-string 496 #\a) "😀" (make-string 524 #\b))))
         (bv-1024 (rope->bytevector r-1024))
         (ins-1024 (string-append (make-string 523 #\x) "😀" (make-string 497 #\y))))
    (test-assert "R6 3-chunk split fallback rejects mid-codepoint start-byte"
                 (raises-assertion? (lambda () (rope-replace/delta r-1024 498 500 ins-1024))))
    (test-assert "R6 3-chunk split fallback rejects mid-codepoint old-end-byte"
                 (raises-assertion? (lambda () (rope-replace/delta r-1024 496 499 ins-1024))))
    (call-with-values (lambda () (rope-replace/delta r-1024 500 500 ins-1024))
      (lambda (r3 delta)
        (test-assert "R6 3-chunk split fallback preserves invariants"
                     (rope-check-invariants! r3 #:deep? #t))
        (test-equal "R6 3-chunk split fallback content parity"
                    (flat-replace bv-1024 500 500 (string->utf8 ins-1024))
                    (rope->bytevector r3))
        (test-equal "R6 3-chunk split fallback delta bytes"
                    '(500 500 1524)
                    (list (rope-edit-delta-start-byte delta)
                          (rope-edit-delta-old-end-byte delta)
                          (rope-edit-delta-new-end-byte delta))))))

  ;; 5) Large (> 1024 B) string replacement (single string->utf8 encode + skip second split when start==end)
  (let* ((r-base (string->rope (string-append (make-string 200 #\a) "😀" (make-string 200 #\b))))
         (bv-base (rope->bytevector r-base))
         (big-str (apply string-append (make-list 300 "λ😀abc\n"))) ; 300 * 10 = 3000 bytes
         (big-bv (string->utf8 big-str)))
    (test-assert "R6 >1024B string fallback rejects mid-codepoint start-byte"
                 (raises-assertion? (lambda () (rope-replace/delta r-base 201 201 big-str))))
    (test-assert "R6 >1024B string fallback rejects mid-codepoint old-end-byte"
                 (raises-assertion? (lambda () (rope-replace/delta r-base 200 202 big-str))))
    (call-with-values (lambda () (rope-replace/delta r-base 204 204 big-str))
      (lambda (r-ins delta)
        (test-assert "R6 >1024B pure-insert preserves invariants"
                     (rope-check-invariants! r-ins #:deep? #t))
        (test-equal "R6 >1024B pure-insert content parity"
                    (flat-replace bv-base 204 204 big-bv)
                    (rope->bytevector r-ins))
        (test-equal "R6 >1024B pure-insert delta new-end-byte"
                    (+ 204 (bytevector-length big-bv))
                    (rope-edit-delta-new-end-byte delta))))
    (call-with-values (lambda () (rope-replace/delta r-base 200 204 big-str))
      (lambda (r-rep _d)
        (test-assert "R6 >1024B range-replace preserves invariants"
                     (rope-check-invariants! r-rep #:deep? #t))
        (test-equal "R6 >1024B range-replace content parity"
                    (flat-replace bv-base 200 204 big-bv)
                    (rope->bytevector r-rep)))))

  ;; 6) rope-slice deduplicated boundary validation
  (let* ((r-sl (string->rope (string-append (make-string 700 #\a) "😀" (make-string 700 #\b) "λ" (make-string 700 #\c))))
         (sl (rope-slice r-sl 700 1406)))
    (test-assert "R6 rope-slice empty at valid boundary returns rope-empty"
                 (rope-empty? (rope-slice r-sl 700 700)))
    (test-assert "R6 rope-slice empty at mid-codepoint boundary raises assertion"
                 (raises-assertion? (lambda () (rope-slice r-sl 701 701))))
    (test-assert "R6 rope-slice mid-codepoint end-byte raises assertion"
                 (raises-assertion? (lambda () (rope-slice r-sl 700 1405))))
    (test-assert "R6 rope-slice valid multi-chunk preserves invariants"
                 (rope-check-invariants! sl #:deep? #t))
    (test-equal "R6 rope-slice valid multi-chunk content parity"
                (rope-slice->bytevector r-sl 700 1406)
                (rope->bytevector sl))))

;;; =====================================================================
;;; R4: UTF-16 Points for LSP (byte->point-utf16, point-utf16->byte,
;;; clip-point-utf16)
;;; =====================================================================

(test-group "r4-utf16-points-for-lsp"
  ;; Independent pure-Scheme RFC 3629 UTF-8 -> (row . col-utf16) reference oracle
  (define (flat-byte->point-utf16 bv byte-off)
    (let ((len (bytevector-length bv)))
      (let loop ((i 0) (row 0) (col 0))
        (if (>= i byte-off)
            (cons row col)
            (let ((b0 (bytevector-u8-ref bv i)))
              (cond
               ((<= b0 #x7F)
                (if (= b0 10)
                    (loop (+ i 1) (+ row 1) 0)
                    (loop (+ i 1) row (+ col 1))))
               ((and (>= b0 #xC2) (<= b0 #xDF)
                     (< (+ i 1) len)
                     (= (logand (bytevector-u8-ref bv (+ i 1)) #xC0) #x80))
                (loop (+ i 2) row (+ col 1)))
               ((and (>= b0 #xE0) (<= b0 #xEF)
                     (< (+ i 2) len)
                     (let ((b1 (bytevector-u8-ref bv (+ i 1)))
                           (b2 (bytevector-u8-ref bv (+ i 2))))
                       (and (= (logand b2 #xC0) #x80)
                            (cond
                             ((= b0 #xE0) (and (>= b1 #xA0) (<= b1 #xBF)))
                             ((= b0 #xED) (and (>= b1 #x80) (<= b1 #x9F)))
                             (else (= (logand b1 #xC0) #x80))))))
                (loop (+ i 3) row (+ col 1)))
               ((and (>= b0 #xF0) (<= b0 #xF4)
                     (< (+ i 3) len)
                     (let ((b1 (bytevector-u8-ref bv (+ i 1)))
                           (b2 (bytevector-u8-ref bv (+ i 2)))
                           (b3 (bytevector-u8-ref bv (+ i 3))))
                       (and (= (logand b2 #xC0) #x80)
                            (= (logand b3 #xC0) #x80)
                            (cond
                             ((= b0 #xF0) (and (>= b1 #x90) (<= b1 #xBF)))
                             ((= b0 #xF4) (and (>= b1 #x80) (<= b1 #x8F)))
                             (else (= (logand b1 #xC0) #x80))))))
                (let ((inc (if (> byte-off (+ i 2)) 2 1)))
                  (loop (+ i 4) row (+ col inc))))
               (else
                (loop (+ i 1) row (+ col 1)))))))))

  (define (unpack-pt pk)
    (cons (ash pk -11) (logand pk #x7FF)))

  ;; 1) Direct C11 primitive boundary, block-seam, compact-mask & error tests
  (let ((sum-bv (make-bytevector 88 0)))
    ;; 1024-newline chunk
    (let ((bv (make-bytevector 1024 10))
          (masks (make-bytevector (* 8 GM_CHUNK_MASKS_LEN) 0)))
      (gm-chunk-analyze! bv masks sum-bv)
      (test-equal "R4 C11 1024-nl byte->point-utf16(0)" '(0 . 0) (unpack-pt (gm-chunk-byte->point-utf16 masks 0)))
      (test-equal "R4 C11 1024-nl byte->point-utf16(1024)" '(1024 . 0) (unpack-pt (gm-chunk-byte->point-utf16 masks 1024)))
      (test-equal "R4 C11 1024-nl point-utf16->byte(1024,0)" 1024 (gm-chunk-point-utf16->byte masks 1024 0 1024))
      (test-equal "R4 C11 1024-nl clip-point-utf16(9999,99)" '(1024 . 0) (unpack-pt (gm-chunk-clip-point-utf16 masks 9999 99 1024 1))))

    ;; 1024-ASCII single-line chunk
    (let ((bv (make-bytevector 1024 97))
          (masks (make-bytevector (* 8 GM_CHUNK_MASKS_LEN) 0)))
      (gm-chunk-analyze! bv masks sum-bv)
      (test-equal "R4 C11 1024-ASCII byte->point-utf16(1024)" '(0 . 1024) (unpack-pt (gm-chunk-byte->point-utf16 masks 1024)))
      (test-equal "R4 C11 1024-ASCII point-utf16->byte(0,1024)" 1024 (gm-chunk-point-utf16->byte masks 0 1024 1024))
      (test-equal "R4 C11 1024-ASCII clip-point-utf16(0,9999)" '(0 . 1024) (unpack-pt (gm-chunk-clip-point-utf16 masks 0 9999 1024 0))))

    ;; 256 x 4-byte emoji 1024 B chunk (mid-surrogate odd columns 1, 255, 511)
    (let ((bv (string->utf8 (apply string-append (make-list 256 "😀"))))
          (masks (make-bytevector (* 8 GM_CHUNK_MASKS_LEN) 0)))
      (gm-chunk-analyze! bv masks sum-bv)
      (test-equal "R4 C11 256-emoji byte->point-utf16(1024)" '(0 . 512) (unpack-pt (gm-chunk-byte->point-utf16 masks 1024)))
      (test-equal "R4 C11 256-emoji mid-surrogate col=1 left -> 0" 0 (gm-chunk-point-utf16->byte masks 0 1 1024 0))
      (test-equal "R4 C11 256-emoji mid-surrogate col=1 right -> 4" 4 (gm-chunk-point-utf16->byte masks 0 1 1024 1))
      (test-equal "R4 C11 256-emoji mid-surrogate col=255 left -> 508" 508 (gm-chunk-point-utf16->byte masks 0 255 1024 0))
      (test-equal "R4 C11 256-emoji mid-surrogate col=255 right -> 512" 512 (gm-chunk-point-utf16->byte masks 0 255 1024 1))
      (test-equal "R4 C11 256-emoji mid-surrogate col=511 left -> 1020" 1020 (gm-chunk-point-utf16->byte masks 0 511 1024 0))
      (test-equal "R4 C11 256-emoji mid-surrogate col=511 right -> 1024" 1024 (gm-chunk-point-utf16->byte masks 0 511 1024 1))
      (test-equal "R4 C11 256-emoji clip col=511 left -> (0 . 510)" '(0 . 510) (unpack-pt (gm-chunk-clip-point-utf16 masks 0 511 1024 0)))
      (test-equal "R4 C11 256-emoji clip col=511 right -> (0 . 512)" '(0 . 512) (unpack-pt (gm-chunk-clip-point-utf16 masks 0 511 1024 1))))

    ;; Multi-block 128 B seams on mixed UTF-8 + newlines (64 x 16B = 1024B)
    (let* ((bv (string->utf8 (apply string-append (make-list 64 "abcdλ😀efghi\n"))))
           (masks (make-bytevector (* 8 GM_CHUNK_MASKS_LEN) 0))
           (seam-ok #t))
      (gm-chunk-analyze! bv masks sum-bv)
      (for-each
       (lambda (off)
         (let* ((got (unpack-pt (gm-chunk-byte->point-utf16 masks off)))
                (want (flat-byte->point-utf16 bv off)))
           (unless (equal? got want)
             (set! seam-ok #f))))
       '(0 1 6 10 15 16 127 128 129 255 256 257 384 512 640 768 896 1023 1024))
      (test-assert "R4 C11 128 B block seams exact parity for byte->point-utf16" seam-ok))

    ;; Compact 1-block 80 B masks & out-of-range checks
    (let ((small-masks (gm-chunk-build-masks (string->utf8 "a😀\nb"))))
      (test-equal "R4 C11 compact masks point-utf16(1,1)" 7 (gm-chunk-point-utf16->byte small-masks 1 1 7))
      (test-assert "R4 C11 byte->point-utf16 rejects off > 1024"
                   (raises-any? (lambda () (gm-chunk-byte->point-utf16 small-masks 1025))))
      (test-assert "R4 C11 point-utf16->byte rejects len > 1024"
                   (raises-any? (lambda () (gm-chunk-point-utf16->byte small-masks 0 0 1025 0))))
      (test-assert "R4 C11 point-utf16->byte rejects dir=2"
                   (raises-any? (lambda () (gm-chunk-point-utf16->byte small-masks 0 0 7 2))))
      (test-assert "R4 C11 clip-point-utf16 rejects dir=2"
                   (raises-any? (lambda () (gm-chunk-clip-point-utf16 small-masks 0 0 7 2))))))

  ;; 2) Exhaustive valid-boundary round-trip & algebraic identity across diverse fixtures
  (define (verify-utf16-exhaustive label r)
    (let* ((total (rope-byte-length r))
           (bv (rope->bytevector r))
           (bad 0))
      (do ((b 0 (+ b 1))) ((> b total))
        (when (rope-valid-char-boundary? r b)
          (call-with-values (lambda () (rope-byte->point-utf16 r b))
            (lambda (row col-u16)
              (let* ((want (flat-byte->point-utf16 bv b))
                     (line-start (rope-point->byte r row 0))
                     (alg-col (- (rope-byte->utf16 r b) (rope-byte->utf16 r line-start)))
                     (b-left (rope-point-utf16->byte r row col-u16 'left))
                     (b-right (rope-point-utf16->byte r row col-u16 'right))
                     (cl-left (call-with-values (lambda () (rope-clip-point-utf16 r row col-u16 'left)) cons))
                     (cl-right (call-with-values (lambda () (rope-clip-point-utf16 r row col-u16 'right)) cons)))
                (unless (and (= row (car want))
                             (= col-u16 (cdr want))
                             (= col-u16 alg-col)
                             (= b-left b)
                             (= b-right b)
                             (equal? cl-left want)
                             (equal? cl-right want))
                  (set! bad (+ bad 1))))))))
      (test-equal (format #f "R4 exhaustive UTF-16 boundary round-trip: ~a" label) 0 bad)))

  (verify-utf16-exhaustive "rope-empty" rope-empty)
  (verify-utf16-exhaustive "single-chunk-mixed-utf8-crlf-tabs"
                           (string->rope "😀aλ€\n\t\r\n𐍈\n"))
  (verify-utf16-exhaustive "raw-bytes-and-utf8"
                           (bytevector->rope
                            (bv-concat #vu8(0 #xFF #xE2 #x82)
                                       (string->utf8 "😀λ€\n𐍈")
                                       #vu8(#x80 #xF0 #xFF 10 #xC3))))
  (let ((r-multi (string->rope
                  (apply string-append
                         (make-list 320 "😀hiλ€\t\r\n𐍈z\n")))))
    (test-assert "R4 multi-chunk fixture has > 5 chunks"
                 (> (sumtree-item-count (rope-sumtree r-multi)) 5))
    (verify-utf16-exhaustive "multi-chunk-utf8" r-multi))

  ;; Multi-chunk single line (> 2,600 B on row 0 spanning 3 chunks, 256 emojis ending at byte 1024 seam)
  (let* ((r-seam (string->rope
                  (string-append (apply string-append (make-list 256 "😀"))
                                 (make-string 1024 #\b)
                                 (make-string 512 #\c) "\n"
                                 (make-string 1023 #\d) "\nend")))
         (masks-box-of (@@ (guixmacs rope) %chunk-masks-box))
         (ch1 (let ((found #f) (idx 0))
                (sumtree-for-each (lambda (c)
                                    (when (= idx 1) (set! found c))
                                    (set! idx (+ idx 1)))
                                  (rope-sumtree r-seam))
                found)))
    ;; Exact chunk seam queries preserve lazy chunk 1 masks (#f)!
    (test-assert "R4 chunk-seam fixture starts with lazy chunk 1"
                 (not (atomic-box-ref (masks-box-of ch1))))
    (test-equal "R4 seam byte->point-utf16(1024) == (0 . 512)"
                '(0 . 512) (call-with-values (lambda () (rope-byte->point-utf16 r-seam 1024)) cons))
    (test-equal "R4 seam point-utf16->byte(0, 512) == 1024"
                1024 (rope-point-utf16->byte r-seam 0 512 'left))
    (test-equal "R4 seam clip-point-utf16(0, 512) == (0 . 512)"
                '(0 . 512) (call-with-values (lambda () (rope-clip-point-utf16 r-seam 0 512 'right)) cons))
    (test-assert "R4 exact chunk-seam queries keep chunk 1 masks lazy (#f)"
                 (not (atomic-box-ref (masks-box-of ch1))))
    ;; Mid-surrogate right before chunk seam (byte 1020..1024 = 256th emoji, UTF-16 col 510..512)
    (test-equal "R4 seam mid-surrogate (0, 511) left -> byte 1020"
                1020 (rope-point-utf16->byte r-seam 0 511 'left))
    (test-equal "R4 seam mid-surrogate (0, 511) right -> byte 1024"
                1024 (rope-point-utf16->byte r-seam 0 511 'right))
    (test-equal "R4 seam clip mid-surrogate (0, 511) left -> (0 . 510)"
                '(0 . 510) (call-with-values (lambda () (rope-clip-point-utf16 r-seam 0 511 'left)) cons))
    (test-equal "R4 seam clip mid-surrogate (0, 511) right -> (0 . 512)"
                '(0 . 512) (call-with-values (lambda () (rope-clip-point-utf16 r-seam 0 511 'right)) cons))
    ;; Multi-chunk line overshoot on row 0 clamps right before '\n' at byte 2560 (u16 col 512+1024+512 = 2048)
    (test-equal "R4 multi-chunk row 0 overshoot -> byte 2560"
                2560 (rope-point-utf16->byte r-seam 0 999999 'right))
    (test-equal "R4 multi-chunk row 0 clip overshoot -> (0 . 2048)"
                '(0 . 2048) (call-with-values (lambda () (rope-clip-point-utf16 r-seam 0 999999 'right)) cons))
    (verify-utf16-exhaustive "multi-chunk-single-line-seam" r-seam))

  ;; Chunk ending with '\n' at byte 1023
  (let* ((r-nl-seam (string->rope
                     (string-append (make-string 1023 #\a) "\n" "😀xy\n" (make-string 600 #\z))))
         (masks-box-of (@@ (guixmacs rope) %chunk-masks-box))
         (ch1 (let ((found #f) (idx 0))
                (sumtree-for-each (lambda (c)
                                    (when (= idx 1) (set! found c))
                                    (set! idx (+ idx 1)))
                                  (rope-sumtree r-nl-seam))
                found)))
    (test-equal "R4 nl-seam row 1 col 0 hits byte 1024 lazily"
                1024 (rope-point-utf16->byte r-nl-seam 1 0 'left))
    (test-assert "R4 nl-seam row 1 col 0 keeps chunk 1 lazy"
                 (not (atomic-box-ref (masks-box-of ch1))))
    (test-equal "R4 nl-seam row 0 overshoot clamps to 1023"
                1023 (rope-point-utf16->byte r-nl-seam 0 999999 'right))
    (test-equal "R4 nl-seam row 0 clip overshoot -> (0 . 1023)"
                '(0 . 1023) (call-with-values (lambda () (rope-clip-point-utf16 r-nl-seam 0 999999 'right)) cons))
    (test-equal "R4 nl-seam row 1 mid-surrogate (1,1) left -> 1024"
                1024 (rope-point-utf16->byte r-nl-seam 1 1 'left))
    (test-equal "R4 nl-seam row 1 mid-surrogate (1,1) right -> 1028"
                1028 (rope-point-utf16->byte r-nl-seam 1 1 'right))
    (test-equal "R4 nl-seam row 1 clip (1,1) left -> (1 . 0)"
                '(1 . 0) (call-with-values (lambda () (rope-clip-point-utf16 r-nl-seam 1 1 'left)) cons))
    (test-equal "R4 nl-seam row 1 clip (1,1) right -> (1 . 2)"
                '(1 . 2) (call-with-values (lambda () (rope-clip-point-utf16 r-nl-seam 1 1 'right)) cons)))

  ;; 3) Untrusted LSP clipping & single-descent clip == byte->point-utf16 o point-utf16->byte grid
  (let ((r (string->rope "λ😀\n\nab\r\n𐍈")))
    ;; Row 0: λ(0..2, u16 0..1), 😀(2..6, u16 1..3), \n(6)
    ;; Row 1: empty, \n(7)
    ;; Row 2: a(8), b(9), \r(10), \n(11)
    ;; Row 3: 𐍈(12..16, u16 0..2)
    (test-equal "R4 mid-surrogate (0,2) left -> byte 2" 2 (rope-point-utf16->byte r 0 2 'left))
    (test-equal "R4 mid-surrogate (0,2) right -> byte 6" 6 (rope-point-utf16->byte r 0 2 'right))
    (test-equal "R4 clip mid-surrogate (0,2) left -> (0 . 1)"
                '(0 . 1) (call-with-values (lambda () (rope-clip-point-utf16 r 0 2 'left)) cons))
    (test-equal "R4 clip mid-surrogate (0,2) right -> (0 . 3)"
                '(0 . 3) (call-with-values (lambda () (rope-clip-point-utf16 r 0 2 'right)) cons))
    (test-equal "R4 empty line (1, 50) clamps to byte 7 / (1 . 0)"
                '(7 1 . 0)
                (cons (rope-point-utf16->byte r 1 50 'right)
                      (call-with-values (lambda () (rope-clip-point-utf16 r 1 50 'right)) cons)))
    (test-equal "R4 row overshoot (99, 5) clamps to EOF (3 . 2)"
                '(16 3 . 2)
                (cons (rope-point-utf16->byte r 99 5 'right)
                      (call-with-values (lambda () (rope-clip-point-utf16 r 99 5 'right)) cons)))
    (let ((grid-ok #t))
      (for-each
       (lambda (bias)
         (for-each
          (lambda (row)
            (for-each
             (lambda (col)
               (let* ((b (rope-point-utf16->byte r row col bias))
                      (via-two (call-with-values (lambda () (rope-byte->point-utf16 r b)) cons))
                      (via-one (call-with-values (lambda () (rope-clip-point-utf16 r row col bias)) cons)))
                 (unless (and (rope-valid-char-boundary? r b)
                              (equal? via-one via-two))
                   (set! grid-ok #f))))
             '(0 1 2 3 4 5 10 999)))
          '(0 1 2 3 4 99)))
       '(left right))
      (test-assert "R4 single-descent clip-point-utf16 == byte->point-utf16 o point-utf16->byte on full grid"
                   grid-ok)))

  ;; 4) INV-E2 &assertion validation
  (let ((r (string->rope "λ😀")))
    (test-assert "R4 rope-byte->point-utf16 rejects non-rope"
                 (raises-assertion? (lambda () (rope-byte->point-utf16 "bad" 0))))
    (test-assert "R4 rope-byte->point-utf16 rejects negative offset"
                 (raises-assertion? (lambda () (rope-byte->point-utf16 r -1))))
    (test-assert "R4 rope-byte->point-utf16 rejects overshoot offset"
                 (raises-assertion? (lambda () (rope-byte->point-utf16 r 7))))
    (test-assert "R4 rope-byte->point-utf16 rejects non-integer offset"
                 (raises-assertion? (lambda () (rope-byte->point-utf16 r 1.5))))
    (test-assert "R4 rope-point-utf16->byte rejects non-rope"
                 (raises-assertion? (lambda () (rope-point-utf16->byte 'bad 0 0))))
    (test-assert "R4 rope-point-utf16->byte rejects negative row"
                 (raises-assertion? (lambda () (rope-point-utf16->byte r -1 0))))
    (test-assert "R4 rope-point-utf16->byte rejects negative col"
                 (raises-assertion? (lambda () (rope-point-utf16->byte r 0 -1))))
    (test-assert "R4 rope-point-utf16->byte rejects non-integer col"
                 (raises-assertion? (lambda () (rope-point-utf16->byte r 0 1.5))))
    (test-assert "R4 rope-point-utf16->byte rejects invalid bias"
                 (raises-assertion? (lambda () (rope-point-utf16->byte r 0 1 'center))))
    (test-assert "R4 rope-clip-point-utf16 rejects non-rope"
                 (raises-assertion? (lambda () (rope-clip-point-utf16 'bad 0 0))))
    (test-assert "R4 rope-clip-point-utf16 rejects negative row"
                 (raises-assertion? (lambda () (rope-clip-point-utf16 r -1 0 'left))))
    (test-assert "R4 rope-clip-point-utf16 rejects negative col"
                 (raises-assertion? (lambda () (rope-clip-point-utf16 r 0 -1 'left))))
    (test-assert "R4 rope-clip-point-utf16 rejects invalid bias"
                 (raises-assertion? (lambda () (rope-clip-point-utf16 r 0 1 'middle))))))

;;; =====================================================================
;;; R5: Byte-Exact Rope vs. I/O-Boundary EOL Policy & rope-has-cr?
;;; =====================================================================

(test-group "r5-eol-policy-and-has-cr"
  ;; 1) O(1) rope-has-cr? across empty, LF, CRLF, lone CR, raw bytes, and edit clearing CR
  (test-assert "R5 rope-empty has-cr? is #f" (not (rope-has-cr? rope-empty)))
  (test-assert "R5 pure LF rope has-cr? is #f" (not (rope-has-cr? (string->rope "a\nb\nc\n"))))
  (test-assert "R5 CRLF rope has-cr? is #t" (rope-has-cr? (string->rope "a\r\nb")))
  (test-assert "R5 lone CR rope has-cr? is #t" (rope-has-cr? (string->rope "a\rb")))
  (test-assert "R5 raw-byte CR rope has-cr? is #t" (rope-has-cr? (bytevector->rope #vu8(#xFF 13 65))))
  (let* ((r-cr (string->rope "hello\rworld"))
         (r-cleared (rope-delete r-cr 5 6)))
    (test-assert "R5 deleting last \\r clears rope-has-cr? back to #f"
                 (and (rope-has-cr? r-cr)
                      (not (rope-has-cr? r-cleared))
                      (equal? "helloworld" (rope->string r-cleared)))))

  ;; 2) rope-read-file stays strictly byte-exact on CRLF files (INV-R1 / INV-R4)
  (call-with-temp-dir
   "gm-r5-rope"
   (lambda (dir)
     (let ((p (string-append dir "/dos.txt")))
       (write-text-file p "line1\r\nline2\r\n")
       (let ((res (rope-read-file p)))
         (test-assert "R5 rope-read-file ok" (ok? res))
         (test-assert "R5 rope-read-file preserves CR verbatim" (rope-has-cr? (ok-value res)))
         (test-equal "R5 rope-read-file exact bytes"
                     (string->utf8 "line1\r\nline2\r\n")
                     (rope->bytevector (ok-value res)))))))

  ;; 3) rope-detect-eol, rope-normalize-crlf, and rope->bytevector/eol
  (test-equal "R5 empty rope detect-eol -> 'lf" 'lf (rope-detect-eol rope-empty))
  (test-assert "R5 empty rope normalize-crlf preserves eq?"
               (eq? rope-empty (rope-normalize-crlf rope-empty)))
  (test-equal "R5 empty rope->bytevector/eol 'crlf" #vu8() (rope->bytevector/eol rope-empty 'crlf))

  (let ((r-nolf (string->rope "hello")))
    (test-equal "R5 single-line detect-eol -> 'lf" 'lf (rope-detect-eol r-nolf))
    (test-assert "R5 single-line normalize-crlf preserves eq?" (eq? r-nolf (rope-normalize-crlf r-nolf)))
    (test-equal "R5 single-line ->bytevector/eol 'crlf"
                (string->utf8 "hello") (rope->bytevector/eol r-nolf 'crlf)))

  (let ((r-lf (string->rope "a\nb\n")))
    (test-equal "R5 pure LF detect-eol -> 'lf" 'lf (rope-detect-eol r-lf))
    (test-assert "R5 pure LF normalize-crlf preserves eq?" (eq? r-lf (rope-normalize-crlf r-lf)))
    (test-equal "R5 pure LF ->bytevector/eol 'crlf"
                (string->utf8 "a\r\nb\r\n") (rope->bytevector/eol r-lf 'crlf))
    (test-equal "R5 pure LF ->bytevector/eol 'raw"
                (string->utf8 "a\nb\n") (rope->bytevector/eol r-lf 'raw)))

  ;; Consistent CRLF (with trailing, without trailing, single CRLF, and multi-chunk 8+ chunks)
  (for-each
   (lambda (pair)
     (let* ((label (car pair))
            (txt (cdr pair))
            (r (string->rope txt))
            (norm (rope-normalize-crlf r)))
       (test-equal (string-append "R5 detect-eol consistent CRLF: " label) 'crlf (rope-detect-eol r))
       (test-assert (string-append "R5 normalize clears has-cr?: " label) (not (rope-has-cr? norm)))
       (test-assert (string-append "R5 normalized invariants hold: " label)
                    (rope-check-invariants! norm #:deep? #t))
       (test-equal (string-append "R5 encode 'crlf exact round-trip: " label)
                   (string->utf8 txt) (rope->bytevector/eol norm 'crlf))))
   `(("trailing" . "a\r\nb\r\n")
     ("no-trailing" . "a\r\nb")
     ("single-crlf" . "\r\n")
     ("multi-chunk" . ,(apply string-append (make-list 400 "λ😀hello world line\r\n")))))

  ;; 4) Chunk-seam \r\n straddling byte 1023 of chunk 0 and byte 0 of chunk 1!
  (let* ((ch0-str (string-append (make-string 1023 #\a) "\r")) ; 1024 B, ends with '\r'
         (ch1-str (string-append "\n" (make-string 697 #\b) "\r\n")) ; 700 B, starts with '\n'
         (r-seam (rope-concat (string->rope ch0-str) (string->rope ch1-str)))
         (c0 (sumtree-first-item (rope-sumtree r-seam))))
    (test-equal "R5 chunk-seam setup: chunk 0 is 1024 B ending with CR"
                '(1024 13)
                (list (bytevector-length (chunk-bytes c0))
                      (bytevector-u8-ref (chunk-bytes c0) 1023)))
    (test-equal "R5 chunk-seam CRLF detect-eol -> 'crlf" 'crlf (rope-detect-eol r-seam))
    (let ((norm (rope-normalize-crlf r-seam)))
      (test-assert "R5 chunk-seam CRLF normalized clears has-cr?" (not (rope-has-cr? norm)))
      (test-assert "R5 chunk-seam CRLF normalized deep invariants hold"
                   (rope-check-invariants! norm #:deep? #t))
      (test-equal "R5 chunk-seam CRLF encode round-trip exact"
                  (rope->bytevector r-seam) (rope->bytevector/eol norm 'crlf))))

  ;; Chunk-seam lone CR (chunk 0 ends with \r, chunk 1 starts with 'x') -> 'mixed
  (let ((r-seam-lone (rope-concat (string->rope (string-append (make-string 1023 #\a) "\r"))
                                  (string->rope (string-append "x" (make-string 697 #\b) "\r\n")))))
    (test-equal "R5 chunk-seam lone CR detect-eol -> 'mixed" 'mixed (rope-detect-eol r-seam-lone)))

  ;; 5) Double CR (\r\r\n), mixed endings, lone CR, and raw-byte CRLF
  (let* ((r-dbl (string->rope "a\r\r\nb"))
         (n-dbl (rope-normalize-crlf r-dbl)))
    (test-equal "R5 double CR \\r\\r\\n detect-eol -> 'mixed" 'mixed (rope-detect-eol r-dbl))
    (test-equal "R5 explicit normalize \\r\\r\\n -> \\r\\n"
                (string->utf8 "a\r\nb") (rope->bytevector n-dbl))
    (test-equal "R5 re-encode 'crlf restores \\r\\r\\n"
                (string->utf8 "a\r\r\nb") (rope->bytevector/eol n-dbl 'crlf)))

  (let ((r-mixed (string->rope "a\r\nb\nc\r\n"))
        (r-lone (string->rope "a\rb"))
        (r-trail-cr (string->rope "a\r\nb\r"))
        (r-raw (bytevector->rope #vu8(#xFF 65 13 10 66))))
    (test-equal "R5 mixed CRLF+LF -> 'mixed" 'mixed (rope-detect-eol r-mixed))
    (test-equal "R5 lone CR -> 'mixed" 'mixed (rope-detect-eol r-lone))
    (test-assert "R5 lone-CR-only normalize-crlf preserves eq?" (eq? r-lone (rope-normalize-crlf r-lone)))
    (test-equal "R5 trailing CR at EOF -> 'mixed" 'mixed (rope-detect-eol r-trail-cr))
    (test-equal "R5 raw-byte CRLF -> 'raw" 'raw (rope-detect-eol r-raw)))

  ;; 6) Direct C11 gm-bv-copy-lf->crlf! adversarial bounds & aliasing checks
  (let ((src (string->utf8 "a\nb\n"))
        (small (make-bytevector 5 0)))
    (test-assert "R5 C11 gm-bv-copy-lf->crlf! rejects aliasing src == dst"
                 (raises-any? (lambda () (gm-bv-copy-lf->crlf! src src 0))))
    (test-assert "R5 C11 gm-bv-copy-lf->crlf! rejects undersized dst"
                 (raises-any? (lambda () (gm-bv-copy-lf->crlf! src small 0)))))

  ;; 7) INV-E2 &assertion validation
  (let ((r (string->rope "a\nb")))
    (test-assert "R5 rope-has-cr? rejects non-rope"
                 (raises-assertion? (lambda () (rope-has-cr? "bad"))))
    (test-assert "R5 rope-detect-eol rejects non-rope"
                 (raises-assertion? (lambda () (rope-detect-eol 'bad))))
    (test-assert "R5 rope-normalize-crlf rejects non-rope"
                 (raises-assertion? (lambda () (rope-normalize-crlf 42))))
    (test-assert "R5 rope->bytevector/eol rejects non-rope"
                 (raises-assertion? (lambda () (rope->bytevector/eol 'bad 'lf))))
    (test-assert "R5 rope->bytevector/eol rejects invalid eol-style"
                 (raises-assertion? (lambda () (rope->bytevector/eol r 'auto))))))

;;; ============================================================================
;;; Group 20: T2 & G9 — Shared Seed Parsing, Derivation & ddmin Shrinking
;;; ============================================================================

(test-group "t2-g9-seed-and-shrinking"
  ;; 1) parse-test-seed formats
  (test-equal "T2 parse-test-seed #f -> default" %default-test-seed (parse-test-seed #f))
  (test-equal "T2 parse-test-seed empty -> default" %default-test-seed (parse-test-seed ""))
  (test-equal "T2 parse-test-seed decimal" 12345 (parse-test-seed "12345"))
  (test-equal "T2 parse-test-seed 0x hex" #xdeadbeef (parse-test-seed "0xdeadbeef"))
  (test-equal "T2 parse-test-seed #x hex" #xCAFE (parse-test-seed "#xCAFE"))
  (let ((rs (parse-test-seed "random")))
    (test-assert "T2 parse-test-seed random returns exact u64 integer"
      (and (integer? rs) (exact? rs) (>= rs 0) (<= rs %u64-mask))))
  (test-equal "T2 format-seed zero-pads to 16 hex digits"
    "0x000000000000002a" (format-seed 42))
  (test-equal "T2 derive-seed is deterministic"
    (derive-seed #xabc 'rope) (derive-seed #xabc 'rope))
  (test-assert "T2 derive-seed separates distinct salts"
    (not (= (derive-seed #xabc 'rope) (derive-seed #xabc 'buffer))))
  (test-assert "T2 parse-test-seed rejects garbage"
    (raises-any? (lambda () (parse-test-seed "not-a-seed"))))

  ;; 2) ddmin shrinks a 250-op edit sequence with a planted 3-op stateful bug
  ;;    down to a 1-minimal <= 4-op trace!
  (let* ((rng (make-prng (derive-seed (test-seed) 'g9-shrink)))
         (noise #("foo" "bar" "baz\n" "123" "xy" "  "))
         (ops-vec (make-vector 250 #f)))
    (do ((i 0 (+ i 1))) ((>= i 250))
      (vector-set! ops-vec i
                   (list 'ins 0 (vector-ref noise (rng (vector-length noise))))))
    ;; Plant 3 stateful ops: insert "A", insert "B", then mark 'trigger that checks A before B.
    (vector-set! ops-vec 37 '(set-flag alpha))
    (vector-set! ops-vec 128 '(set-flag beta))
    (vector-set! ops-vec 219 '(check-bug))
    (let* ((ops (vector->list ops-vec))
           (planted-bug?
            (lambda (cand)
              (let ((alpha? #f)
                    (beta? #f)
                    (hit? #f))
                (for-each (lambda (op)
                            (case (car op)
                              ((set-flag)
                               (cond
                                ((eq? (cadr op) 'alpha) (set! alpha? #t))
                                ((and (eq? (cadr op) 'beta) alpha?) (set! beta? #t))))
                              ((check-bug)
                               (when (and alpha? beta?) (set! hit? #t)))))
                          cand)
                hit?))))
      (test-assert "G9 planted 250-op bug triggers before shrinking" (planted-bug? ops))
      (let ((shrunk (shrink-failing-ops ops planted-bug?)))
        (test-assert "G9 ddmin shrunk result still triggers bug" (planted-bug? shrunk))
        (test-equal "G9 ddmin reduces 250-op trace to exact 3 planted ops"
          '((set-flag alpha) (set-flag beta) (check-bug))
          shrunk)
        ;; Verify strict 1-minimality (removing any single op clears bug)
        (let ((one-min? #t))
          (do ((k 0 (+ k 1))) ((>= k (length shrunk)))
            (when (planted-bug? (append (take shrunk k) (drop shrunk (+ k 1))))
              (set! one-min? #f)))
          (test-assert "G9 shrunk op sequence is strictly 1-minimal" one-min?))))))

;;; ============================================================================
;;; Group 21: T1, T3 & T4 — Small Base/Chunk Overrides, Raw-Byte Seam Healing
;;;           Oracle Fuzz & Exhaustive Multi-Coordinate Round-Trips
;;; ============================================================================

;; Standalone pure-Scheme RFC 3629 + raw-byte reference oracle (zero C chunk calls).
(define (oracle-utf8-cont? b)
  (= (logand b #xC0) #x80))

(define (oracle-utf8-step-len bv pos len)
  (let ((b0 (bytevector-u8-ref bv pos)))
    (cond
     ((<= b0 #x7F) 1)
     ((and (>= b0 #xC2) (<= b0 #xDF)
           (<= (+ pos 2) len)
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 1))))
      2)
     ((and (= b0 #xE0)
           (<= (+ pos 3) len)
           (let ((b1 (bytevector-u8-ref bv (+ pos 1))))
             (and (>= b1 #xA0) (<= b1 #xBF)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 2))))
      3)
     ((and (or (and (>= b0 #xE1) (<= b0 #xEC))
               (and (>= b0 #xEE) (<= b0 #xEF)))
           (<= (+ pos 3) len)
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 1)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 2))))
      3)
     ((and (= b0 #xED)
           (<= (+ pos 3) len)
           (let ((b1 (bytevector-u8-ref bv (+ pos 1))))
             (and (>= b1 #x80) (<= b1 #x9F)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 2))))
      3)
     ((and (= b0 #xF0)
           (<= (+ pos 4) len)
           (let ((b1 (bytevector-u8-ref bv (+ pos 1))))
             (and (>= b1 #x90) (<= b1 #xBF)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 2)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 3))))
      4)
     ((and (>= b0 #xF1) (<= b0 #xF3)
           (<= (+ pos 4) len)
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 1)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 2)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 3))))
      4)
     ((and (= b0 #xF4)
           (<= (+ pos 4) len)
           (let ((b1 (bytevector-u8-ref bv (+ pos 1))))
             (and (>= b1 #x80) (<= b1 #x8F)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 2)))
           (oracle-utf8-cont? (bytevector-u8-ref bv (+ pos 3))))
      4)
     (else 0)))) ;; 0 => invalid raw byte (consumed as 1 raw byte)

(define (flat-oracle-analyze bv)
  "Compute exact independent RFC 3629 + raw-byte <text-summary> and per-byte
coordinate/boundary vectors for BV without calling any gm-chunk-* C primitive."
  (let* ((len (bytevector-length bv))
         (n1 (+ len 1))
         (boundary? (make-vector n1 #f))
         (floor-b (make-vector n1 0))
         (ceil-b (make-vector n1 len))
         (b->char (make-vector n1 0))
         (b->u16 (make-vector n1 0))
         (b->row (make-vector n1 0))
         (b->col (make-vector n1 0))
         (b->u16col (make-vector n1 0))
         (step-u16 (make-vector n1 0))
         (chars 0)
         (u16 0)
         (cur-row 0)
         (cur-lc 0)
         (cur-lu16 0)
         (cur-lb 0)
         (first-lc 0)
         (longest-r 0)
         (longest-c 0)
         (flags 0)
         (seen-nl? #f))
    (let loop ((pos 0))
      (if (>= pos len)
          (begin
            (vector-set! boundary? len #t)
            (vector-set! floor-b len len)
            (vector-set! ceil-b len len)
            (vector-set! b->char len chars)
            (vector-set! b->u16 len u16)
            (vector-set! b->row len cur-row)
            (vector-set! b->col len cur-lb)
            (vector-set! b->u16col len cur-lu16)
            (unless seen-nl?
              (set! first-lc cur-lc))
            (when (or (= cur-row 0) (> cur-lc longest-c))
              (set! longest-r cur-row)
              (set! longest-c cur-lc))
            (vector (make-text-summary len chars u16 cur-row cur-lb
                                       first-lc cur-lc cur-lu16
                                       longest-r longest-c flags)
                    boundary? floor-b ceil-b
                    b->char b->u16 b->row b->col b->u16col step-u16))
          (let* ((b0 (bytevector-u8-ref bv pos))
                 (valid-step (oracle-utf8-step-len bv pos len))
                 (raw? (= valid-step 0))
                 (step (if raw? 1 valid-step))
                 (u16-inc (if (= step 4) 2 1))
                 (next-pos (+ pos step)))
            (vector-set! boundary? pos #t)
            (vector-set! floor-b pos pos)
            (vector-set! ceil-b pos pos)
            (vector-set! b->char pos chars)
            (vector-set! b->u16 pos u16)
            (vector-set! b->row pos cur-row)
            (vector-set! b->col pos cur-lb)
            (vector-set! b->u16col pos cur-lu16)
            (vector-set! step-u16 pos u16-inc)
            (do ((k (+ pos 1) (+ k 1))) ((>= k next-pos))
              (vector-set! boundary? k #f)
              (vector-set! floor-b k pos)
              (vector-set! ceil-b k next-pos)
              (vector-set! b->char k chars)
              (vector-set! b->u16 k u16)
              (vector-set! b->row k cur-row)
              (vector-set! b->col k (+ cur-lb (- k pos)))
              (vector-set! b->u16col k cur-lu16))
            (cond
             ((<= b0 #x7F)
              (set! chars (+ chars 1))
              (set! u16 (+ u16 1))
              (if (= b0 10)
                  (begin
                    (unless seen-nl?
                      (set! first-lc cur-lc)
                      (set! seen-nl? #t))
                    (when (or (= cur-row 0) (> cur-lc longest-c))
                      (set! longest-r cur-row)
                      (set! longest-c cur-lc))
                    (set! cur-row (+ cur-row 1))
                    (set! cur-lc 0)
                    (set! cur-lu16 0)
                    (set! cur-lb 0))
                  (begin
                    (when (= b0 9)
                      (set! flags (logior flags GM_CHUNK_FLAG_TABS)))
                    (when (= b0 13)
                      (set! flags (logior flags GM_CHUNK_FLAG_CR)))
                    (set! cur-lc (+ cur-lc 1))
                    (set! cur-lu16 (+ cur-lu16 1))
                    (set! cur-lb (+ cur-lb 1)))))
             (raw?
              (set! flags (logior flags GM_CHUNK_FLAG_NON_ASCII GM_CHUNK_FLAG_RAW_BYTES))
              (set! chars (+ chars 1))
              (set! u16 (+ u16 1))
              (set! cur-lc (+ cur-lc 1))
              (set! cur-lu16 (+ cur-lu16 1))
              (set! cur-lb (+ cur-lb 1)))
             (else
              (set! flags (logior flags GM_CHUNK_FLAG_NON_ASCII))
              (set! chars (+ chars 1))
              (set! u16 (+ u16 u16-inc))
              (set! cur-lc (+ cur-lc 1))
              (set! cur-lu16 (+ cur-lu16 u16-inc))
              (set! cur-lb (+ cur-lb step))))
            (loop next-pos))))))

(define (ora-summary o) (vector-ref o 0))
(define (ora-boundary? o) (vector-ref o 1))
(define (ora-floor-b o) (vector-ref o 2))
(define (ora-ceil-b o) (vector-ref o 3))
(define (ora-b->char o) (vector-ref o 4))
(define (ora-b->u16 o) (vector-ref o 5))
(define (ora-b->row o) (vector-ref o 6))
(define (ora-b->col o) (vector-ref o 7))
(define (ora-b->u16col o) (vector-ref o 8))
(define (ora-step-u16 o) (vector-ref o 9))

(define (t3-bv-concat a b)
  (let* ((la (bytevector-length a))
         (lb (bytevector-length b))
         (out (make-bytevector (+ la lb) 0)))
    (when (> la 0) (bytevector-copy! a 0 out 0 la))
    (when (> lb 0) (bytevector-copy! b 0 out la lb))
    out))

(define (t3-bv-slice bv start end)
  (let* ((n (- end start))
         (out (make-bytevector n 0)))
    (when (> n 0) (bytevector-copy! bv start out 0 n))
    out))

(define (t3-repeat-bv unit count)
  (let* ((ul (bytevector-length unit))
         (out (make-bytevector (* ul count) 0)))
    (do ((i 0 (+ i 1))) ((>= i count) out)
      (bytevector-copy! unit 0 out (* i ul) ul))))

(define %t3-frag-pool
  (vector
   #vu8()
   #vu8(#x00)
   #vu8(#x80)
   #vu8(#xBF)
   #vu8(#xC0)
   #vu8(#xFF)
   #vu8(#xCE)
   #vu8(#xBB)
   #vu8(#xE2)
   #vu8(#xE2 #x82)
   #vu8(#x82 #xAC)
   #vu8(#xAC)
   #vu8(#xE0 #x80)
   #vu8(#xED #xA0 #x80)
   #vu8(#xF0)
   #vu8(#xF0 #x9F)
   #vu8(#xF0 #x9F #x98)
   #vu8(#x9F #x98 #x80)
   #vu8(#x98 #x80)
   #vu8(#x0D)
   #vu8(#x0A)
   #vu8(#x0D #x0A)
   #vu8(#x09)
   (string->utf8 "a\tλ€😀\r\n👨‍👩‍👧")
   ;; Multi-chunk spans with raw lead/continuation bytes at head & tail
   (t3-bv-concat #vu8(#x80) (t3-bv-concat (t3-repeat-bv (string->utf8 "abλ😀\n") 8) #vu8(#xF0 #x9F)))
   (t3-bv-concat #vu8(#x98 #x80) (t3-bv-concat (t3-repeat-bv (string->utf8 "0123456789\r\n") 50) #vu8(#xE2 #x82)))))

(define %t4-utf8-frags
  (vector
   "hello world\n"
   "  \tindented\tline\r\n"
   "\n"
   "λμνξ "
   "漢字かな "
   "€£¥ "
   "😀🚀🎉 "
   "👨‍👩‍👧 "
   "e\u0301 "
   "0123456789abcdefghijklmnopqrstuvwxyz\n"
   (make-string 140 #\x)))

(test-group "t1-small-sumtree-base-and-chunks"
  ;; Validation errors on invalid bases & chunk max-bytes
  (test-assert "T1 rejects base 0"
    (raises-assertion? (lambda () (call-with-test-sumtree-base 0 (lambda () #t)))))
  (test-assert "T1 rejects base 1"
    (raises-assertion? (lambda () (call-with-test-sumtree-base 1 (lambda () #t)))))
  (test-assert "T1 rejects non-int base"
    (raises-assertion? (lambda () (call-with-test-sumtree-base 'bad (lambda () #t)))))
  (test-assert "T1 rejects chunk max-bytes 15"
    (raises-assertion? (lambda () (call-with-test-rope-chunk-max-bytes 15 (lambda () #t)))))
  (test-assert "T1 rejects odd chunk max-bytes 63"
    (raises-assertion? (lambda () (call-with-test-rope-chunk-max-bytes 63 (lambda () #t)))))
  (test-assert "T1 rejects oversized chunk max-bytes 2048"
    (raises-assertion? (lambda () (call-with-test-rope-chunk-max-bytes 2048 (lambda () #t)))))

  ;; Base-2 deep SumTree / SumTreeMap / SumTreeSet checks
  (call-with-test-sumtree-base 2
    (lambda ()
      (let* ((int-spec (make-sumtree-spec #:empty-summary 0
                                          #:add-summary +
                                          #:item-summary (lambda (x) x)))
             (vec (list->vector (iota 100 1)))
             (t (sumtree-from-vector int-spec vec))
             (c (make-sumtree-cursor t)))
        (test-assert "T1 base-2 100-item sumtree height >= 4"
          (>= (sumtree-height t) 4))
        (test-assert "T1 base-2 sumtree invariants hold"
          (sumtree-check-invariants! t))
        ;; Cursor forward / backward / seek-forward consistency
        (let ((fwd '()) (bwd '()))
          (let lp ()
            (when (sumtree-cursor-valid? c)
              (set! fwd (cons (sumtree-cursor-item c) fwd))
              (sumtree-cursor-next! c)
              (lp)))
          (sumtree-cursor-reset! c 'end)
          (let lp2 ()
            (let ((it (sumtree-cursor-prev! c)))
              (when it
                (set! bwd (cons it bwd))
                (lp2))))
          (test-equal "T1 base-2 cursor forward matches 1..100" (iota 100 1) (reverse fwd))
          (test-equal "T1 base-2 cursor backward matches 1..100" (iota 100 1) bwd))
        (sumtree-cursor-reset! c 'start)
        (test-equal "T1 base-2 cursor seek-forward hits exact item"
          50 (sumtree-cursor-item (let ((_ (sumtree-cursor-seek-forward! c (lambda (s) (>= s 1275))))) c)))
        ;; Split/concat drain to empty
        (let-values (((l r) (sumtree-split-at t (lambda (s) (> s 2000)))))
          (test-assert "T1 base-2 split halves preserve invariants"
            (and (sumtree-check-invariants! l)
                 (sumtree-check-invariants! r)
                 (sumtree-check-invariants! (sumtree-concat l r))))
          (test-equal "T1 base-2 split+concat preserves sum"
            5050 (sumtree-summary (sumtree-concat l r))))
        (let ((drained (let lp ((cur t))
                         (if (sumtree-empty? cur)
                             cur
                             (let-values (((_l r) (sumtree-split-at cur (lambda (s) (> s 0))
                                                                    (lambda (_it _p) (values #f #f)))))
                               (test-assert (sumtree-check-invariants! r))
                               (lp r))))))
          (test-assert "T1 base-2 drained tree is empty" (sumtree-empty? drained))))
      ;; Base-2 SumTreeMap & SumTreeSet
      (let ((m (alist->sumtree-map < (map (lambda (i) (cons i (* i 10))) (iota 100))))
            (s (list->sumtree-set < (iota 100))))
        (test-assert "T1 base-2 sumtree-map height >= 4 & valid"
          (and (>= (sumtree-height (sumtree-map-tree m)) 4)
               (sumtree-map-check-invariants! m)))
        (test-assert "T1 base-2 sumtree-set height >= 4 & valid"
          (and (>= (sumtree-height (sumtree-set-tree s)) 4)
               (sumtree-set-check-invariants! s)))
        (let loop ((i 0) (cm m) (cs s))
          (if (>= i 100)
              (test-assert "T1 base-2 map/set deleted down to empty"
                (and (sumtree-map-empty? cm) (sumtree-set-empty? cs)))
              (let ((nm (sumtree-map-delete cm i))
                    (ns (sumtree-set-delete cs i)))
                (when (= (modulo i 17) 0)
                  (test-assert (sumtree-map-check-invariants! nm))
                  (test-assert (sumtree-set-check-invariants! ns)))
                (loop (+ i 1) nm ns)))))))

  ;; Base-2 + 64B chunk deep Rope with materialized chunk index + lazy splice fuzz
  (call-with-test-sumtree-base 2
    (lambda ()
      (call-with-test-rope-chunk-max-bytes 64
        (lambda ()
          (let* ((seed-bv (t3-repeat-bv (string->utf8 "a\tλ€😀\r\n0123456789xyz") 200))
                 (r0 (bytevector->rope seed-bv)))
            (test-assert "T1 64B/base-2 rope height >= 4"
              (>= (sumtree-height (rope-sumtree r0)) 4))
            (test-assert "T1 64B/base-2 rope chunk count > 70"
              (> (sumtree-item-count (rope-sumtree r0)) 70))
            (test-assert "T1 64B/base-2 initial rope deep invariants"
              (rope-check-invariants! r0 #:deep? #t))
            (test-assert "T1 64B/base-2 rope matches flat oracle summary"
              (text-summary=? (rope-summary r0) (ora-summary (flat-oracle-analyze seed-bv))))
            ;; Force materialized chunk index to exercise lazy 'splice recipes under 64B chunks
            (rope-chunk-index r0)
            (call-with-seed-iterations
             "t1-rope-64b-b2"
             (lambda (iter-seed _iter)
               (let* ((rng (make-prng (derive-seed iter-seed 't1-rope)))
                      (ops-n (test-operations 60))
                      (ops (let lp ((k 0) (acc '()))
                             (if (>= k ops-n)
                                 (reverse acc)
                                 (let ((kind (rng 3))
                                       (a (rng 4096))
                                       (b (rng 4096))
                                       (fi (rng (vector-length %t4-utf8-frags))))
                                   (lp (+ k 1) (cons (vector kind a b fi) acc)))))))
                 (define (run-ops ops-list check-fail?)
                   (let lp ((cur-r r0) (cur-flat seed-bv) (rest ops-list) (idx 0))
                     (if (null? rest)
                         #t
                         (let* ((op (car rest))
                                (kind (vector-ref op 0))
                                (len (bytevector-length cur-flat))
                                (raw-p1 (if (= len 0) 0 (modulo (vector-ref op 1) (+ len 1))))
                                (raw-p2 (if (= len 0) 0 (modulo (vector-ref op 2) (+ len 1))))
                                (p1 (rope-clip-offset cur-r (min raw-p1 raw-p2) 'left))
                                (p2 (rope-clip-offset cur-r (max raw-p1 raw-p2) 'right))
                                (frag (string->utf8 (vector-ref %t4-utf8-frags (vector-ref op 3)))))
                           (let-values (((next-r next-flat)
                                         (case kind
                                           ((0) (values (rope-insert cur-r p1 frag)
                                                        (flat-replace cur-flat p1 p1 frag)))
                                           ((1) (values (rope-delete cur-r p1 p2)
                                                        (flat-replace cur-flat p1 p2 #vu8())))
                                           (else (values (rope-replace cur-r p1 p2 frag)
                                                         (flat-replace cur-flat p1 p2 frag))))))
                             (when (= (modulo idx 10) 0)
                               (rope-chunk-index next-r))
                             (let ((ok? (and (bytevector=? (rope->bytevector next-r) next-flat)
                                             (text-summary=? (rope-summary next-r)
                                                             (ora-summary (flat-oracle-analyze next-flat)))
                                             (rope-check-invariants! next-r #:deep? #t))))
                               (if (not ok?)
                                   (if check-fail? #t (error "T1 rope mismatch" idx))
                                   (lp next-r next-flat (cdr rest) (+ idx 1)))))))))
                 (let ((res (with-exception-handler
                              (lambda (ex)
                                (let ((shrunk (shrink-failing-ops
                                               ops
                                               (lambda (cand)
                                                 (with-exception-handler
                                                   (lambda (_e) #t)
                                                   (lambda () (not (run-ops cand #t)))
                                                   #:unwind? #t)))))
                                  (report-shrunk-ops! "t1-rope-64b-b2" iter-seed (length ops) shrunk))
                                (raise-exception ex))
                              (lambda () (run-ops ops #f))
                              #:unwind? #t)))
                   (test-assert "T1 64B/base-2 randomized rope fuzz passed" res)))))))))))

(define (run-t3-seam-fuzz! label base chunk-max)
  (let ((exec
         (lambda ()
           (call-with-seed-iterations
            label
            (lambda (iter-seed _iter)
              (let* ((rng (make-prng (derive-seed iter-seed label)))
                     (n-frags (vector-length %t3-frag-pool))
                     (ops-n (test-operations 65))
                     (ops (let lp ((k 0) (acc '()))
                            (if (>= k ops-n)
                                (reverse acc)
                                (let ((kind (rng 10))
                                      (a (rng 4096))
                                      (b (rng 4096))
                                      (fi (rng n-frags))
                                      (bias-l (if (= (rng 2) 0) 'left 'right))
                                      (bias-r (if (= (rng 2) 0) 'left 'right)))
                                  (lp (+ k 1)
                                      (cons (vector kind a b fi bias-l bias-r) acc)))))))
                (define (run-ops ops-list check-fail?)
                  (let lp ((cur-r rope-empty) (cur-flat #vu8()) (rest ops-list) (idx 0))
                    (if (null? rest)
                        #t
                        (let* ((op (car rest))
                               (kind (vector-ref op 0))
                               (len (bytevector-length cur-flat))
                               (raw-a (if (= len 0) 0 (modulo (vector-ref op 1) (+ len 1))))
                               (raw-b (if (= len 0) 0 (modulo (vector-ref op 2) (+ len 1))))
                               (lo (min raw-a raw-b))
                               (hi (max raw-a raw-b))
                               (frag (vector-ref %t3-frag-pool (vector-ref op 3)))
                               (bl (vector-ref op 4))
                               (br (vector-ref op 5)))
                          (let-values
                              (((next-r next-flat)
                                (cond
                                 ;; Arbitrary mid-codepoint raw byte split + rope-concat seam heal!
                                 ((< kind 4)
                                  (let* ((k raw-a)
                                         (rl (bytevector->rope cur-flat 0 k))
                                         (rr (bytevector->rope cur-flat k (- len k))))
                                    (unless (and (rope-check-invariants! rl #:deep? #t)
                                                 (rope-check-invariants! rr #:deep? #t))
                                      (error "T3 raw split half failed invariant" k len))
                                    (values (rope-concat rl rr) cur-flat)))
                                 ;; Periodic EOL detect/normalize + chunk-cursor streaming slice
                                 ((= kind 4)
                                  (let* ((eol (rope-detect-eol cur-r))
                                         (norm (rope-normalize-crlf cur-r))
                                         (cc (make-rope-chunk-cursor cur-r lo))
                                         (sl (rope-chunk-cursor-slice->bytevector! cc lo hi))
                                         (exp-sl (t3-bv-slice cur-flat lo hi)))
                                    (unless (and (memq eol '(lf crlf mixed raw))
                                                 (bytevector=? sl exp-sl)
                                                 (rope-check-invariants! norm #:deep? #t)
                                                 (or (not (memq eol '(lf crlf)))
                                                     (bytevector=? (rope->bytevector/eol norm eol) cur-flat)))
                                      (error "T3 cursor/EOL check failed" eol lo hi))
                                    (values cur-r cur-flat)))
                                 ;; Replace/insert/delete validating unaligned assertion rejection
                                 (else
                                  (when (or (not (rope-valid-char-boundary? cur-r lo))
                                            (not (rope-valid-char-boundary? cur-r hi)))
                                    (unless (raises-assertion?
                                             (lambda () (rope-replace cur-r lo hi frag)))
                                      (error "T3 failed to reject mid-codepoint replace" lo hi)))
                                  (let* ((c1 (rope-clip-offset cur-r lo bl))
                                         (c2 (rope-clip-offset cur-r hi br))
                                         (s1 (min c1 c2))
                                         (s2 (max c1 c2)))
                                    (values (rope-replace cur-r s1 s2 frag)
                                            (flat-replace cur-flat s1 s2 frag)))))))
                            (let ((ok? (and (bytevector=? (rope->bytevector next-r) next-flat)
                                            (text-summary=? (rope-summary next-r)
                                                            (ora-summary (flat-oracle-analyze next-flat)))
                                            (rope-check-invariants! next-r #:deep? #t))))
                              (if (not ok?)
                                  (if check-fail? #t (error "T3 oracle mismatch" idx kind))
                                  (lp next-r next-flat (cdr rest) (+ idx 1)))))))))
                (let ((res (with-exception-handler
                             (lambda (ex)
                               (let ((shrunk (shrink-failing-ops
                                              ops
                                              (lambda (cand)
                                                (with-exception-handler
                                                  (lambda (_e) #t)
                                                  (lambda () (not (run-ops cand #t)))
                                                  #:unwind? #t)))))
                                 (report-shrunk-ops! label iter-seed (length ops) shrunk))
                               (raise-exception ex))
                             (lambda () (run-ops ops #f))
                             #:unwind? #t)))
                  (test-assert (format #f "T3 ~a raw-byte seam healing fuzz passed" label) res))))
            #:min-iterations 2))))
    (if (and base chunk-max)
        (call-with-test-sumtree-base base
          (lambda ()
            (call-with-test-rope-chunk-max-bytes chunk-max exec)))
        (exec))))

(test-group "t3-raw-byte-seam-healing-fuzz"
  ;; Targeted seam-healing cases across incomplete 2/3/4-byte UTF-8 and ZWJ emoji
  (let* ((zwj (string->utf8 "👨‍👩‍👧"))
         (zlen (bytevector-length zwj))
         (lead (t3-repeat-bv #vu8(#x61) 60)))
    (call-with-test-sumtree-base 2
      (lambda ()
        (call-with-test-rope-chunk-max-bytes 64
          (lambda ()
            (do ((cut 1 (+ cut 1))) ((>= cut zlen))
              (let* ((full (t3-bv-concat lead (t3-bv-concat zwj lead)))
                     (split-at (+ (bytevector-length lead) cut))
                     (rl (bytevector->rope full 0 split-at))
                     (rr (bytevector->rope full split-at (- (bytevector-length full) split-at)))
                     (healed (rope-concat rl rr))
                     (ora (flat-oracle-analyze full)))
                (test-assert (format #f "T3 ZWJ seam heal cut=~a invariants" cut)
                  (rope-check-invariants! healed #:deep? #t))
                (test-assert (format #f "T3 ZWJ seam heal cut=~a raw flag cleared" cut)
                  (not (rope-has-raw-bytes? healed)))
                (test-assert (format #f "T3 ZWJ seam heal cut=~a summary matches oracle" cut)
                  (text-summary=? (rope-summary healed) (ora-summary ora))))))))))
  ;; Randomized seam-healing oracle fuzz under default (6, 1024B) and T1 (2, 64B)
  (run-t3-seam-fuzz! "t3-default-b6-1024" #f #f)
  (run-t3-seam-fuzz! "t3-small-b2-64" 2 64))

(define (verify-rope-coords-exhaustive! label bv)
  (let* ((r (bytevector->rope bv))
         (total (bytevector-length bv))
         (ora (flat-oracle-analyze bv))
         (bs (ora-boundary? ora))
         (fl (ora-floor-b ora))
         (cl (ora-ceil-b ora))
         (bc (ora-b->char ora))
         (bu (ora-b->u16 ora))
         (br (ora-b->row ora))
         (bcol (ora-b->col ora))
         (bucol (ora-b->u16col ora))
         (su16 (ora-step-u16 ora))
         (mismatches 0))
    (unless (and (bytevector=? (rope->bytevector r) bv)
                 (text-summary=? (rope-summary r) (ora-summary ora))
                 (rope-check-invariants! r #:deep? #t))
      (set! mismatches (+ mismatches 1)))
    (do ((b 0 (+ b 1))) ((> b total))
      (let ((is-b (vector-ref bs b))
            (efl (vector-ref fl b))
            (ecl (vector-ref cl b)))
        (unless (and (eq? (rope-valid-char-boundary? r b) is-b)
                     (= (rope-clip-offset r b 'left) efl)
                     (= (rope-floor-char-boundary r b) efl)
                     (= (rope-clip-offset r b 'right) ecl)
                     (= (rope-ceil-char-boundary r b) ecl))
          (set! mismatches (+ mismatches 1)))
        (if is-b
            (let ((ec (vector-ref bc b))
                  (eu (vector-ref bu b))
                  (er (vector-ref br b))
                  (ecol (vector-ref bcol b))
                  (eucol (vector-ref bucol b)))
              (unless (and (= (rope-byte->char r b) ec)
                           (= (rope-char->byte r ec) b)
                           (= (rope-byte->utf16 r b) eu)
                           (= (rope-utf16->byte r eu) b))
                (set! mismatches (+ mismatches 1)))
              (when (= (vector-ref su16 b) 2)
                (unless (= (rope-utf16->byte r (+ eu 1)) b)
                  (set! mismatches (+ mismatches 1))))
              (let-values (((pr pc) (rope-byte->point r b))
                           ((cprl cpcl) (rope-clip-point r er ecol 'left))
                           ((cprr cpcr) (rope-clip-point r er ecol 'right)))
                (unless (and (= pr er) (= pc ecol)
                             (= (rope-point->byte r er ecol 'left) b)
                             (= (rope-point->byte r er ecol 'right) b)
                             (= cprl er) (= cpcl ecol)
                             (= cprr er) (= cpcr ecol))
                  (set! mismatches (+ mismatches 1))))
              (let-values (((ur uc) (rope-byte->point-utf16 r b))
                           ((curl cucl) (rope-clip-point-utf16 r er eucol 'left))
                           ((curr cucr) (rope-clip-point-utf16 r er eucol 'right)))
                (unless (and (= ur er) (= uc eucol)
                             (= (rope-point-utf16->byte r er eucol 'left) b)
                             (= (rope-point-utf16->byte r er eucol 'right) b)
                             (= curl er) (= cucl eucol)
                             (= curr er) (= cucr eucol))
                  (set! mismatches (+ mismatches 1)))
                (when (= (vector-ref su16 b) 2)
                  (unless (and (= (rope-point-utf16->byte r er (+ eucol 1) 'left) b)
                               (= (rope-point-utf16->byte r er (+ eucol 1) 'right) (+ b 4)))
                    (set! mismatches (+ mismatches 1))))))
            ;; Interior UTF-8 continuation byte: verify 'left and 'right snapping
            (let ((er (vector-ref br b))
                  (ecol (vector-ref bcol b)))
              (let-values (((cprl cpcl) (rope-clip-point r er ecol 'left))
                           ((cprr cpcr) (rope-clip-point r er ecol 'right))
                           ((efr efc) (rope-byte->point r efl))
                           ((ecr ecc) (rope-byte->point r ecl)))
                (unless (and (= (rope-point->byte r er ecol 'left) efl)
                             (= (rope-point->byte r er ecol 'right) ecl)
                             (= cprl efr) (= cpcl efc)
                             (= cprr ecr) (= cpcr ecc))
                  (set! mismatches (+ mismatches 1))))))))
    ;; Out-of-bounds clamping
    (let* ((end-row (text-summary-lines-row (ora-summary ora)))
           (end-col (text-summary-lines-col-bytes (ora-summary ora)))
           (end-ucol (text-summary-last-line-utf16 (ora-summary ora))))
      (let-values (((cpr cpc) (rope-clip-point r (+ end-row 10) 999999))
                   ((upr upc) (rope-clip-point-utf16 r (+ end-row 10) 999999)))
        (unless (and (= (rope-clip-offset r (+ total 100) 'left) total)
                     (= (rope-clip-offset r (+ total 100) 'right) total)
                     (= (rope-point->byte r (+ end-row 10) 999999) total)
                     (= (rope-point-utf16->byte r (+ end-row 10) 999999) total)
                     (= cpr end-row) (= cpc end-col)
                     (= upr end-row) (= upc end-ucol))
          (set! mismatches (+ mismatches 1)))))
    (test-equal (format #f "T4 ~a exhaustive coords (len=~a) -> 0 mismatches" label total)
      0 mismatches)))

(define (make-random-t4-bv rng raw-mode? target-len)
  (let ((pool (if raw-mode? %t3-frag-pool %t4-utf8-frags)))
    (let lp ((acc '()) (cur-len 0))
      (if (>= cur-len target-len)
          (let ((tot (apply + (map bytevector-length acc))))
            (let ((out (make-bytevector tot 0)))
              (let copy ((xs (reverse acc)) (off 0))
                (if (null? xs)
                    out
                    (let* ((f (car xs))
                           (fl (bytevector-length f)))
                      (when (> fl 0) (bytevector-copy! f 0 out off fl))
                      (copy (cdr xs) (+ off fl)))))))
          (let* ((el (vector-ref pool (rng (vector-length pool))))
                 (bv (if (bytevector? el) el (string->utf8 el))))
            (lp (cons bv acc) (+ cur-len (bytevector-length bv))))))))

(test-group "t4-coordinate-roundtrip-properties"
  (let ((rng (make-prng (derive-seed (test-seed) 't4-coords))))
    (for-each
     (lambda (cfg)
       (let ((tag (car cfg))
             (base (cadr cfg))
             (cmax (caddr cfg)))
         (let ((body
                (lambda ()
                  (do ((i 0 (+ i 1))) ((>= i 8))
                    (let* ((raw? (>= i 4))
                           (tlen (if (= i 0) 0 (+ 20 (rng 1400))))
                           (bv (make-random-t4-bv rng raw? tlen)))
                      (verify-rope-coords-exhaustive!
                       (format #f "~a-~a-~a" tag (if raw? "raw" "utf8") i)
                       bv))))))
           (if (and base cmax)
               (call-with-test-sumtree-base base
                 (lambda () (call-with-test-rope-chunk-max-bytes cmax body)))
               (body)))))
     '(("b6-1024" #f #f)
       ("b2-64" 2 64)))))

(finish-test-suite! "guixmacs-rope")
