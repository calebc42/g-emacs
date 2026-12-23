;;; guixmacs --- Milestone 1D 5-Stage DisplayMap Pipeline Test Suite
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 exceptions)
             (ice-9 ports)
             (ice-9 textual-ports)
             (guixmacs result)
             (guixmacs sumtree)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs buffer)
             (guixmacs display-map))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-display-map.scm"))
                "/test-support.scm"))

(define (utf8-char-boundary-bytes rope)
  "Return sorted list of all UTF-8 codepoint start byte offsets in ROPE (including EOF),
skipping 0-width combining marks so round-trip tests check grapheme-cluster starts."
  (let* ((s (rope->string rope))
         (len (string-length s)))
    (let loop ((i 0) (b 0) (acc '()))
      (if (>= i len)
          (reverse (cons b acc))
          (let* ((ch (string-ref s i))
                 (cp (char->integer ch))
                 (blen (cond ((<= cp #x7F) 1)
                             ((<= cp #x7FF) 2)
                             ((<= cp #xFFFF) 3)
                             (else 4)))
                 (w (default-terminal-char-width ch))
                 (next-acc (if (or (> w 0) (char=? ch #\newline) (char=? ch #\tab))
                               (cons b acc)
                               acc)))
            (loop (+ i 1) (+ b blen) next-acc))))))

(define (assert-roundtrip-all-bytes! dsnap folded-ranges)
  "Verify exact round-trip `(display-point->buffer-byte ds (buffer-byte->display-point ds b)) == b`
for every non-folded grapheme-start byte B in DSNAP, plus `display-point->buffer-point` parity."
  (let* ((rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap)))
         (bytes (utf8-char-boundary-bytes rope))
         (mismatches 0))
    (for-each
     (lambda (b)
       (let ((inside-fold? (any (lambda (r) (and (> b (car r)) (< b (cdr r)))) folded-ranges)))
         (unless inside-fold?
           (let* ((dpt (buffer-byte->display-point dsnap b))
                  (back-b (display-point->buffer-byte dsnap dpt))
                  (back-pt (display-point->buffer-point dsnap dpt))
                  (exp-pt (call-with-values (lambda () (rope-byte->point rope b)) cons)))
             (unless (and (= back-b b) (equal? back-pt exp-pt))
               (set! mismatches (+ mismatches 1))
               (format (current-error-port)
                       "roundtrip mismatch at byte ~a: dpt=~s back-b=~a back-pt=~s exp-pt=~s~%"
                       b dpt back-b back-pt exp-pt))))))
     bytes)
    (test-equal 0 mismatches)))

(test-begin "guixmacs-display-map")

;;; ============================================================================
;;; 1. Identity, Caching & SumTree Invariants
;;; ============================================================================

(test-group "identity-and-caching"
  (let* ((buf (make-buffer "alpha\nbeta\ngamma" #:name "plain.txt"))
         (dm (make-display-map buf))
         (ds1 (display-map-snapshot dm))
         (ds2 (display-map-snapshot dm)))
    (test-assert (display-map? dm))
    (test-assert (display-snapshot? ds1))
    ;; Cache hit when unchanged
    (test-assert (eq? ds1 ds2))
    (test-equal 3 (display-snapshot-row-count ds1))
    (test-equal 5 (display-snapshot-max-cols ds1))
    (test-equal '("alpha" "beta" "gamma")
                (map display-row-text (display-snapshot-rows ds1 0 10)))
    (test-assert (sumtree-check-invariants! (display-snapshot-rows-sumtree ds1)))
    (assert-roundtrip-all-bytes! ds1 '())
    ;; Buffer edit invalidates cache
    (buffer-insert! buf 5 "!")
    (let ((ds3 (display-map-snapshot dm)))
      (test-assert (not (eq? ds1 ds3)))
      (test-equal "alpha!" (display-row-text (display-snapshot-row-at ds3 0)))
      (assert-roundtrip-all-bytes! ds3 '()))
    ;; Config mutation invalidates cache
    (let ((ds3 (display-map-snapshot dm)))
      (display-map-set-tab-width! dm 4)
      (let ((ds4 (display-map-snapshot dm)))
        (test-assert (not (eq? ds3 ds4)))
        (test-equal 4 (display-snapshot-tab-width ds4))))))

;;; ============================================================================
;;; 2. Stage 1: InlayMap ('before / 'after + Anchor Survival Across Edits/Undo)
;;; ============================================================================

(test-group "stage1-inlay-map"
  (let* ((buf (make-buffer "(define x 42)\n(define y 99)" #:name "inlay.scm"))
         (dm (make-display-map buf))
         (a-x (buffer-anchor-at buf 9 'right))      ; right after 'x'
         (a-start (buffer-anchor-at buf 0 'right))  ; line start
         (a-eol (buffer-anchor-at buf 13 'left))    ; line 0 EOL
         (id1 (display-map-add-inlay! dm a-x ": Int" #:side 'after #:kind 'type))
         (id2 (display-map-add-inlay! dm a-x "/*val*/" #:side 'before #:kind 'param))
         (id3 (display-map-add-inlay! dm a-start ">> " #:side 'before))
         (id4 (display-map-add-inlay! dm a-eol " ; end" #:side 'after)))
    (let ((ds (display-map-snapshot dm)))
      (test-equal ">> (define x/*val*/: Int 42) ; end"
                  (display-row-text (display-snapshot-row-at ds 0)))
      ;; Byte 0 sits AFTER 'before inlay ">> " -> col 3
      (test-equal (make-display-point 0 3) (buffer-byte->display-point ds 0))
      ;; Byte 9 sits AFTER 'before inlay "/*val*/" (col 3+9+7=19) and BEFORE 'after inlay ": Int"
      (test-equal (make-display-point 0 19) (buffer-byte->display-point ds 9))
      ;; Byte 10 (' ') sits after ": Int" (19+5=24) + 1? Wait: byte 9 is ' ', so byte 9 is at col 19,
      ;; ": Int" is cols [19..24), and byte 9's char ' ' is at col 24, so byte 10 ('4') is at col 25!
      (test-equal (make-display-point 0 25) (buffer-byte->display-point ds 10))
      ;; Byte 13 (EOL) sits BEFORE 'after inlay " ; end" -> col 28
      (test-equal (make-display-point 0 28) (buffer-byte->display-point ds 13))
      ;; Exact round-trip for EVERY byte in buffer!
      (assert-roundtrip-all-bytes! ds '()))
    ;; Anchor survival across preceding edit + undo
    (buffer-insert! buf 0 ";; hdr\n")
    (let ((ds-ed (display-map-snapshot dm)))
      (test-equal 3 (display-snapshot-row-count ds-ed))
      (test-equal ">> (define x/*val*/: Int 42) ; end"
                  (display-row-text (display-snapshot-row-at ds-ed 1)))
      (assert-roundtrip-all-bytes! ds-ed '()))
    (buffer-undo! buf)
    (let ((ds-un (display-map-snapshot dm)))
      (test-equal 2 (display-snapshot-row-count ds-un))
      (test-equal ">> (define x/*val*/: Int 42) ; end"
                  (display-row-text (display-snapshot-row-at ds-un 0)))
      (assert-roundtrip-all-bytes! ds-un '()))
    ;; Remove inlays
    (test-assert (display-map-remove-inlay! dm id1))
    (test-assert (not (display-map-remove-inlay! dm 99999)))
    (test-equal 3 (length (display-map-inlays dm)))
    (display-map-clear-inlays! dm)
    (test-equal 0 (length (display-map-inlays dm)))
    ;; Keep id2..id4 referenced
    (test-assert (and id2 id3 id4))))

;;; ============================================================================
;;; 3. Stage 2: FoldMap (Intra-line, Multi-line, Nested, Overlapping, Hidden Inlays/Blocks)
;;; ============================================================================

(test-group "stage2-fold-map"
  (let* ((src (string-append
               "line0\n"          ; 0..5   (\n at 5)
               "(define (foo x)\n"; 6..21  (\n at 21)
               "  (let ((y 1))\n" ; 22..36 (\n at 36)
               "    (+ x y)))\n"  ; 37..50 (\n at 50)
               "tail"))           ; 51..55
         (buf (make-buffer src #:name "fold.scm"))
         (dm (make-display-map buf))
         ;; Interior inlay & interior block (must hide when folded)
         (inl-inside (buffer-anchor-at buf 28 'right))
         (inl-before (buffer-anchor-at buf 13 'left)) ; just before fold start
         (blk-inside (buffer-anchor-at buf 28 'right)))
    (display-map-add-inlay! dm inl-inside "HIDDEN" #:side 'after)
    (display-map-add-inlay! dm inl-before "!" #:side 'before)
    (display-map-add-block! dm blk-inside 'above '("HIDDEN-DIAG"))
    ;; Outer multi-line fold: [13..49) (fuses "(define " + "⋯" + ")")
    (let* ((f-outer (display-map-fold! dm 13 49 #:placeholder "⋯"))
           ;; Nested fold strictly inside outer fold: [22..36)
           (f-inner (display-map-fold! dm 22 36 #:placeholder "INNER"))
           ;; Overlapping fold extending outer fold slightly? Let's test nested first
           (ds (display-map-snapshot dm)))
      (test-equal 3 (display-snapshot-row-count ds))
      (test-equal "line0" (display-row-text (display-snapshot-row-at ds 0)))
      (test-equal "(define!⋯)" (display-row-text (display-snapshot-row-at ds 1)))
      (test-equal "tail" (display-row-text (display-snapshot-row-at ds 2)))
      ;; Interior bytes inside [13..49) map to placeholder col 8!
      (test-equal (make-display-point 1 8) (buffer-byte->display-point ds 13))
      (test-equal (make-display-point 1 8) (buffer-byte->display-point ds 25))
      (test-equal (make-display-point 1 8) (buffer-byte->display-point ds 48))
      ;; Clicking placeholder col 8 returns fold-start byte 13
      (test-equal 13 (display-point->buffer-byte ds (make-display-point 1 8)))
      ;; Byte 49 (')') sits immediately after placeholder at col 9
      (test-equal (make-display-point 1 9) (buffer-byte->display-point ds 49))
      (test-equal 49 (display-point->buffer-byte ds (make-display-point 1 9)))
      (assert-roundtrip-all-bytes! ds '((13 . 49)))
      ;; Unfold outer -> inner fold becomes active, interior block/inlay still hidden by inner [22..36)
      (test-assert (display-map-unfold! dm f-outer))
      (let ((ds2 (display-map-snapshot dm)))
        (test-equal 5 (display-snapshot-row-count ds2))
        (test-equal "INNER" (display-row-text (display-snapshot-row-at ds2 2))))
      ;; Unfold inner -> interior inlay and interior block reappear!
      (test-assert (display-map-unfold! dm f-inner))
      (let ((ds3 (display-map-snapshot dm)))
        (test-equal 6 (display-snapshot-row-count ds3))
        (test-equal "HIDDEN-DIAG" (display-row-text (display-snapshot-row-at ds3 2)))
        (test-equal 'block-line (display-row-kind (display-snapshot-row-at ds3 2)))
        (assert-roundtrip-all-bytes! ds3 '())))
    ;; Overlapping folds [0..10) and [6..20) merge cleanly into [0..20)
    (let ((dm2 (make-display-map buf)))
      (display-map-fold! dm2 0 10 #:placeholder "<M>")
      (display-map-fold! dm2 6 20 #:placeholder "<O>")
      (let ((ds (display-map-snapshot dm2)))
        (test-equal 4 (display-snapshot-row-count ds))
        (test-equal "<M>)" (display-row-text (display-snapshot-row-at ds 0)))
        (assert-roundtrip-all-bytes! ds '((0 . 20)))))))

;;; ============================================================================
;;; 4. Stage 3: TabMap
;;; ============================================================================

(test-group "stage3-tab-map"
  (let* ((buf (make-buffer "\ta\tbb\t\t!" #:name "tabs.txt"))
         (dm (make-display-map buf #:tab-width 4))
         (ds (display-map-snapshot dm)))
    ;; \t -> 4 spaces (0..4), a -> (4..5), \t -> 3 spaces (5..8), bb -> (8..10),
    ;; \t -> 2 spaces (10..12), \t -> 4 spaces (12..16), ! -> (16..17)
    (test-equal "    a   bb      !" (display-row-text (display-snapshot-row-at ds 0)))
    (test-equal 17 (display-row-display-cols (display-snapshot-row-at ds 0)))
    (test-equal (make-display-point 0 0) (buffer-byte->display-point ds 0))
    (test-equal (make-display-point 0 4) (buffer-byte->display-point ds 1))
    (test-equal (make-display-point 0 5) (buffer-byte->display-point ds 2))
    (test-equal (make-display-point 0 8) (buffer-byte->display-point ds 3))
    (test-equal (make-display-point 0 16) (buffer-byte->display-point ds 7))
    ;; Clicking inside expanded tab spaces returns the tab's start byte
    (test-equal 0 (display-point->buffer-byte ds (make-display-point 0 2)))
    (test-equal 2 (display-point->buffer-byte ds (make-display-point 0 7)))
    (assert-roundtrip-all-bytes! ds '())
    ;; Tab alignment responds to preceding inlay
    (display-map-add-inlay! dm (buffer-anchor-at buf 0 'left) "XX" #:side 'before)
    (let ((ds2 (display-map-snapshot dm)))
      ;; "XX" (0..2) + \t -> 2 spaces (2..4)
      (test-equal "XX  a   bb      !" (display-row-text (display-snapshot-row-at ds2 0)))
      (assert-roundtrip-all-bytes! ds2 '()))))

;;; ============================================================================
;;; 5. Stage 4: WrapMap, Wide Unicode, Combining Marks & Custom measure-line-fn
;;; ============================================================================

(test-group "stage4-wrap-and-custom-measurer"
  ;; Wide CJK + Emoji + 0-width combining acute
  (let* ((buf (make-buffer (string-append "ab漢字e\u0301" "🦀z") #:name "wide.txt"))
         (dm (make-display-map buf #:wrap-width 5))
         (ds (display-map-snapshot dm)))
    ;; "ab" (2) + "漢" (2) = 4 <= 5; "字" (+2 = 6 > 5) wraps!
    ;; Row 0: "ab漢" (cols=4)
    ;; Row 1: "字" (2) + "e\u0301" (1+0=1 -> 3) + "🦀" (2 -> 5 <= 5) = "字e\u0301🦀" (cols=5)
    ;; Row 2: "z" (cols=1)
    (test-equal 3 (display-snapshot-row-count ds))
    (test-equal 'buffer-line (display-row-kind (display-snapshot-row-at ds 0)))
    (test-equal 'soft-wrap (display-row-kind (display-snapshot-row-at ds 1)))
    (test-equal 'soft-wrap (display-row-kind (display-snapshot-row-at ds 2)))
    (test-equal "ab漢" (display-row-text (display-snapshot-row-at ds 0)))
    (test-equal "字e\u0301🦀" (display-row-text (display-snapshot-row-at ds 1)))
    (test-equal "z" (display-row-text (display-snapshot-row-at ds 2)))
    (assert-roundtrip-all-bytes! ds '()))

  ;; Anti-stall guarantee: wrap-width = 1 on 2-col CJK + combining mark
  (let* ((buf (make-buffer "漢\u0301字" #:name "narrow.txt"))
         (dm (make-display-map buf #:wrap-width 1))
         (ds (display-map-snapshot dm)))
    (test-equal 2 (display-snapshot-row-count ds))
    (test-equal "漢\u0301" (display-row-text (display-snapshot-row-at ds 0)))
    (test-equal "字" (display-row-text (display-snapshot-row-at ds 1)))
    (assert-roundtrip-all-bytes! ds '()))

  ;; Custom proportional pixel measurer (W=14px, i=4px, other=8px; wrap-width=40px)
  (let* ((prop-char-w (lambda (ch)
                        (cond ((char=? ch #\W) 14)
                              ((char=? ch #\i) 4)
                              (else 8))))
         (prop-measure
          (lambda (text start-col max-width)
            (let ((len (string-length text)))
              (if (not max-width)
                  (let lp ((i 0) (c start-col))
                    (if (>= i len) (values len c) (lp (+ i 1) (+ c (prop-char-w (string-ref text i))))))
                  (let lp ((i 0) (c start-col))
                    (if (>= i len)
                        (values len c)
                        (let ((nc (+ c (prop-char-w (string-ref text i)))))
                          (if (<= nc max-width)
                              (lp (+ i 1) nc)
                              (values i c)))))))))
         (buf (make-buffer "WWiWiWW" #:name "prop.txt"))
         (dm (make-display-map buf #:wrap-width 40 #:measure-line-fn prop-measure))
         (ds (display-map-snapshot dm)))
    ;; Row 0: W(14)+W(28)+i(32) <= 40; next W(46) wraps -> "WWi" (32px)
    ;; Row 1: W(14)+i(18)+W(32) <= 40; next W(46) wraps -> "WiW" (32px)
    ;; Row 2: W(14) -> "W" (14px)
    (test-equal 3 (display-snapshot-row-count ds))
    (test-equal '("WWi" "WiW" "W")
                (map display-row-text (display-snapshot-rows ds 0 10)))
    (test-equal (make-display-point 0 28) (buffer-byte->display-point ds 2))
    (test-equal (make-display-point 1 14) (buffer-byte->display-point ds 4))
    (assert-roundtrip-all-bytes! ds '())))

;;; ============================================================================
;;; 6. Stage 5: BlockMap ('above / 'below, static & dynamic)
;;; ============================================================================

(test-group "stage5-block-map"
  (let* ((buf (make-buffer "first\nsecond\nthird" #:name "blocks.txt"))
         (dm (make-display-map buf))
         (a0 (buffer-anchor-at buf 0 'left))
         (a1 (buffer-anchor-at buf 8 'right))
         (a2 (buffer-anchor-at buf 15 'right))
         (b1 (display-map-add-block! dm a0 'above '(";; header-1" ";; header-2")))
         (b2 (display-map-add-block! dm a1 'below
                                     (lambda (bsnap)
                                       (list (format #f ";; diag v~a"
                                                     (buffer-snapshot-version bsnap))))))
         (b3 (display-map-add-block! dm a2 'below '(";; footer"))))
    (let ((ds (display-map-snapshot dm)))
      (test-equal 7 (display-snapshot-row-count ds))
      (test-equal '(";; header-1" ";; header-2" "first" "second" ";; diag v0" "third" ";; footer")
                  (map display-row-text (display-snapshot-rows ds 0 20)))
      ;; Buffer byte 0 skips above blocks -> display row 2
      (test-equal (make-display-point 2 0) (buffer-byte->display-point ds 0))
      ;; Buffer byte 6 ("second") -> display row 3
      (test-equal (make-display-point 3 0) (buffer-byte->display-point ds 6))
      ;; Buffer byte 13 ("third") skips below block -> display row 5
      (test-equal (make-display-point 5 0) (buffer-byte->display-point ds 13))
      ;; Clicking on a block-line maps cleanly to its attached buffer byte
      (test-equal 0 (display-point->buffer-byte ds (make-display-point 0 5)))
      (test-equal 12 (display-point->buffer-byte ds (make-display-point 4 3)))
      (test-equal 18 (display-point->buffer-byte ds (make-display-point 6 2)))
      (assert-roundtrip-all-bytes! ds '()))
    ;; Edit triggers dynamic block re-render with v1
    (buffer-insert! buf 0 "X")
    (let ((ds2 (display-map-snapshot dm)))
      (test-equal ";; diag v1" (display-row-text (display-snapshot-row-at ds2 4)))
      (assert-roundtrip-all-bytes! ds2 '()))
    (test-assert (display-map-remove-block! dm b2))
    (test-assert (and b1 b3))))

;;; ============================================================================
;;; 7. All 5 Stages Simultaneously + Tree-Sitter Folds + Viewport Slicing
;;; ============================================================================

(test-group "all-five-stages-combined"
  (let* ((scheme-lang (result-unwrap! (ts-load-language "scheme")))
         (src (call-with-input-file "scm/guixmacs/result.scm" get-string-all))
         (buf (make-buffer src #:name "result.scm" #:language scheme-lang))
         (_parse (result-unwrap! (buffer-reparse-now! buf)))
         (tree (buffer-snapshot-syntax-tree (buffer-snapshot buf)))
         (root (ts-tree-root-node tree))
         (dm (make-display-map buf #:tab-width 4 #:wrap-width 56)))
    ;; Fold first 3 multi-line top-level forms from Tree-sitter AST
    (let* ((nc (ts-node-named-child-count root))
           (folded-spans '()))
      (let lp ((i 0) (added 0))
        (when (and (< i nc) (< added 3))
          (let* ((node (ts-node-named-child root i))
                 (sb (ts-node-start-byte node))
                 (eb (ts-node-end-byte node)))
            (if (> (- eb sb) 60)
                (begin
                  (display-map-fold! dm (+ sb 8) (- eb 1) #:placeholder "⋯")
                  (set! folded-spans (cons (cons (+ sb 8) (- eb 1)) folded-spans))
                  (lp (+ i 1) (+ added 1)))
                (lp (+ i 1) added)))))
      (test-assert (>= (length folded-spans) 2))
      ;; Add inlays ('before and 'after) and 'above/'below blocks
      (let* ((first-fold-start (car (last folded-spans)))
             (a-top (buffer-anchor-at buf 0 'right))
             (a-mid (buffer-anchor-at buf first-fold-start 'right))
             (a-eof (buffer-anchor-at buf (buffer-byte-length buf) 'left)))
        (display-map-add-inlay! dm a-top "[FILE] " #:side 'before)
        (display-map-add-inlay! dm a-mid " :form" #:side 'before)
        (display-map-add-inlay! dm a-eof " <EOF>" #:side 'after)
        (display-map-add-block! dm a-top 'above '(";;; === Virtual Lens Header ==="))
        (display-map-add-block! dm a-eof 'below '(";;; === End Diagnostics ==="
                                                 ";;; 0 errors")))
      ;; Also insert a tabbed line with wide Unicode inside the buffer
      (buffer-insert! buf 0 ";; \t漢字テスト\tTabWrap\n")
      (let* ((shift (bytevector-length (string->utf8 ";; \t漢字テスト\tTabWrap\n")))
             (shifted-folds (map (lambda (p) (cons (+ (car p) shift) (+ (cdr p) shift)))
                                 folded-spans))
             (ds (display-map-snapshot dm))
             (rc (display-snapshot-row-count ds)))
        (test-assert (> rc 30))
        (test-assert (sumtree-check-invariants! (display-snapshot-rows-sumtree ds)))
        ;; Verify exact round-trip for EVERY non-folded byte across the entire file!
        (assert-roundtrip-all-bytes! ds shifted-folds)
        ;; Verify O(log R + K) viewport slicing returns contiguous indices
        (let* ((vp-start (min 10 (- rc 1)))
               (vp (display-snapshot-rows ds vp-start 60)))
          (test-equal (min 60 (- rc vp-start)) (length vp))
          (let lp ((rows vp) (expected vp-start))
            (when (pair? rows)
              (let ((r (car rows))
                    (at (display-snapshot-row-at ds expected)))
                (test-equal expected (display-row-index r))
                (test-equal (display-row-index at) (display-row-index r))
                (test-equal (display-row-kind at) (display-row-kind r))
                (test-equal (display-row-buffer-row at) (display-row-buffer-row r))
                (test-equal (display-row-buffer-start-byte at) (display-row-buffer-start-byte r))
                (test-equal (display-row-buffer-end-byte at) (display-row-buffer-end-byte r))
                (test-equal (display-row-display-cols at) (display-row-display-cols r))
                (test-equal (display-row-text at) (display-row-text r)))
              (lp (cdr rows) (+ expected 1)))))))))

;;; ============================================================================
;;; 8. Slice H5 Regressions (D-01..D-06 & Incremental Splicing Parity)
;;; ============================================================================

(test-group "h5-display-map-hardening"
  ;; D-01: Lossless raw bytes (0x80..0xFF) mixed with UTF-8, tabs & soft-wraps
  (let* ((raw-bv (u8-list->bytevector
                  (append (bytevector->u8-list (string->utf8 "aλ"))
                          '(#xFF #x80)
                          (bytevector->u8-list (string->utf8 "\t🦀"))
                          '(#xC3) ; truncated UTF-8 lead byte
                          (bytevector->u8-list (string->utf8 "z")))))
         (buf (make-buffer raw-bv #:name "raw.bin"))
         (dm (make-display-map buf #:tab-width 4 #:wrap-width 5))
         (ds (display-map-snapshot dm))
         (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds)))
         (total (rope-byte-length rope)))
    (test-assert "rope flags raw bytes" (rope-has-raw-bytes? rope))
    ;; Every valid char boundary (including each individual raw byte!) round-trips identically
    (let loop ((b 0) (mismatches 0))
      (if (> b total)
          (test-equal "raw-byte DisplayMap exact round-trip across tabs & wraps (D-01)" 0 mismatches)
          (if (or (= b total) (rope-valid-char-boundary? rope b))
              (let* ((dpt (buffer-byte->display-point ds b))
                     (back (display-point->buffer-byte ds dpt)))
                (loop (+ b 1) (if (= back b) mismatches (+ mismatches 1))))
              (loop (+ b 1) mismatches)))))

  ;; D-02: Incremental splicing produces identical snapshots to full rebuild across edits/undo/folds
  (let* ((lines (let lp ((i 0) (acc '()))
                  (if (>= i 40)
                      (string-join (reverse acc) "\n")
                      (lp (+ i 1) (cons (format #f "line-~2,'0d: (+ ~a 1)" i i) acc)))))
         (buf (make-buffer lines #:name "inc.scm"))
         (dm (make-display-map buf #:tab-width 4 #:wrap-width 14)))
    (display-map-fold! dm 50 120 #:placeholder "<FOLD>")
    (display-map-add-inlay! dm (buffer-anchor-at buf 10 'right) ":T" #:side 'after)
    (display-map-add-block! dm (buffer-anchor-at buf 0 'left) 'above '("HDR"))
    (let ((_ds0 (display-map-snapshot dm)))
      ;; Perform interior edit, multi-line insert, delete, and undo
      (buffer-insert! buf 200 "INSERTED\nEXTRA\n")
      (buffer-delete! buf 10 15)
      (let* ((ds-inc (display-map-snapshot dm))
             ;; Fresh DisplayMap with identical config forces full projection oracle
             (dm-oracle (make-display-map buf #:tab-width 4 #:wrap-width 14)))
        (display-map-fold! dm-oracle 45 115 #:placeholder "<FOLD>")
        (display-map-add-inlay! dm-oracle (buffer-anchor-at buf 10 'right) ":T" #:side 'after)
        (display-map-add-block! dm-oracle (buffer-anchor-at buf 0 'left) 'above '("HDR"))
        (let ((ds-full (display-map-snapshot dm-oracle)))
          (test-equal "incremental row count matches full projection (D-02)"
            (display-snapshot-row-count ds-full)
            (display-snapshot-row-count ds-inc))
          (test-equal "incremental max-cols matches full projection (D-02)"
            (display-snapshot-max-cols ds-full)
            (display-snapshot-max-cols ds-inc))
          (test-equal "incremental all row texts match full projection (D-02)"
            (map display-row-text (display-snapshot-rows ds-full 0 200))
            (map display-row-text (display-snapshot-rows ds-inc 0 200)))
          (test-assert "incremental SumTree invariants clean (D-02)"
            (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-inc)))
          (assert-roundtrip-all-bytes! ds-inc '((45 . 115)))))))

  ;; D-03: Multi-line fold preserves visible 'below block on start-r & 'above block on end-r
  (let* ((buf (make-buffer "row0-pre[FOLD\nmiddle\nEND]row2-post\nrow3" #:name "d03.txt"))
         (dm (make-display-map buf)))
    ;; Fold spans [8..25) (rows 0..2). Place visible 'below block at row 0 col 0 (<= 8)
    ;; and visible 'above block at row 2 col 5 (>= 25).
    (display-map-add-block! dm (buffer-anchor-at buf 0 'left) 'below '("BELOW-START"))
    (display-map-add-block! dm (buffer-anchor-at buf 26 'right) 'above '("ABOVE-END"))
    (display-map-fold! dm 8 25 #:placeholder "...")
    (let* ((ds (display-map-snapshot dm))
           (texts (map display-row-text (display-snapshot-rows ds 0 10))))
      (test-equal "multi-line fold preserves both 'above on end-r and 'below on start-r (D-03)"
        '("ABOVE-END" "row0-pre...row2-post" "BELOW-START" "row3")
        texts)))

  ;; D-04: Tabs in 'after inlays, fold placeholders, and virtual blocks + wrapped non-buffer bounds
  (let* ((buf (make-buffer "abXY" #:name "d04.txt"))
         (dm (make-display-map buf #:tab-width 4)))
    (display-map-add-inlay! dm (buffer-anchor-at buf 2 'right) ":\tZ" #:side 'after)
    (display-map-add-block! dm (buffer-anchor-at buf 0 'left) 'above '("A\tB"))
    (let* ((ds (display-map-snapshot dm))
           (blk-row (display-snapshot-row-at ds 0))
           (txt-row (display-snapshot-row-at ds 1)))
      ;; Block "A\tB" with tab-width 4 -> "A   B" (cols=5)
      (test-equal "virtual block expands tabs via tab-width (D-04)" "A   B" (display-row-text blk-row))
      (test-equal "virtual block tab width exact (D-04)" 5 (display-row-display-cols blk-row))
      ;; Buffer "ab" (cols 0..2) + 'after inlay ":\tZ" (col 2..3 ':', tab 3..4 ' ', col 4..5 'Z') + "XY"
      (test-equal "after-inlay with tab renders expanded spaces (D-04)"
        "ab: ZXY" (display-row-text txt-row))
      ;; Byte 2 must still sit BEFORE 'after inlay at col 2!
      (test-equal "byte at 'after inlay with tab still maps before inlay (D-04)"
        (make-display-point 1 2) (buffer-byte->display-point ds 2))
      (assert-roundtrip-all-bytes! ds '())))

  ;; D-05: Background syntax-tree publish invalidates display-map-snapshot cache (eq? check)
  (let* ((scheme-lang (result-unwrap! (ts-load-language "scheme")))
         (buf (make-buffer "(define x 1)" #:name "d05.scm" #:language scheme-lang))
         (dm (make-display-map buf))
         (ds1 (display-map-snapshot dm)))
    (test-equal #f (buffer-snapshot-syntax-tree (display-snapshot-buffer-snapshot ds1)))
    (result-unwrap! (buffer-reparse-now! buf))
    (let ((ds2 (display-map-snapshot dm)))
      (test-assert "syntax publish produces new display-snapshot (D-05)" (not (eq? ds1 ds2)))
      (test-assert "new display-snapshot sees published syntax tree (D-05)"
        (ts-tree? (buffer-snapshot-syntax-tree (display-snapshot-buffer-snapshot ds2))))))

  ;; D-06 & B-02: Inward integer-fold biases, start<=end, cross-buffer anchor, control chars, dynamic blocks
  (let* ((buf (make-buffer "0123456789" #:name "d06.txt"))
         (other (make-buffer "other"))
         (dm (make-display-map buf)))
    ;; Inward biases: fold [3..7) -> insert at 3 stays visible before fold; insert at 7 stays visible after
    (display-map-fold! dm 3 7 #:placeholder "…")
    (buffer-insert! buf 3 "A")
    (buffer-insert! buf 8 "B") ; end was shifted to 8 by "A"
    (test-equal "inward integer fold keeps edge typing visible outside fold (D-06)"
      "012A…B789" (display-row-text (display-snapshot-row-at dm 0)))
    ;; Inverted start > end rejected
    (test-assert "inverted integer fold start > end raises assertion (D-06)"
      (raises-assertion? (lambda () (display-map-fold! dm 8 3))))
    ;; Cross-buffer anchors rejected (B-02)
    (let ((foreign-anc (buffer-anchor-at other 1 'left)))
      (test-assert "display-map-add-inlay! rejects cross-buffer anchor (B-02)"
        (raises-assertion? (lambda () (display-map-add-inlay! dm foreign-anc "x"))))
      (test-assert "display-map-fold! rejects cross-buffer anchor (B-02)"
        (raises-assertion? (lambda () (display-map-fold! dm foreign-anc 5))))
      (test-assert "display-map-add-block! rejects cross-buffer anchor (B-02)"
        (raises-assertion? (lambda () (display-map-add-block! dm foreign-anc 'above '("x"))))))
    ;; C0/C1/ANSI control chars rejected in virtual text (D-06)
    (let ((a0 (buffer-anchor-at buf 0 'left)))
      (test-assert "inlay rejects ESC ANSI sequence (D-06)"
        (raises-assertion? (lambda () (display-map-add-inlay! dm a0 "\x1b[31mred"))))
      (test-assert "fold placeholder rejects CR (D-06)"
        (raises-assertion? (lambda () (display-map-fold! dm 0 2 #:placeholder "a\rb"))))
      (test-assert "block line rejects C1 control U+0085 (D-06)"
        (raises-assertion? (lambda () (display-map-add-block! dm a0 'above (list (string #\x85))))))
      ;; Dynamic block returning non-list rejected at snapshot time (D-06)
      (let ((dm-bad (make-display-map buf)))
        (display-map-add-block! dm-bad a0 'above (lambda (_s) 42))
        (test-assert "dynamic block returning non-list raises assertion (D-06)"
          (raises-assertion? (lambda () (display-map-snapshot dm-bad))))))))

(finish-test-suite! "guixmacs-display-map")
