;;; guixmacs --- Milestone 1D 5-Stage DisplayMap Pipeline Test Suite
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (srfi srfi-11)
             (srfi srfi-64)
             (rnrs bytevectors)
             (ice-9 exceptions)
             (ice-9 ports)
             (ice-9 textual-ports)
             (guixmacs result)
             (guixmacs env)
             (guixmacs sumtree)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs buffer)
             (guixmacs display-map))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-display-map.scm"))
                "/test-support.scm"))

(define (utf8-char-boundary-bytes rope)
  "Return sorted list of all UAX #29 grapheme-cluster start byte offsets in ROPE
(including EOF), skipping standalone 0-width clusters other than newline/tab so
round-trip tests check every visible grapheme-cluster start (G4)."
  (let* ((s (rope->string rope))
         (len (string-length s))
         (bounds (string-grapheme-boundaries s)))
    (let loop ((rest bounds) (pos 0) (byte 0) (acc '()))
      (if (or (null? rest) (null? (cdr rest)))
          (reverse (cons byte acc))
          (let* ((b0 (car rest))
                 (b1 (cadr rest))
                 (cluster (substring s b0 b1))
                 (blen (bytevector-length (string->utf8 cluster)))
                 (ch0 (string-ref cluster 0))
                 (w (default-terminal-grapheme-width cluster))
                 (keep? (or (> w 0)
                            (char=? ch0 #\newline)
                            (char=? ch0 #\tab))))
            (loop (cdr rest) b1 (+ byte blen)
                  (if keep? (cons byte acc) acc)))))))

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

(test-group "h2-display-map-noop-cache"
  (let* ((buf (make-buffer "alpha\nbeta\ngamma" #:name "h2-noop.txt"))
         (dm (make-display-map buf))
         (ds0 (display-map-snapshot dm)))
    (buffer-insert! buf 0 "")
    (buffer-delete! buf 3 3)
    (buffer-replace! buf 5 5 (make-bytevector 0))
    (test-assert "H2 no-op buffer edits preserve cached <display-snapshot> eq?"
      (eq? (display-map-snapshot dm) ds0))))

;;; ============================================================================
;;; 9. Finding P2 — Cursor-Driven Projection, Fast-Path Parity & 10 MiB Gate
;;; ============================================================================

(test-group "p2-cursor-driven-projection"
  ;; Helper comparing two snapshots structurally (every row & segment field)
  (define (snapshots-structurally-equal? ds-a ds-b)
    (let ((rc-a (display-snapshot-row-count ds-a))
          (rc-b (display-snapshot-row-count ds-b)))
      (and (= rc-a rc-b)
           (= (display-snapshot-max-cols ds-a) (display-snapshot-max-cols ds-b))
           (let ((rows-a (display-snapshot-rows ds-a 0 rc-a))
                 (rows-b (display-snapshot-rows ds-b 0 rc-b)))
             (every (lambda (ra rb)
                      (and (= (display-row-index ra) (display-row-index rb))
                           (eq? (display-row-kind ra) (display-row-kind rb))
                           (= (display-row-buffer-row ra) (display-row-buffer-row rb))
                           (= (display-row-buffer-start-byte ra) (display-row-buffer-start-byte rb))
                           (= (display-row-buffer-end-byte ra) (display-row-buffer-end-byte rb))
                           (= (display-row-display-cols ra) (display-row-display-cols rb))
                           (string=? (display-row-text ra) (display-row-text rb))
                           (let ((sa (display-row-segments ra))
                                 (sb (display-row-segments rb)))
                             (and (= (length sa) (length sb))
                                  (every (lambda (x y)
                                           (and (eq? (display-segment-kind x) (display-segment-kind y))
                                                (string=? (display-segment-text x) (display-segment-text y))
                                                (= (display-segment-buffer-start-byte x)
                                                   (display-segment-buffer-start-byte y))
                                                (= (display-segment-buffer-end-byte x)
                                                   (display-segment-buffer-end-byte y))
                                                (= (display-segment-display-start-col x)
                                                   (display-segment-display-start-col y))
                                                (= (display-segment-display-end-col x)
                                                   (display-segment-display-end-col y))))
                                         sa sb)))))
                    rows-a rows-b)))))

  ;; 1. Undecorated & decorated fast-path parity vs wrapped non-eq? default-measure-line-fn
  ;;    oracle covering empty lines, UTF-8, combining mark at wrap edge, tabs,
  ;;    cur-col == wrap-width before tab, mid-tab wrapping, chunk-seam line,
  ;;    inlays/folds at exact line-end, and multi-line fold with 'above/'below blocks.
  (let* ((lines-list
          (append
           (list ""
                 "\t"
                 "\t\t"
                 "a\r\tb"
                 "abcde\tX" ; cur-col == wrap-width (5) before tab + mid-tab wrap
                 "abcdefghijklmne\u0301Z" ; combining acute right at col 16 (wrap-width=16)
                 "λ€漢字🦀\tend"
                 "plain-line-before-seam"
                 (make-string 1100 #\x) ; crosses 1024-byte chunk boundary
                 "fold-start[INNER"
                 "fold-middle-line"
                 "END]fold-tail"
                 "inlay-at-eol"
                 "trailing-empty-next")
           (map (lambda (i) (format #f "row-~2,'0d\tλ=~a\t漢字" i i)) (iota 40))))
         (text (string-join lines-list "\n"))
         (buf (make-buffer text #:name "p2-parity.txt"))
         (r (buffer-snapshot-rope (buffer-snapshot buf)))
         (eol-row12 (let-values (((_s e) (rope-line-byte-range r 12))) e))
         (fs (let-values (((s _e) (rope-line-byte-range r 9))) (+ s 10)))
         (fe (let-values (((s _e) (rope-line-byte-range r 11))) (+ s 4)))
         (setup-dmap (lambda (dm)
                       (display-map-add-inlay! dm (buffer-anchor-at buf eol-row12 'right)
                                               " :EOL" #:side 'after)
                       (display-map-add-block! dm (buffer-anchor-at buf fs 'left)
                                               'below '("BELOW-START"))
                       (display-map-add-block! dm (buffer-anchor-at buf fe 'right)
                                               'above '("ABOVE-END"))
                       (display-map-fold! dm fs fe #:placeholder "⋯")
                       dm))
         (oracle-fn (lambda (t sc mw) (default-measure-line-fn t sc mw))))
    (for-each
     (lambda (ww)
       ;; Undecorated path (project-undecorated-rope-fast)
       (let* ((dm-u-fast (make-display-map buf #:tab-width 4 #:wrap-width ww))
              (dm-u-oracle (make-display-map buf #:tab-width 4 #:wrap-width ww
                                             #:measure-line-fn oracle-fn))
              (ds-u-fast (display-map-snapshot dm-u-fast))
              (ds-u-oracle (display-map-snapshot dm-u-oracle)))
         (test-assert (format #f "P2 undecorated fast-path parity (wrap-width=~a)" ww)
           (snapshots-structurally-equal? ds-u-fast ds-u-oracle))
         (test-assert (format #f "P2 undecorated fast-path SumTree invariants (wrap-width=~a)" ww)
           (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-u-fast)))
         (assert-roundtrip-all-bytes! ds-u-fast '()))
       ;; Decorated path (project-row-range + try-project-single-chunk-line!)
       (let* ((dm-fast (setup-dmap (make-display-map buf #:tab-width 4 #:wrap-width ww)))
              (dm-oracle (setup-dmap (make-display-map buf #:tab-width 4 #:wrap-width ww
                                                       #:measure-line-fn oracle-fn)))
              (ds-fast (display-map-snapshot dm-fast))
              (ds-oracle (display-map-snapshot dm-oracle)))
         (test-assert (format #f "P2 decorated fast-path parity (wrap-width=~a)" ww)
           (snapshots-structurally-equal? ds-fast ds-oracle))
         (test-assert (format #f "P2 decorated fast-path SumTree invariants (wrap-width=~a)" ww)
           (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-fast)))
         (assert-roundtrip-all-bytes! ds-fast (list (cons fs fe)))))
     '(#f 16 5 1)))

  ;; 2. Raw-byte multi-chunk seam parity: cursor-streamed display-snapshot-rows vs row-at
  (let* ((raw-bv (bv-concat (make-bytevector 1018 97)
                            #vu8(#xE2 #x82 #xFF 9 #x80 0) ; straddles 1024B seam
                            (string->utf8 "tail\n")
                            #vu8(#xC3)
                            (string->utf8 "λ\t🦀\n")
                            (make-bytevector 600 98)))
         (buf (make-buffer raw-bv #:name "p2-raw.bin"))
         (dm (make-display-map buf #:tab-width 4 #:wrap-width 20)))
    (display-map-add-inlay! dm (buffer-anchor-at buf 1024 'right) "!" #:side 'before)
    (let* ((ds (display-map-snapshot dm))
           (rc (display-snapshot-row-count ds))
           (vp (display-snapshot-rows ds 0 rc))
           (ok-rows #t)
           (rope (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds)))
           (total (rope-byte-length rope)))
      (do ((i 0 (+ i 1))) ((>= i rc))
        (let ((r1 (list-ref vp i))
              (r2 (display-snapshot-row-at ds i)))
          (unless (and (string=? (display-row-text r1) (display-row-text r2))
                       (= (display-row-buffer-start-byte r1) (display-row-buffer-start-byte r2))
                       (= (display-row-buffer-end-byte r1) (display-row-buffer-end-byte r2))
                       (= (display-row-display-cols r1) (display-row-display-cols r2)))
            (set! ok-rows #f))))
      (test-assert "P2 raw-byte cursor-streamed rows match row-at" ok-rows)
      ;; Skip 0-width NUL byte (matches utf8-char-boundary-bytes) since it shares
      ;; display column with the following byte/inlay.
      (let loop ((b 0) (bad 0))
        (if (> b total)
            (test-equal "P2 raw-byte multi-chunk exact round-trip" 0 bad)
            (if (or (= b total)
                    (and (rope-valid-char-boundary? rope b)
                         (not (= (rope-byte-ref rope b) 0))))
                (let* ((dpt (buffer-byte->display-point ds b))
                       (back (display-point->buffer-byte ds dpt)))
                  (loop (+ b 1) (if (= back b) bad (+ bad 1))))
                (loop (+ b 1) bad))))))

  ;; 3. 10 MiB (265,463-line) tabbed + UTF-8 full projection & viewport gate
  (let* ((line (string->utf8 "(define (fib n)\t; λ comment\n  (if (< n 2) n (+ (fib (- n 1)) (fib (- n 2)))))\n"))
         (llen (bytevector-length line))
         (sz (* 10 1024 1024))
         (bv (make-bytevector sz 0)))
    (let lp ((o 0))
      (when (< o sz)
        (let ((k (min llen (- sz o))))
          (bytevector-copy! line 0 bv o k)
          (lp (+ o k)))))
    (let* ((buf (make-buffer bv #:name "p2-bench.scm"))
           (dm-tab (make-display-map buf #:tab-width 8))
           (_ (gc))
           (t0 (monotonic-ns))
           (ds-tab (display-map-snapshot dm-tab))
           (t1 (monotonic-ns))
           (dm-wrap (make-display-map buf #:tab-width 8 #:wrap-width 40))
           (_ (gc))
           (t2 (monotonic-ns))
           (ds-wrap (display-map-snapshot dm-wrap))
           (t3 (monotonic-ns))
           (dm-dec (make-display-map buf #:tab-width 8 #:wrap-width 40))
           (_ (display-map-add-inlay! dm-dec (buffer-anchor-at buf 0 'right) ";; " #:side 'before))
           (_ (gc))
           (td0 (monotonic-ns))
           (ds-dec (display-map-snapshot dm-dec))
           (td1 (monotonic-ns))
           (mid-row (quotient (display-snapshot-row-count ds-wrap) 2))
           (mid-buf-row (quotient (rope-line-count
                                   (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds-wrap)))
                                  2))
           (mid-byte (let-values (((s _e) (rope-line-byte-range
                                           (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds-wrap))
                                           mid-buf-row)))
                       s))
           (t4 (monotonic-ns))
           (_ (buffer-replace! buf mid-byte (+ mid-byte 1) "Z"))
           (ds-inc (display-map-snapshot dm-wrap))
           (vp (display-snapshot-rows ds-inc mid-row 60))
           (t5 (monotonic-ns))
           (tab-ms (/ (- t1 t0) 1e6))
           (wrap-ms (/ (- t3 t2) 1e6))
           (dec-ms (/ (- td1 td0) 1e6))
           (inc-ms (/ (- t5 t4) 1e6)))
      (format #t "  [P2 bench] 10 MiB (~a buf lines): tab-only=~,1f ms, tab+wrap(40)=~,1f ms (drows=~a), dec+wrap(40)=~,1f ms, edit+snap+60vp=~,3f ms (gate < 500/< 2 ms)~%"
              (rope-line-count (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds-tab)))
              tab-ms wrap-ms (display-snapshot-row-count ds-wrap) dec-ms inc-ms)
      (test-equal "P2 10 MiB viewport length exact" 60 (length vp))
      (test-assert "P2 10 MiB tab-only snapshot SumTree invariants"
        (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-tab)))
      (test-assert "P2 10 MiB tab+wrap snapshot SumTree invariants"
        (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-inc)))
      (test-assert "P2 10 MiB decorated tab+wrap snapshot SumTree invariants"
        (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-dec)))
      (test-assert (format #f "P2 10 MiB tab-only full projection (~,1f ms < 500 ms)" tab-ms)
        (< tab-ms 500.0))
      (test-assert (format #f "P2 10 MiB tab+wrap(40) full projection (~,1f ms < 500 ms)" wrap-ms)
        (< wrap-ms 500.0))
      (test-assert (format #f "P2 10 MiB incremental edit+snapshot+60-row viewport (~,3f ms < 2.0 ms)" inc-ms)
        (< inc-ms 2.0)))))

;;; ============================================================================
;;; 10. Finding P3 — Locus-Keyed <sumtree-map> Decorations & 6,500-Deco 120 Hz Gate
;;; ============================================================================

(define (rows-structurally-equal? rows-a rows-b)
  (and (= (length rows-a) (length rows-b))
       (every (lambda (ra rb)
                (and (= (display-row-index ra) (display-row-index rb))
                     (eq? (display-row-kind ra) (display-row-kind rb))
                     (= (display-row-buffer-row ra) (display-row-buffer-row rb))
                     (= (display-row-buffer-start-byte ra) (display-row-buffer-start-byte rb))
                     (= (display-row-buffer-end-byte ra) (display-row-buffer-end-byte rb))
                     (= (display-row-display-cols ra) (display-row-display-cols rb))
                     (string=? (display-row-text ra) (display-row-text rb))
                     (let ((sa (display-row-segments ra))
                           (sb (display-row-segments rb)))
                       (and (= (length sa) (length sb))
                            (every (lambda (x y)
                                     (and (eq? (display-segment-kind x) (display-segment-kind y))
                                          (string=? (display-segment-text x) (display-segment-text y))
                                          (= (display-segment-buffer-start-byte x)
                                             (display-segment-buffer-start-byte y))
                                          (= (display-segment-buffer-end-byte x)
                                             (display-segment-buffer-end-byte y))
                                          (= (display-segment-display-start-col x)
                                             (display-segment-display-start-col y))
                                          (= (display-segment-display-end-col x)
                                             (display-segment-display-end-col y))))
                                   sa sb)))))
              rows-a rows-b)))

(define (full-snapshots-equal? ds-a ds-b)
  (let ((rc-a (display-snapshot-row-count ds-a))
        (rc-b (display-snapshot-row-count ds-b)))
    (and (= rc-a rc-b)
         (= (display-snapshot-max-cols ds-a) (display-snapshot-max-cols ds-b))
         (rows-structurally-equal? (display-snapshot-rows ds-a 0 rc-a)
                                   (display-snapshot-rows ds-b 0 rc-b)))))

(test-group "p3-locus-decoration-maps"
  (define (anchor-locus=? a b)
    (and (not (anchor-locus<? a b)) (not (anchor-locus<? b a))))

  ;; 1. Map accessors, counts, invariants, insertion-order lists & no-op absent removals
  (let* ((buf (make-buffer "alpha\nbeta\ngamma\ndelta" #:name "p3-basic.txt"))
         (dm (make-display-map buf))
         (i1 (display-map-add-inlay! dm (buffer-anchor-at buf 10 'right) ":b"))
         (i2 (display-map-add-inlay! dm (buffer-anchor-at buf 0 'left) ":a"))
         (f1 (display-map-fold! dm 6 16 #:placeholder "<F>"))
         (b1 (display-map-add-block! dm (buffer-anchor-at buf 12 'right) 'below '("BL")))
         (b2 (display-map-add-block! dm (buffer-anchor-at buf 0 'left) 'above
                                     (lambda (s) (list (format #f "V~a" (buffer-snapshot-version s))))))
         (ds0 (display-map-snapshot dm)))
    (test-equal "P3 inlay/fold/block O(1) counts"
                '(2 1 2)
                (list (display-map-inlay-count dm)
                      (display-map-fold-count dm)
                      (display-map-block-count dm)))
    (test-assert "P3 decoration maps are invariant-valid <sumtree-map>s (fold-map augmented)"
      (and (sumtree-map? (display-map-inlay-map dm))
           (sumtree-map? (display-map-fold-map dm))
           (sumtree-map-augmented? (display-map-fold-map dm))
           (sumtree-map? (display-map-block-map dm))
           (sumtree-map-check-invariants! (display-map-inlay-map dm))
           (sumtree-map-check-invariants! (display-map-fold-map dm) #:aug=? anchor-locus=?)
           (sumtree-map-check-invariants! (display-map-block-map dm))))
    (test-equal "P3 display-map-inlays preserves insertion ID order"
                (list i1 i2) (map inlay-id (display-map-inlays dm)))
    (test-equal "P3 display-map-folds preserves insertion ID order"
                (list f1) (map fold-range-id (display-map-folds dm)))
    (test-equal "P3 display-map-blocks preserves insertion ID order"
                (list b1 b2) (map block-decoration-id (display-map-blocks dm)))
    ;; Absent or non-integer ID removal returns #f and does not bump config-epoch
    (test-assert "P3 absent/non-int removals return #f"
      (and (not (display-map-remove-inlay! dm 999999))
           (not (display-map-remove-inlay! dm 'bad))
           (not (display-map-unfold! dm 999999))
           (not (display-map-unfold! dm #f))
           (not (display-map-remove-block! dm -1))
           (not (display-map-remove-block! dm "nope"))))
    (test-assert "P3 absent removal preserves cached snapshot eq?"
      (eq? (display-map-snapshot dm) ds0)))

  ;; 2. Co-located 'left & 'right anchors: inlay ('before < 'after, id <),
  ;;    equal-start folds (end >, id <), and multi-column same-row blocks (id <)
  (let* ((buf (make-buffer "0123456789abcdef\nsecond-line" #:name "p3-ties.txt"))
         (dm-inl (make-display-map buf))
         (a-left (buffer-anchor-at buf 5 'left))
         (a-right (buffer-anchor-at buf 5 'right)))
    (test-assert "P3 a-left < a-right in anchor-locus<? while resolving to same byte 5"
      (and (anchor-locus<? a-left a-right)
           (= (snapshot-resolve-anchor buf a-left) 5)
           (= (snapshot-resolve-anchor buf a-right) 5)))
    ;; Adversarial insertion order across opposite-bias anchors at byte 5
    (display-map-add-inlay! dm-inl a-left "A1" #:side 'after)
    (display-map-add-inlay! dm-inl a-right "B1" #:side 'before)
    (display-map-add-inlay! dm-inl a-left "B2" #:side 'before)
    (display-map-add-inlay! dm-inl a-right "A2" #:side 'after)
    (test-equal "P3 co-located inlays respect 'before < 'after and id order across biases"
                "01234B1B2A1A256789abcdef"
                (display-row-text (display-snapshot-row-at dm-inl 0)))
    ;; Multi-column same-row blocks render in exact insertion (id) order
    (display-map-add-block! dm-inl (buffer-anchor-at buf 12 'right) 'above '("BLK-1"))
    (display-map-add-block! dm-inl (buffer-anchor-at buf 1 'left) 'above '("BLK-2"))
    (display-map-add-block! dm-inl (buffer-anchor-at buf 8 'right) 'above '("BLK-3"))
    (test-equal "P3 co-row blocks at distinct columns preserve insertion order"
                '("BLK-1" "BLK-2" "BLK-3")
                (map display-row-text (display-snapshot-rows dm-inl 0 3)))
    ;; Equal-start folds across opposite biases pick widest end, then earliest id
    (let ((dm-fld (make-display-map buf))
          (e10 (buffer-anchor-at buf 10 'left))
          (e14 (buffer-anchor-at buf 14 'left)))
      (display-map-fold! dm-fld a-right e10 #:placeholder "<SHORT>")
      (display-map-fold! dm-fld a-left e14 #:placeholder "<WIDE-1>")
      (display-map-fold! dm-fld a-right e14 #:placeholder "<WIDE-2>")
      (test-equal "P3 equal-start folds pick widest end & earliest id across biases"
                  "01234<WIDE-1>ef"
                  (display-row-text (display-snapshot-row-at dm-fld 0)))))

  ;; 3. Transitively chained overlapping multi-line folds + dynamic block under incremental edit & undo
  (let* ((lines (map (lambda (i) (format #f "row-~2,'0d: abcdefghij" i)) (iota 20)))
         (buf (make-buffer (string-join lines "\n") #:name "p3-chain.txt"))
         (r0 (buffer-snapshot-rope (buffer-snapshot buf)))
         (row-off (lambda (r c) (+ (rope-point->byte r0 r 0) c)))
         (fa-s (buffer-anchor-at buf (row-off 2 4) 'right))
         (fa-e (buffer-anchor-at buf (row-off 6 6) 'left))
         (fb-s (buffer-anchor-at buf (row-off 5 2) 'right))
         (fb-e (buffer-anchor-at buf (row-off 10 6) 'left))
         (fc-s (buffer-anchor-at buf (row-off 9 2) 'right))
         (fc-e (buffer-anchor-at buf (row-off 14 6) 'left))
         (inl-anc (buffer-anchor-at buf (row-off 14 10) 'right))
         (blk-anc (buffer-anchor-at buf (row-off 14 12) 'right))
         (dyn-anc (buffer-anchor-at buf (row-off 18 0) 'left))
         (build-dm (lambda ()
                     (let ((d (make-display-map buf #:tab-width 4 #:wrap-width 28)))
                       (display-map-fold! d fa-s fa-e #:placeholder "<CHAIN-OUTER>")
                       (display-map-fold! d fb-s fb-e #:placeholder "<CHAIN-MID>")
                       (display-map-fold! d fc-s fc-e #:placeholder "<CHAIN-TAIL>")
                       (display-map-add-inlay! d inl-anc ":TAIL" #:side 'after)
                       (display-map-add-block! d blk-anc 'above '("ABV-14"))
                       (display-map-add-block! d dyn-anc 'below
                                               (lambda (s)
                                                 (list (format #f "DYN-v~a"
                                                               (buffer-snapshot-version s)))))
                       d)))
         (dm (build-dm))
         (_ds0 (display-map-snapshot dm)))
    ;; Edit on row 12 (intersects ONLY Fold C directly, must transitively expand through B to A!)
    (let ((edit-b (rope-point->byte (buffer-snapshot-rope (buffer-snapshot buf)) 12 4)))
      (buffer-replace! buf edit-b (+ edit-b 3) "XYZ\nNEWLINE"))
    (let* ((ds-inc (display-map-snapshot dm))
           (ds-oracle (display-map-snapshot (build-dm))))
      (test-assert "P3 chained multi-line fold edit incremental == full oracle"
        (full-snapshots-equal? ds-inc ds-oracle))
      (test-assert "P3 chained fold edit preserves <CHAIN-OUTER> & updates dynamic block"
        (let ((texts (map display-row-text
                          (display-snapshot-rows ds-inc 0 (display-snapshot-row-count ds-inc)))))
          (and (any (lambda (t) (string-contains t "<CHAIN-OUTER>")) texts)
               (any (lambda (t) (string=? t "DYN-v1")) texts)))))
    ;; Delete collapsing Fold C end + undo un-collapsing, checking oracle parity at each step
    (let* ((cur-r (buffer-snapshot-rope (buffer-snapshot buf)))
           (del-s (rope-point->byte cur-r 14 0))
           (del-e (min (rope-byte-length cur-r) (+ del-s 15))))
      (buffer-delete! buf del-s del-e))
    (test-assert "P3 delete across chained fold tail matches full oracle"
      (full-snapshots-equal? (display-map-snapshot dm) (display-map-snapshot (build-dm))))
    (buffer-undo! buf)
    (test-assert "P3 undo un-collapse across chained fold matches full oracle"
      (full-snapshots-equal? (display-map-snapshot dm) (display-map-snapshot (build-dm)))))

  ;; 4. 6,500-decoration scaling & 120 Hz incremental keystroke gate (5000 inl + 1000 fld + 500 blk)
  (let* ((n-lines 20000)
         (src (let lp ((i 0) (acc '()))
                (if (>= i n-lines)
                    (string-join (reverse acc) "\n")
                    (lp (+ i 1)
                        (cons (format #f "line-~5,'0d: (+ x y) ; comment text" i) acc)))))
         (buf (make-buffer src #:name "p3-6500-decos.scm" #:max-undo-entries 64))
         (snap0 (buffer-snapshot buf))
         (r0 (buffer-snapshot-rope snap0))
         (dm (make-display-map buf #:tab-width 4))
         ;; Precompute line starts in O(N) via rope-line-cursor
         (line-starts (let ((v (make-vector n-lines 0))
                            (lc (make-rope-line-cursor r0 0)))
                        (do ((i 0 (+ i 1))) ((>= i n-lines) v)
                          (let-values (((s _e) (rope-line-cursor-next! lc)))
                            (vector-set! v i s)))))
         (inlay-ids '())
         (fold-ids '())
         (block-ids '())
         (t-pop0 (monotonic-ns)))
    ;; Populate 5,000 inlays (every 4th line)
    (do ((i 0 (+ i 4))) ((>= i n-lines))
      (let* ((b (+ (vector-ref line-starts i) 10))
             (anc (buffer-anchor-at snap0 b 'right))
             (id (display-map-add-inlay! dm anc ":i32" #:side 'after)))
        (when (< (length inlay-ids) 300)
          (set! inlay-ids (cons id inlay-ids)))))
    ;; Populate 1,000 folds (every 20th line, spanning 2 lines, avoiding edited line 10003)
    (do ((i 0 (+ i 20))) ((>= i n-lines))
      (let* ((s (+ (vector-ref line-starts i) 12))
             (e (+ (vector-ref line-starts (min (- n-lines 1) (+ i 1))) 18))
             (id (display-map-fold! dm s e #:placeholder "⋯")))
        (when (< (length fold-ids) 100)
          (set! fold-ids (cons id fold-ids)))))
    ;; Populate 500 static blocks (every 40th line)
    (do ((i 0 (+ i 40))) ((>= i n-lines))
      (let* ((b (vector-ref line-starts i))
             (anc (buffer-anchor-at snap0 b 'left))
             (id (display-map-add-block! dm anc 'above '(";; lens"))))
        (when (< (length block-ids) 100)
          (set! block-ids (cons id block-ids)))))
    (let* ((t-pop1 (monotonic-ns))
           (t-del0 (monotonic-ns)))
      (for-each (lambda (id) (display-map-remove-inlay! dm id)) inlay-ids)
      (for-each (lambda (id) (display-map-unfold! dm id)) fold-ids)
      (for-each (lambda (id) (display-map-remove-block! dm id)) block-ids)
      (let* ((t-del1 (monotonic-ns))
             (ds0 (display-map-snapshot dm))
             (mid-line 10003)
             (mid-byte (+ (vector-ref line-starts mid-line) 5))
             (mid-dpt (buffer-byte->display-point ds0 mid-byte))
             (mid-drow (max 0 (- (display-point-row mid-dpt) 10)))
             (samples '())
             (last-ds #f))
        (test-equal "P3 counts after 6500 adds & 500 ID removals"
                    '(4700 900 400)
                    (list (display-map-inlay-count dm)
                          (display-map-fold-count dm)
                          (display-map-block-count dm)))
        (test-assert "P3 6,000-deco map invariants clean"
          (and (sumtree-map-check-invariants! (display-map-inlay-map dm))
               (sumtree-map-check-invariants! (display-map-fold-map dm) #:aug=? anchor-locus=?)
               (sumtree-map-check-invariants! (display-map-block-map dm))))
        ;; Warm up 2 edits, then measure 25 incremental keystrokes + snapshot + 60-row viewport
        (do ((w 0 (+ w 1))) ((>= w 2))
          (buffer-replace! buf mid-byte (+ mid-byte 1) (if (even? w) "X" "0"))
          (let ((ds (display-map-snapshot dm)))
            (display-snapshot-rows ds mid-drow 60)))
        (do ((k 0 (+ k 1))) ((>= k 25))
          (let* ((ch (if (even? k) "A" "B"))
                 (t0 (monotonic-ns))
                 (_ (buffer-replace! buf mid-byte (+ mid-byte 1) ch))
                 (ds (display-map-snapshot dm))
                 (vp (display-snapshot-rows ds mid-drow 60))
                 (dt (- (monotonic-ns) t0)))
            (set! samples (cons dt samples))
            (set! last-ds ds)
            (when (= k 24)
              (test-equal "P3 6,000-deco viewport length" 60 (length vp)))))
        (let* ((sorted (sort samples <))
               (med-ms (/ (list-ref sorted (quotient (length sorted) 2)) 1e6))
               (pop-ms (/ (- t-pop1 t-pop0) 1e6))
               (del-ms (/ (- t-del1 t-del0) 1e6)))
          (format #t "  [P3 bench] 20k lines + 6,000 active decos (4700 inl / 900 fld / 400 blk): pop=~,1f ms, del500=~,2f ms, edit+snap+60vp median=~,3f ms (gate < 2.0 ms)~%"
                  pop-ms del-ms med-ms)
          (test-assert (format #f "P3 6,000-deco incremental edit+snap+60vp (~,3f ms < 2.0 ms)" med-ms)
            (< med-ms 2.0))
          (test-assert "P3 6,000-deco post-edit SumTree invariants clean"
            (sumtree-check-invariants! (display-snapshot-rows-sumtree last-ds)))
          ;; Full-projection oracle parity check on 120-row window around mid-drow
          (let ((dm-oracle (make-display-map buf #:tab-width 4)))
            (for-each (lambda (inl)
                        (display-map-add-inlay! dm-oracle (inlay-anchor inl) (inlay-text inl)
                                                #:side (inlay-side inl) #:kind (inlay-kind inl)))
                      (display-map-inlays dm))
            (for-each (lambda (fr)
                        (display-map-fold! dm-oracle (fold-range-start-anchor fr)
                                           (fold-range-end-anchor fr)
                                           #:placeholder (fold-range-placeholder fr)))
                      (display-map-folds dm))
            (for-each (lambda (blk)
                        (display-map-add-block! dm-oracle (block-decoration-anchor blk)
                                                (block-decoration-placement blk)
                                                (block-decoration-render-lines blk)))
                      (display-map-blocks dm))
            (let ((ds-oracle (display-map-snapshot dm-oracle)))
              (test-equal "P3 6,000-deco total row count matches full oracle"
                          (display-snapshot-row-count ds-oracle)
                          (display-snapshot-row-count last-ds))
              (test-equal "P3 6,000-deco max-cols matches full oracle"
                          (display-snapshot-max-cols ds-oracle)
                          (display-snapshot-max-cols last-ds))
              (test-assert "P3 6,000-deco 120-row window around edit matches full oracle bit-for-bit"
                (rows-structurally-equal?
                 (display-snapshot-rows last-ds mid-drow 120)
                 (display-snapshot-rows ds-oracle mid-drow 120))))))))))

;;; ============================================================================
;;; 10b. Findings G3, G4 & G5 — Word Wrap, UAX #29 Graphemes & Continuation Indent
;;; ============================================================================

(test-group "g4-uax29-graphemes-and-widths"
  ;; 1. ZWJ family emoji: width 2, never split, right-half click maps to cluster start
  (let* ((fam "👨\u200D👩\u200D👧") ; 18 UTF-8 bytes, 5 chars, 2 display cols
         (fam-bytes (bytevector-length (string->utf8 fam)))
         (buf (make-buffer (string-append fam "a" fam "b") #:name "g4-zwj.txt"))
         (dm3 (make-display-map buf #:wrap-width 3))
         (ds3 (display-map-snapshot dm3))
         (dm1 (make-display-map buf #:wrap-width 1))
         (ds1 (display-map-snapshot dm1)))
    (test-equal "G4 ZWJ family grapheme width is 2" 2 (default-terminal-grapheme-width fam))
    (test-equal "G4 ZWJ family is a single grapheme cluster" '(0 5) (string-grapheme-boundaries fam))
    ;; Row 0: fam (2) + "a" (1) = 3 <= 3; next fam (2) overflows -> Row 1: fam (2) + "b" (1) = 3 <= 3
    (test-equal "G4 ZWJ family wraps intact at wrap-width=3"
                (list (string-append fam "a") (string-append fam "b"))
                (map display-row-text (display-snapshot-rows ds3 0 10)))
    (test-equal "G4 click col 0 inside ZWJ returns byte 0" 0
                (display-point->buffer-byte ds3 (make-display-point 0 0)))
    (test-equal "G4 click col 1 (right half) inside ZWJ returns byte 0" 0
                (display-point->buffer-byte ds3 (make-display-point 0 1)))
    (test-equal "G4 click col 2 returns byte after full 18-byte ZWJ cluster" fam-bytes
                (display-point->buffer-byte ds3 (make-display-point 0 2)))
    (test-equal "G4 ZWJ family anti-stalls intact at wrap-width=1"
                (list fam "a" fam "b")
                (map display-row-text (display-snapshot-rows ds1 0 10)))
    (assert-roundtrip-all-bytes! ds3 '())
    (assert-roundtrip-all-bytes! ds1 '()))

  ;; 2. Regional-indicator flag pairs (🇺🇸🇯🇵): 2+2, never split into half-flags
  (let* ((buf (make-buffer "🇺🇸🇯🇵" #:name "g4-flags.txt"))
         (dm (make-display-map buf #:wrap-width 3))
         (ds (display-map-snapshot dm)))
    (test-equal "G4 double flags width is 4" 4 (default-terminal-grapheme-width "🇺🇸🇯🇵"))
    (test-equal "G4 double flags split only between pairs"
                '("🇺🇸" "🇯🇵")
                (map display-row-text (display-snapshot-rows ds 0 10)))
    (assert-roundtrip-all-bytes! ds '()))

  ;; 3. Skin tone, VS16/VS15, Hangul conjoining jamo & Indic GB9c conjuncts
  (let* ((skin "👋🏻")
         (heart-vs16 "\u2764\uFE0F")
         (heart-vs15 "\u2764\uFE0E")
         (hangul "\u1100\u1161\u11A8") ; 각
         (conj "\u0915\u094D\u0937")   ; क्ष
         (buf-c (make-buffer (string-append "a" conj "b") #:name "g4-indic.txt"))
         (dm-c (make-display-map buf-c #:wrap-width 2))
         (ds-c (display-map-snapshot dm-c)))
    (test-equal "G4 skin-tone emoji width 2, 1 cluster"
                '(2 (0 2))
                (list (default-terminal-grapheme-width skin)
                      (string-grapheme-boundaries skin)))
    (test-equal "G4 VS16 emoji width 2, VS15 text width 1"
                '(2 1)
                (list (default-terminal-grapheme-width heart-vs16)
                      (default-terminal-grapheme-width heart-vs15)))
    (test-equal "G4 Hangul L+V+T width 2, 1 cluster"
                '(2 (0 3))
                (list (default-terminal-grapheme-width hangul)
                      (string-grapheme-boundaries hangul)))
    (test-equal "G4 Indic GB9c conjunct क्ष stays intact across wrap"
                (list "a" conj "b")
                (map display-row-text (display-snapshot-rows ds-c 0 10)))
    (assert-roundtrip-all-bytes! ds-c '()))

  ;; 4. Hebrew, Arabic, Devanagari combining marks & format chars
  (let* ((heb "שָׁלוֹם")
         (arb "مَرْحَبًا")
         (dev "नमस्ते")
         (buf (make-buffer (string-append heb " " arb " " dev "\u00ADa\u2060b\uFEFFc")
                           #:name "g4-scripts.txt"))
         (dm (make-display-map buf #:wrap-width 8))
         (ds (display-map-snapshot dm)))
    (test-equal "G4 Hebrew niqqud width is 4 base letters" 4 (default-terminal-grapheme-width heb))
    (test-equal "G4 Arabic tashkeel width is 5 base letters" 5 (default-terminal-grapheme-width arb))
    (test-assert "G4 Devanagari combining marks measure smaller than codepoint count"
      (< (default-terminal-grapheme-width dev) (string-length dev)))
    (assert-roundtrip-all-bytes! ds '()))

  ;; 5. 1024-byte chunk-seam-straddling ZWJ emoji parity (fast path vs tab-and-wrap-line)
  (let* ((fam "👨\u200D👩\u200D👧")
         (src (string-append (make-string 1018 #\x) " " fam " tail"))
         (buf (make-buffer src #:name "g4-seam.txt"))
         (oracle-fn (lambda (t sc mw) (default-measure-line-fn t sc mw)))
         (dm-fast (make-display-map buf #:wrap-width 30))
         (dm-ora (make-display-map buf #:wrap-width 30 #:measure-line-fn oracle-fn)))
    (test-assert "G4 chunk-seam ZWJ fast-path matches tab-and-wrap-line oracle"
      (full-snapshots-equal? (display-map-snapshot dm-fast) (display-map-snapshot dm-ora)))
    (assert-roundtrip-all-bytes! (display-map-snapshot dm-fast) '())))

(test-group "g3-word-and-break-opportunity-wrapping"
  ;; 1. Default word-wrap after space and hyphen
  (let* ((buf1 (make-buffer "alpha-beta gamma" #:name "g3-basic.txt"))
         (dm1 (make-display-map buf1 #:wrap-width 11))
         (ds1 (display-map-snapshot dm1))
         (buf2 (make-buffer "long-hyphenated-identifier" #:name "g3-hyph.txt"))
         (dm2 (make-display-map buf2 #:wrap-width 12))
         (ds2 (display-map-snapshot dm2)))
    (test-equal "G3 word wrap breaks after space"
                '("alpha-beta " "gamma")
                (map display-row-text (display-snapshot-rows ds1 0 10)))
    (test-equal "G3 word wrap breaks after hyphen"
                '("long-" "hyphenated-" "identifier")
                (map display-row-text (display-snapshot-rows ds2 0 10)))
    (assert-roundtrip-all-bytes! ds1 '())
    (assert-roundtrip-all-bytes! ds2 '()))

  ;; 2. Non-breaking space (U+00A0) and Word Joiner (U+2060) stay intact
  (let* ((buf (make-buffer "hi foo\u00A0bar" #:name "g3-nbsp.txt"))
         (dm (make-display-map buf #:wrap-width 8))
         (ds (display-map-snapshot dm)))
    (test-equal "G3 NBSP does not create a break opportunity"
                '("hi " "foo\u00A0bar")
                (map display-row-text (display-snapshot-rows ds 0 10))))

  ;; 3. Leading whitespace does NOT create a blank Row 0 before an oversized word
  (let* ((buf (make-buffer "    supercalifragilistic" #:name "g3-leadws.txt"))
         (dm (make-display-map buf #:wrap-width 12))
         (ds (display-map-snapshot dm)))
    (test-equal "G3+G5 no blank Row 0 before oversized word + continuation indent"
                '("    supercal" "    ifragili" "    stic")
                (map display-row-text (display-snapshot-rows ds 0 10)))
    (assert-roundtrip-all-bytes! ds '()))

  ;; 4. Cross-token preferred break before overflowing inlay
  (let* ((buf (make-buffer "foo bar" #:name "g3-cross.txt"))
         (dm (make-display-map buf #:wrap-width 10)))
    (display-map-add-inlay! dm (buffer-anchor-at buf 4 'right) ":LongType" #:side 'before)
    (let ((ds (display-map-snapshot dm)))
      (test-equal "G3 cross-token preferred break wraps before overflowing inlay"
                  '("foo " ":LongTypeb" "ar")
                  (map display-row-text (display-snapshot-rows ds 0 10)))
      (assert-roundtrip-all-bytes! ds '())))

  ;; 5. Disabling word-wrap (#f) reverts to pure grapheme wrap + no-op setter eq?
  (let* ((buf (make-buffer "alpha beta gamma" #:name "g3-off.txt"))
         (dm (make-display-map buf #:wrap-width 10))
         (ds-word (display-map-snapshot dm)))
    (display-map-set-break-opportunities-fn! dm default-break-opportunities-fn)
    (test-assert "G3 no-op break-fn setter preserves cached snapshot eq?"
      (eq? ds-word (display-map-snapshot dm)))
    (display-map-set-break-opportunities-fn! dm #f)
    (let ((ds-char (display-map-snapshot dm)))
      (test-equal "G3 word-wrap rows"
                  '("alpha " "beta gamma")
                  (map display-row-text (display-snapshot-rows ds-word 0 10)))
      (test-equal "G3 char-wrap opt-out rows"
                  '("alpha beta" " gamma")
                  (map display-row-text (display-snapshot-rows ds-char 0 10)))
      (test-assert "G3 snapshot reports #f break-fn"
        (not (display-snapshot-break-opportunities-fn ds-char)))))

  ;; 6. Custom break-opportunities-fn (paths) & mid-grapheme index sanitization
  (let* ((slash-breaks (lambda (s)
                         (let ((len (string-length s)))
                           (let lp ((i 0) (acc '()))
                             (if (>= i len)
                                 (reverse acc)
                                 (lp (+ i 1)
                                     (if (char=? (string-ref s i) #\/)
                                         (cons (+ i 1) acc)
                                         acc)))))))
         (buf (make-buffer "/gnu/store/hash-guixmacs/bin/guixmacs" #:name "g3-custom.txt"))
         (dm (make-display-map buf #:wrap-width 14 #:break-opportunities-fn slash-breaks))
         (ds (display-map-snapshot dm))
         ;; Adversarial break-fn returning index 2 inside 5-char ZWJ emoji
         (fam "👨\u200D👩\u200D👧")
         (bad-breaks (lambda (_s) '(1 2 3 4)))
         (buf-b (make-buffer (string-append "ab" fam "cd") #:name "g3-adv.txt"))
         (dm-b (make-display-map buf-b #:wrap-width 3 #:break-opportunities-fn bad-breaks))
         (ds-b (display-map-snapshot dm-b)))
    (test-equal "G3 custom slash break-opportunities-fn"
                '("/gnu/store/" "hash-guixmacs/" "bin/guixmacs")
                (map display-row-text (display-snapshot-rows ds 0 10)))
    (test-equal "G3 adversarial mid-ZWJ break indices are sanitized"
                (list "ab" (string-append fam "c") "d")
                (map display-row-text (display-snapshot-rows ds-b 0 10)))
    (assert-roundtrip-all-bytes! ds-b '()))

  ;; 7. Fast-path C11 gm-utf8-wrap-line! vs tab-and-wrap-line structural parity
  (let* ((src (string-join
               (list ""
                     "    indented alpha-beta gamma delta"
                     "\t\ttabbed line with spaces\tand-hyphens"
                     "  \tmixed indent before supercalifragilistic"
                     "👨\u200D👩\u200D👧 🇺🇸🇯🇵 ক্ষ 각 foo-bar baz"
                     "abcde\tX"
                     (make-string 1050 #\w))
               "\n"))
         (buf (make-buffer src #:name "g3-parity.txt"))
         (oracle-fn (lambda (t sc mw) (default-measure-line-fn t sc mw))))
    (for-each
     (lambda (ww)
       (for-each
        (lambda (bfn)
          (for-each
           (lambda (ci)
             (let ((dm-f (make-display-map buf #:tab-width 4 #:wrap-width ww
                                           #:break-opportunities-fn bfn
                                           #:continuation-indent ci))
                   (dm-o (make-display-map buf #:tab-width 4 #:wrap-width ww
                                           #:measure-line-fn oracle-fn
                                           #:break-opportunities-fn bfn
                                           #:continuation-indent ci)))
               (test-assert (format #f "G3/G4/G5 fast-path parity ww=~a word?=~a ci=~a"
                                    ww (and bfn #t) ci)
                 (full-snapshots-equal? (display-map-snapshot dm-f)
                                        (display-map-snapshot dm-o)))))
           '(same #f 6)))
        (list default-break-opportunities-fn #f)))
     '(#f 40 16 10 5 1))))

(test-group "g5-continuation-indent-wrap-prefix"
  ;; 1. 'same with spaces & mixed spaces+tabs + 'wrap-prefix segment & coordinate round-trip
  (let* ((buf (make-buffer "  \talpha beta gamma" #:name "g5-tab.txt"))
         (dm (make-display-map buf #:tab-width 4 #:wrap-width 14 #:continuation-indent 'same))
         (ds (display-map-snapshot dm))
         (row1 (display-snapshot-row-at ds 1))
         (pfx (car (display-row-segments row1)))
         (r1-start (display-row-buffer-start-byte row1)))
    (test-equal "G5 continuation row kind is 'soft-wrap" 'soft-wrap (display-row-kind row1))
    (test-equal "G5 first segment is 'wrap-prefix" 'wrap-prefix (display-segment-kind pfx))
    (test-equal "G5 'wrap-prefix is 4 spaces covering cols [0..4)"
                '("    " 0 4)
                (list (display-segment-text pfx)
                      (display-segment-display-start-col pfx)
                      (display-segment-display-end-col pfx)))
    (test-equal "G5 'wrap-prefix has zero buffer byte span at row-start"
                (list r1-start r1-start)
                (list (display-segment-buffer-start-byte pfx)
                      (display-segment-buffer-end-byte pfx)))
    (test-equal "G5 buffer-byte->display-point at row-start lands AFTER 'wrap-prefix"
                (make-display-point 1 4)
                (buffer-byte->display-point ds r1-start))
    (test-equal "G5 clicks in [0..4) map cleanly to row-start byte"
                (list r1-start r1-start r1-start r1-start)
                (map (lambda (c) (display-point->buffer-byte ds (make-display-point 1 c)))
                     '(0 1 2 3)))
    (assert-roundtrip-all-bytes! ds '()))

  ;; 2. Headroom drop-to-0 fallback (indent=4, headroom=8 -> keeps at 12, drops at 11)
  (let* ((buf (make-buffer "    hello world" #:name "g5-headroom.txt"))
         (ds12 (display-map-snapshot (make-display-map buf #:wrap-width 12)))
         (ds11 (display-map-snapshot (make-display-map buf #:wrap-width 11))))
    (test-equal "G5 keeps indent 4 at wrap-width=12 (4+8<=12)"
                '("    hello " "    world")
                (map display-row-text (display-snapshot-rows ds12 0 10)))
    (test-equal "G5 drops indent to 0 at wrap-width=11 (4+8>11)"
                '("    hello " "world")
                (map display-row-text (display-snapshot-rows ds11 0 10))))

  ;; 3. MAX_INDENT = 256 cap
  (let* ((buf (make-buffer (string-append (make-string 300 #\space) "alpha beta")
                           #:name "g5-cap.txt"))
         (dm (make-display-map buf #:wrap-width 280 #:continuation-indent 'same))
         (ds (display-map-snapshot dm))
         (row1 (display-snapshot-row-at ds 1))
         (pfx (car (display-row-segments row1))))
    (test-equal "G5 continuation indent capped at 256"
                '(wrap-prefix 256)
                (list (display-segment-kind pfx)
                      (display-segment-display-end-col pfx))))

  ;; 4. Dynamic transitions ('same -> 6 -> #f -> 'same) & G6b O(1) subtree skip
  (let* ((buf-short (make-buffer "one\ntwo\nthree" #:name "g5-skip.txt"))
         (dm-short (make-display-map buf-short #:wrap-width 80))
         (ds-s0 (display-map-snapshot dm-short)))
    (display-map-set-continuation-indent! dm-short 6)
    (let ((ds-s1 (display-map-snapshot dm-short)))
      (test-assert "G5+G6b O(1) rows-sumtree eq? reuse on unwrapped buffer"
        (eq? (display-snapshot-rows-sumtree ds-s0)
             (display-snapshot-rows-sumtree ds-s1)))
      (test-equal "G5 continuation-indent updated on snapshot"
                  6 (display-snapshot-continuation-indent ds-s1))))

  (let* ((buf (make-buffer "  alpha beta gamma delta" #:name "g5-dyn.txt"))
         (dm (make-display-map buf #:wrap-width 16 #:continuation-indent 'same)))
    (for-each (lambda (ci)
                (display-map-set-continuation-indent! dm ci)
                (let* ((ds (display-map-snapshot dm))
                       (ora (display-map-snapshot
                             (make-display-map buf #:wrap-width 16 #:continuation-indent ci))))
                  (test-assert (format #f "G5 dynamic ci=~a matches full oracle" ci)
                    (full-snapshots-equal? ds ora))
                  (assert-roundtrip-all-bytes! ds '())))
              '(6 #f 0 same)))

  ;; 5. Custom proportional measure-line-fn scales 'wrap-prefix in pixel units
  (let* ((prop-measure
          (lambda (text start-col max-width)
            (let ((len (string-length text)))
              (let lp ((i 0) (c start-col))
                (if (>= i len)
                    (values len c)
                    (let* ((w (if (char=? (string-ref text i) #\space) 4 10))
                           (nc (+ c w)))
                      (if (or (not max-width) (<= nc max-width))
                          (lp (+ i 1) nc)
                          (values i c))))))))
         (buf (make-buffer "  abcd efgh" #:name "g5-prop.txt"))
         (dm (make-display-map buf #:wrap-width 60
                               #:measure-line-fn prop-measure
                               #:continuation-indent 'same))
         (ds (display-map-snapshot dm))
         (row1 (display-snapshot-row-at ds 1))
         (pfx (car (display-row-segments row1))))
    ;; 2 spaces * 4px = 8px; headroom = 8 * 4px = 32px; 8 + 32 = 40 <= 60
    (test-equal "G5 proportional measure-fn scales 'wrap-prefix display-end-col"
                '(wrap-prefix 8)
                (list (display-segment-kind pfx)
                      (display-segment-display-end-col pfx)))
    (assert-roundtrip-all-bytes! ds '())))

;;; ============================================================================
;;; 11. Finding G6 — Incremental Decoration Splicing, Subtree-Pruned Rewrap &
;;;     Viewport-First Cooperative Background Rewrap Fiber
;;; ============================================================================

(test-group "g6-incremental-config-and-rewrap"
  (define (build-oracle-snapshot dm)
    (let ((o (make-display-map (display-map-buffer dm)
                               #:tab-width (display-map-tab-width dm)
                               #:wrap-width (display-map-wrap-width dm)
                               #:measure-line-fn (display-map-measure-line-fn dm)
                               #:break-opportunities-fn (display-map-break-opportunities-fn dm)
                               #:continuation-indent (display-map-continuation-indent dm))))
      (for-each (lambda (inl)
                  (display-map-add-inlay! o (inlay-anchor inl) (inlay-text inl)
                                          #:side (inlay-side inl) #:kind (inlay-kind inl)))
                (display-map-inlays dm))
      (for-each (lambda (fr)
                  (display-map-fold! o (fold-range-start-anchor fr)
                                     (fold-range-end-anchor fr)
                                     #:placeholder (fold-range-placeholder fr)))
                (display-map-folds dm))
      (for-each (lambda (blk)
                  (display-map-add-block! o (block-decoration-anchor blk)
                                          (block-decoration-placement blk)
                                          (block-decoration-render-lines blk)))
                (display-map-blocks dm))
      (display-map-snapshot o)))

  (define (active-fold-byte-ranges dm)
    (let ((bsnap (buffer-snapshot (display-map-buffer dm))))
      (filter-map (lambda (fr)
                    (let ((s (snapshot-resolve-anchor bsnap (fold-range-start-anchor fr)))
                          (e (snapshot-resolve-anchor bsnap (fold-range-end-anchor fr))))
                      (and (< s e) (cons s e))))
                  (display-map-folds dm))))

  (define (assert-g6-oracle! label dm)
    (let ((inc (display-map-snapshot dm))
          (ora (build-oracle-snapshot dm)))
      (test-assert (string-append label " (rewrap-complete?)")
        (display-snapshot-rewrap-complete? inc))
      (test-assert (string-append label " (SumTree invariants)")
        (sumtree-check-invariants! (display-snapshot-rows-sumtree inc)))
      (test-assert (string-append label " (full oracle parity)")
        (full-snapshots-equal? inc ora))
      (assert-roundtrip-all-bytes! inc (active-fold-byte-ranges dm))
      inc))

  ;; 1. G6a: Full oracle parity across every decoration mutator + combined edits + delta overflow
  (let* ((lines (map (lambda (i)
                       (if (= (modulo i 3) 0)
                           (format #f "\tline-~2,'0d: αβγδ 0123456789 abcdefghij" i)
                           (format #f "line-~2,'0d: plain text content [~a]" i (* i 11))))
                     (iota 24)))
         (buf (make-buffer (string-join lines "\n") #:name "g6-parity.txt"))
         (dm (make-display-map buf #:tab-width 4 #:wrap-width 36))
         (row-b (lambda (r c)
                  (let ((rope (buffer-snapshot-rope (buffer-snapshot buf))))
                    (min (rope-byte-length rope) (+ (rope-point->byte rope r 0) c))))))
    (assert-g6-oracle! "G6a initial" dm)
    ;; Add & remove inlays ('before & 'after)
    (let* ((i1 (display-map-add-inlay! dm (buffer-anchor-at buf (row-b 2 6) 'right) ":Int" #:side 'after))
           (i2 (display-map-add-inlay! dm (buffer-anchor-at buf (row-b 2 6) 'left) "/*p*/" #:side 'before))
           (_ (assert-g6-oracle! "G6a add-inlay before/after" dm))
           (i3 (display-map-add-inlay! dm (buffer-anchor-at buf (row-b 15 4) 'right) " -> long-inlay-wrapping-text")))
      (assert-g6-oracle! "G6a add wrapping inlay" dm)
      (test-assert "G6a remove-inlay returns #t" (display-map-remove-inlay! dm i1))
      (assert-g6-oracle! "G6a remove-inlay" dm)
      ;; Intra-line, multi-line, nested, and chained overlapping folds
      (let* ((f-intra (display-map-fold! dm (row-b 4 3) (row-b 4 15) #:placeholder "<INTRA>"))
             (_ (assert-g6-oracle! "G6a intra-line fold!" dm))
             (f-outer (display-map-fold! dm (row-b 6 5) (row-b 12 8) #:placeholder "<OUTER>"))
             (_ (assert-g6-oracle! "G6a multi-line outer fold!" dm))
             (f-inner (display-map-fold! dm (row-b 8 2) (row-b 10 6) #:placeholder "<INNER>"))
             (_ (assert-g6-oracle! "G6a nested inner fold!" dm))
             (f-chain (display-map-fold! dm (row-b 11 2) (row-b 16 6) #:placeholder "<CHAIN>"))
             (_ (assert-g6-oracle! "G6a chained overlapping fold!" dm)))
        ;; Static & dynamic blocks ('above & 'below)
        (let* ((b1 (display-map-add-block! dm (buffer-anchor-at buf (row-b 6 0) 'left) 'above '(";; header-6")))
               (b2 (display-map-add-block! dm (buffer-anchor-at buf (row-b 12 0) 'right) 'below '(";; footer-12")))
               (b3 (display-map-add-block! dm (buffer-anchor-at buf (row-b 20 0) 'left) 'above
                                           (lambda (s)
                                             (list (format #f ";; dyn-v~a" (buffer-snapshot-version s))))))
               (_ (assert-g6-oracle! "G6a add static & dynamic blocks" dm)))
          ;; Unfold outer (exposing inner + chain), then unfold inner
          (test-assert "G6a unfold outer" (display-map-unfold! dm f-outer))
          (assert-g6-oracle! "G6a unfold outer" dm)
          (test-assert "G6a unfold inner" (display-map-unfold! dm f-inner))
          (assert-g6-oracle! "G6a unfold inner" dm)
          ;; Combined text edit + fold + inlay + block mutation in ONE snapshot!
          (buffer-insert! buf (row-b 13 0) "INSERTED-LINE\n")
          (display-map-add-inlay! dm (buffer-anchor-at buf (row-b 14 4) 'right) ":combo")
          (display-map-remove-block! dm b1)
          (assert-g6-oracle! "G6a combined edit + inlay + remove-block in one snapshot" dm)
          ;; Unfold + delete across old fold range + undo
          (display-map-unfold! dm f-chain)
          (buffer-delete! buf (row-b 11 0) (row-b 12 0))
          (assert-g6-oracle! "G6a unfold + buffer-delete in one snapshot" dm)
          (buffer-undo! buf)
          (assert-g6-oracle! "G6a post-undo parity" dm)
          ;; Small incremental clears (<= 64 items)
          (display-map-unfold! dm f-intra)
          (display-map-remove-block! dm b2)
          (display-map-remove-block! dm b3)
          (display-map-clear-inlays! dm)
          (display-map-clear-folds! dm)
          (display-map-clear-blocks! dm)
          (assert-g6-oracle! "G6a clear-inlays/folds/blocks parity" dm)
          ;; Config delta ring overflow (> 128 config mutations without taking snapshot)
          (let ((anc0 (buffer-anchor-at buf 0 'right)))
            (do ((k 0 (+ k 1))) ((>= k 140))
              (display-map-add-inlay! dm anc0 "." #:side 'after))
            (assert-g6-oracle! "G6a >128 config delta ring overflow fallback parity" dm)
            ;; Large clear (> 64 items -> layout-epoch bump)
            (display-map-clear-inlays! dm)
            (assert-g6-oracle! "G6a >64 clear-inlays full-layout fallback parity" dm))
          (test-assert "G6a ids used" (and (integer? i2) (integer? i3)))))))

  ;; 2. G6b: No-op setters, O(1) rows-sumtree eq? reuse (with 95-col block-line), & B+ seam parity
  (let* ((buf (make-buffer "short line one\nshort line two\nshort line three" #:name "g6-noop.txt"))
         (dm (make-display-map buf #:tab-width 4 #:wrap-width 100))
         (_ (display-map-add-block! dm (buffer-anchor-at buf 0 'left) 'above
                                    (list (make-string 95 #\-))))
         (ds0 (display-map-snapshot dm)))
    ;; No-op setters preserve exact snapshot eq?
    (display-map-set-tab-width! dm 4)
    (display-map-set-wrap-width! dm 100)
    (display-map-set-measure-line-fn! dm default-measure-line-fn)
    (test-assert "G6b no-op setters preserve cached snapshot eq?"
      (eq? ds0 (display-map-snapshot dm)))
    ;; Changing wrap-width 100 -> 80 with 95-col 'block-line reuses rows-sumtree eq? in O(1)!
    (display-map-set-wrap-width! dm 80)
    (let ((ds1 (display-map-snapshot dm)))
      (test-equal "G6b new wrap-width reflected" 80 (display-snapshot-wrap-width ds1))
      (test-equal "G6b max-cols still includes 95-col block-line" 95 (display-snapshot-max-cols ds1))
      (test-assert "G6b O(1) rows-sumtree eq? reuse despite 95-col block-line"
        (eq? (display-snapshot-rows-sumtree ds0) (display-snapshot-rows-sumtree ds1)))
      (test-assert "G6b O(1) reuse matches full oracle"
        (full-snapshots-equal? ds1 (build-oracle-snapshot dm)))))

  ;; Multi-node B+ tree seam parity across #f -> 35 -> 20 -> 50 -> 120 -> #f
  (let* ((lines (map (lambda (i)
                       (case (modulo i 5)
                         ((0) (format #f "L~3,'0d: ~a" i (make-string 85 #\a)))
                         ((1) (format #f "\tL~3,'0d: 中文测试 ~a" i (make-string 42 #\b)))
                         ((2) (format #f "L~3,'0d: short" i))
                         ((3) (format #f "L~3,'0d: \t~a" i (make-string 60 #\c)))
                         (else (format #f "L~3,'0d: ~a" i (make-string 28 #\d)))))
                     (iota 260)))
         (buf (make-buffer (string-join lines "\n") #:name "g6-seams.txt"))
         (dm (make-display-map buf #:tab-width 4 #:wrap-width #f))
         (r0 (buffer-snapshot-rope (buffer-snapshot buf))))
    ;; Decorate across leaf seams: inlays, multi-line folds, above/below blocks
    (display-map-add-inlay! dm (buffer-anchor-at buf (+ (rope-point->byte r0 15 0) 10) 'right) ":inlay-15")
    (display-map-add-inlay! dm (buffer-anchor-at buf (+ (rope-point->byte r0 140 0) 8) 'left) "/*140*/" #:side 'before)
    (display-map-fold! dm (+ (rope-point->byte r0 30 0) 5) (+ (rope-point->byte r0 34 0) 6) #:placeholder "<F30>")
    (display-map-fold! dm (+ (rope-point->byte r0 180 0) 5) (+ (rope-point->byte r0 185 0) 6) #:placeholder "<F180>")
    (display-map-add-block! dm (buffer-anchor-at buf (rope-point->byte r0 30 0) 'left) 'above '(";; blk-30"))
    (display-map-add-block! dm (buffer-anchor-at buf (rope-point->byte r0 185 0) 'right) 'below '(";; blk-185"))
    (assert-g6-oracle! "G6b seams initial #f" dm)
    (for-each (lambda (ww)
                (display-map-set-wrap-width! dm ww)
                (assert-g6-oracle! (format #f "G6b seams wrap-width=~a" ww) dm))
              '(35 20 50 120 #f)))

  ;; Sparse rewrap: 2,000 short lines + 5 long lines
  (let* ((lines (map (lambda (i)
                       (if (memv i '(10 450 999 1500 1990))
                           (format #f "LONG-~4,'0d: ~a" i (make-string 90 #\x))
                           (format #f "S-~4,'0d: ok" i)))
                     (iota 2000)))
         (buf (make-buffer (string-join lines "\n") #:name "g6-sparse.txt"))
         (dm (make-display-map buf #:wrap-width #f)))
    (display-map-snapshot dm)
    (for-each (lambda (ww)
                (display-map-set-wrap-width! dm ww)
                (let ((inc (display-map-snapshot dm))
                      (ora (build-oracle-snapshot dm)))
                  (test-assert (format #f "G6b sparse wrap=~a oracle parity" ww)
                    (full-snapshots-equal? inc ora))))
              '(50 80 30 #f)))

  ;; 3. G6a: 10 MiB incremental decoration mutation 120 Hz gate (< 2.0 ms each; BEFORE Fibers load)
  (let* ((target-bytes (* 10 1024 1024))
         (line-bv (string->utf8 "  (define (step n) (+ n 1)) ; 10MiB G6 gate\n"))
         (line-len (bytevector-length line-bv))
         (big-bv (make-bytevector target-bytes 0))
         (_ (let lp ((off 0))
              (when (< off target-bytes)
                (let ((n (min line-len (- target-bytes off))))
                  (bytevector-copy! line-bv 0 big-bv off n)
                  (lp (+ off n))))))
         (buf (make-buffer big-bv #:name "g6-10mib.scm" #:max-undo-entries 16))
         (dm (make-display-map buf #:tab-width 4))
         (ds0 (display-map-snapshot dm))
         (rope0 (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds0)))
         (mid-row (quotient (display-snapshot-row-count ds0) 2))
         (mid-b (rope-point->byte rope0 mid-row 0))
         (mid-end-b (rope-point->byte rope0 (+ mid-row 10) 0))
         (anc-mid (buffer-anchor-at buf (+ mid-b 10) 'right))
         (anc-blk (buffer-anchor-at buf mid-b 'left))
         (measure-op (lambda (thunk)
                       (let* ((t0 (monotonic-ns))
                              (_ (thunk))
                              (ds (display-map-snapshot dm))
                              (vp (display-snapshot-rows ds mid-row 60))
                              (dt-ms (/ (- (monotonic-ns) t0) 1e6)))
                         (values dt-ms ds vp)))))
    ;; Warmup one inlay cycle
    (let ((wid (display-map-add-inlay! dm anc-mid ":w")))
      (display-map-snapshot dm)
      (display-map-remove-inlay! dm wid)
      (display-map-snapshot dm))
    (let ((iid #f) (fid #f) (bid #f))
      (let*-values (((ms-add-inl ds1 _vp1)
                    (measure-op (lambda () (set! iid (display-map-add-inlay! dm anc-mid ":Int")))))
                   ((ms-rem-inl ds2 _vp2)
                    (measure-op (lambda () (display-map-remove-inlay! dm iid))))
                   ((ms-fold ds3 _vp3)
                    (measure-op (lambda () (set! fid (display-map-fold! dm mid-b mid-end-b #:placeholder "...")))))
                   ((ms-unfold ds4 _vp4)
                    (measure-op (lambda () (display-map-unfold! dm fid))))
                   ((ms-add-blk ds5 _vp5)
                    (measure-op (lambda () (set! bid (display-map-add-block! dm anc-blk 'above '(";; lens"))))))
                   ((ms-rem-blk ds6 _vp6)
                    (measure-op (lambda () (display-map-remove-block! dm bid))))
                   ((ms-ww-skip ds7 _vp7)
                    (measure-op (lambda () (display-map-set-wrap-width! dm 120)))))
        (format #t "  [G6 10MiB] add-inl=~,3f ms, rem-inl=~,3f ms, fold=~,3f ms, unfold=~,3f ms, add-blk=~,3f ms, rem-blk=~,3f ms, O(1)-wrap=~,3f ms (gate < 2.0 ms)~%"
                ms-add-inl ms-rem-inl ms-fold ms-unfold ms-add-blk ms-rem-blk ms-ww-skip)
        (test-assert (format #f "G6a 10 MiB add-inlay+snap+60vp (~,3f ms < 2.0 ms)" ms-add-inl) (< ms-add-inl 2.0))
        (test-assert (format #f "G6a 10 MiB remove-inlay+snap+60vp (~,3f ms < 2.0 ms)" ms-rem-inl) (< ms-rem-inl 2.0))
        (test-assert (format #f "G6a 10 MiB fold+snap+60vp (~,3f ms < 2.0 ms)" ms-fold) (< ms-fold 2.0))
        (test-assert (format #f "G6a 10 MiB unfold+snap+60vp (~,3f ms < 2.0 ms)" ms-unfold) (< ms-unfold 2.0))
        (test-assert (format #f "G6a 10 MiB add-block+snap+60vp (~,3f ms < 2.0 ms)" ms-add-blk) (< ms-add-blk 2.0))
        (test-assert (format #f "G6a 10 MiB remove-block+snap+60vp (~,3f ms < 2.0 ms)" ms-rem-blk) (< ms-rem-blk 2.0))
        (test-assert (format #f "G6b 10 MiB O(1) wrap-width skip (~,3f ms < 2.0 ms)" ms-ww-skip) (< ms-ww-skip 2.0))
        (test-assert "G6b 10 MiB O(1) wrap-width reused rows-sumtree eq?"
          (eq? (display-snapshot-rows-sumtree ds6) (display-snapshot-rows-sumtree ds7)))
        (test-assert "G6 10 MiB SumTree invariants clean"
          (and (sumtree-check-invariants! (display-snapshot-rows-sumtree ds1))
               (sumtree-check-invariants! (display-snapshot-rows-sumtree ds3))
               (sumtree-check-invariants! (display-snapshot-rows-sumtree ds5))
               (sumtree-check-invariants! (display-snapshot-rows-sumtree ds7)))))))

  ;; 4. G6b: 12,000-line viewport-first background-Fiber rewrap (lazy Fibers load at VERY END)
  (let* ((n-lines 12000)
         (lines (map (lambda (i)
                       (format #f "row-~5,'0d: abcdefghijklmnopqrstuvwxyz 0123456789 ABCDEFGHIJKLMNOP" i))
                     (iota n-lines)))
         (buf (make-buffer (string-join lines "\n") #:name "g6-bg-rewrap.txt" #:max-undo-entries 16))
         (dm (make-display-map buf #:wrap-width 80))
         (ds0 (display-map-snapshot dm))
         (fibers-mod (resolve-interface '(fibers)))
         (sched-mod (resolve-interface '(fibers scheduler)))
         (timers-mod (resolve-interface '(fibers timers)))
         (run-fibers (module-ref fibers-mod 'run-fibers))
         (yield-current-task (module-ref sched-mod 'yield-current-task))
         (fibers-sleep (module-ref timers-mod 'sleep)))
    (test-equal "G6b initial 12k lines at wrap=80 -> 12000 rows" n-lines (display-snapshot-row-count ds0))
    (test-assert "G6b rewrap fiber initially stopped" (not (display-map-rewrap-fiber-running? dm)))
    (test-equal "G6b default viewport" '(0 . 120) (display-map-viewport dm))
    (let ((on-rewrap-count 0))
      (run-fibers
       (lambda ()
         (test-assert "G6b start-display-map-rewrap-fiber! returns #t"
           (start-display-map-rewrap-fiber! dm
                                            #:slice-rows 512
                                            #:slice-budget-us 1000
                                            #:on-rewrap (lambda (_s) (set! on-rewrap-count (+ on-rewrap-count 1)))))
         (test-assert "G6b duplicate start-display-map-rewrap-fiber! returns #f"
           (not (start-display-map-rewrap-fiber! dm)))
         (test-assert "G6b display-map-rewrap-fiber-running? => #t"
           (display-map-rewrap-fiber-running? dm))
         (display-map-set-viewport! dm 6000 60)
         (test-equal "G6b viewport updated" '(6000 . 60) (display-map-viewport dm))
         (let* ((t0 (monotonic-ns))
                (_ (display-map-set-wrap-width! dm 40))
                (snap1 (display-map-snapshot dm))
                (vp1 (display-snapshot-rows snap1 6000 60))
                (vp-ms (/ (- (monotonic-ns) t0) 1e6)))
           (format #t "  [G6b bg-rewrap] 12k lines 80->40 viewport-first snap+60vp=~,3f ms (gate < 5.0 ms)~%" vp-ms)
           (test-assert (format #f "G6b viewport-first snap+60vp (~,3f ms < 5.0 ms)" vp-ms)
             (< vp-ms 5.0))
           (test-assert "G6b immediate viewport-first snapshot is partial (rewrap-complete? => #f)"
             (not (display-snapshot-rewrap-complete? snap1)))
           (test-assert "G6b partial snapshot SumTree invariants clean"
             (sumtree-check-invariants! (display-snapshot-rows-sumtree snap1)))
           (test-assert "G6b viewport rows [6000..6059] all wrapped <= 40 cols with soft-wrap rows"
             (and (= (length vp1) 60)
                  (every (lambda (r) (<= (display-row-display-cols r) 40)) vp1)
                  (any (lambda (r) (eq? (display-row-kind r) 'soft-wrap)) vp1)))
           ;; Byte round-trip exact on partial snapshot BOTH inside viewport & off-screen
           (let ((r1 (buffer-snapshot-rope (display-snapshot-buffer-snapshot snap1))))
             (for-each (lambda (sample-row)
                         (let* ((b (+ (rope-point->byte r1 sample-row 0) 12))
                                (dpt (buffer-byte->display-point snap1 b))
                                (back (display-point->buffer-byte snap1 dpt)))
                           (test-equal (format #f "G6b partial snapshot round-trip row ~a" sample-row)
                                       b back)))
                       '(50 6005 6020 11500)))
           ;; Mid-rewrap concurrent buffer edit + inlay mutation
           (let* ((r-cur (buffer-snapshot-rope (buffer-snapshot buf)))
                  (b-edit (+ (rope-point->byte r-cur 6005 0) 10))
                  (b-inl (+ (rope-point->byte r-cur 6008 0) 10)))
             (buffer-insert! buf b-edit "EDIT-")
             (display-map-add-inlay! dm (buffer-anchor-at buf b-inl 'right) ":mid"))
           ;; Wait cooperatively for background Fiber to converge
           (let wait ((tries 0))
             (let ((s (display-map-snapshot dm)))
               (when (and (not (display-snapshot-rewrap-complete? s)) (< tries 400))
                 (yield-current-task)
                 (fibers-sleep 0.005)
                 (wait (+ tries 1)))))
           (let ((ds-done (display-map-snapshot dm)))
             (test-assert "G6b background Fiber converged to rewrap-complete? => #t"
               (display-snapshot-rewrap-complete? ds-done))
             (test-assert "G6b on-rewrap callback invoked on convergence"
               (>= on-rewrap-count 1))
             (test-assert "G6b converged snapshot SumTree invariants clean"
               (sumtree-check-invariants! (display-snapshot-rows-sumtree ds-done)))
             (let ((ora (build-oracle-snapshot dm)))
               (test-equal "G6b converged 12k total row count matches full oracle"
                           (display-snapshot-row-count ora)
                           (display-snapshot-row-count ds-done))
               (test-equal "G6b converged 12k max-cols matches full oracle"
                           (display-snapshot-max-cols ora)
                           (display-snapshot-max-cols ds-done))
               (for-each (lambda (start)
                           (test-assert (format #f "G6b converged window @~a matches full oracle" start)
                             (rows-structurally-equal?
                              (display-snapshot-rows ds-done start 80)
                              (display-snapshot-rows ora start 80))))
                         '(0 6000 12000 23900))))
           ;; Test synchronous display-map-rewrap-now! after a second wrap change (40 -> 55)
           (display-map-set-wrap-width! dm 55 #:viewport '(100 . 60))
           (let ((ds-now (display-map-rewrap-now! dm)))
             (test-assert "G6b display-map-rewrap-now! returns complete snapshot"
               (display-snapshot-rewrap-complete? ds-now))
             (let ((ora2 (build-oracle-snapshot dm)))
               (test-equal "G6b rewrap-now! row count matches full oracle"
                           (display-snapshot-row-count ora2)
                           (display-snapshot-row-count ds-now))
               (test-equal "G6b rewrap-now! max-cols matches full oracle"
                           (display-snapshot-max-cols ora2)
                           (display-snapshot-max-cols ds-now)))))
         (test-assert "G6b stop-display-map-rewrap-fiber! returns #t"
           (stop-display-map-rewrap-fiber! dm))
         (test-assert "G6b rewrap fiber stopped"
           (not (display-map-rewrap-fiber-running? dm))))
       #:parallelism 1 #:hz 100 #:drain? #t))))

;;; ============================================================================
;;; 12. Finding G7 — Two-Generation Viewport <display-row> Layout Cache
;;; ============================================================================

(test-group "g7-viewport-row-layout-cache"
  (define (stat dm key)
    (assq-ref (display-map-row-cache-stats dm) key))

  ;; 1. Tier 1 exact eq? reuse, scrolling overlap, split panes, cursor lookups & edits below viewport
  (let* ((lines (map (lambda (i) (format #f "line-~3,'0d: abcdefghijklmnop" i)) (iota 120)))
         (buf (make-buffer (string-join lines "\n") #:name "g7-tier1.txt"))
         (dm (make-display-map buf))
         (ds0 (display-map-snapshot dm)))
    (test-equal "G7 default row-cache-limit is 512" 512 (display-map-row-cache-limit dm))
    (test-equal "G7 initial cache stats zeroed"
                '(0 0 0 0 0 0)
                (map (lambda (k) (stat dm k))
                     '(current-entries previous-entries hits reindexed misses flips)))
    ;; Frame 1: cold viewport [40..70)
    (let ((vp1 (display-snapshot-rows ds0 40 30)))
      (test-equal "G7 cold 30-row viewport -> 30 misses" 30 (stat dm 'misses))
      (test-equal "G7 cold 30-row viewport -> 0 hits" 0 (stat dm 'hits))
      (test-equal "G7 cold 30-row viewport -> 30 current entries" 30 (stat dm 'current-entries))
      (display-map-end-frame! dm)
      (test-equal "G7 end-frame! moves 30 entries to previous" '(0 30 1)
                  (list (stat dm 'current-entries) (stat dm 'previous-entries) (stat dm 'flips)))
      ;; Frame 2: exact eq? promotion from previous -> current
      (let ((vp2 (display-snapshot-rows ds0 40 30)))
        (test-assert "G7 Frame 2 returns exact eq? <display-row> objects"
          (every eq? vp1 vp2))
        (test-equal "G7 Frame 2 -> 0 new misses, 30 hits" '(30 30)
                    (list (stat dm 'misses) (stat dm 'hits)))
        ;; Single-row lookup & coordinate transforms hit cached viewport row with 0 misses
        (let* ((r50 (display-snapshot-row-at ds0 50))
               (b50 (+ (display-row-buffer-start-byte r50) 5))
               (dpt50 (buffer-byte->display-point ds0 b50))
               (back50 (display-point->buffer-byte ds0 dpt50)))
          (test-assert "G7 display-snapshot-row-at returns eq? cached row"
            (eq? r50 (list-ref vp2 10)))
          (test-equal "G7 cached coordinate roundtrip exact" b50 back50)
          (test-equal "G7 cursor queries incur 0 new misses" 30 (stat dm 'misses)))
        ;; Two split panes in one frame both stay 100% hot across end-frame!
        (let ((pane-b1 (display-snapshot-rows ds0 90 20)))
          (test-equal "G7 split pane B adds 20 misses" 50 (stat dm 'misses))
          (display-map-end-frame! dm)
          (let ((pane-a2 (display-snapshot-rows ds0 40 30))
                (pane-b2 (display-snapshot-rows ds0 90 20)))
            (test-assert "G7 split pane A eq? across frame flip" (every eq? vp1 pane-a2))
            (test-assert "G7 split pane B eq? across frame flip" (every eq? pane-b1 pane-b2))
            (test-equal "G7 split panes incur 0 new misses" 50 (stat dm 'misses))))
        ;; Overlapping scroll [45..75): 25 eq? hits + 5 new misses
        (display-map-end-frame! dm)
        (let ((vp-scroll (display-snapshot-rows ds0 45 30)))
          (test-assert "G7 overlapping 25 scrolled rows are eq?"
            (every eq? (drop vp2 5) (take vp-scroll 25)))
          (test-equal "G7 overlapping scroll incurs only 5 new misses" 55 (stat dm 'misses))
          ;; Edit BELOW viewport (line 110) preserves exact eq? <display-row> across new snapshot!
          (let* ((rope0 (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds0)))
                 (b110 (rope-point->byte rope0 110 0)))
            (buffer-insert! buf b110 "EDITED-")
            (let* ((ds1 (display-map-snapshot dm))
                   (vp-after-below (display-snapshot-rows ds1 45 30)))
              (test-assert "G7 edit below viewport creates new snapshot" (not (eq? ds0 ds1)))
              (test-assert "G7 edit below viewport preserves 30/30 eq? <display-row> objects"
                (every eq? vp-scroll vp-after-below))
              (test-equal "G7 edit below viewport incurs 0 new misses" 55 (stat dm 'misses))))))))

  ;; 2. Tier 2 re-index hits (fold, virtual block, soft-wrap toggled ABOVE viewport)
  (let* ((lines (map (lambda (i)
                       (if (< i 5)
                           (format #f "header-~2,'0d: 0123456789 abcdefghij 0123456789" i)
                           (format #f "body-~2,'0d: short" i)))
                     (iota 60)))
         (buf (make-buffer (string-join lines "\n") #:name "g7-tier2.txt"))
         (dm (make-display-map buf))
         (dm-ora (make-display-map buf #:row-cache-limit 0))
         (ds0 (display-map-snapshot dm))
         (vp0 (display-snapshot-rows ds0 30 20))
         (r0 (buffer-snapshot-rope (buffer-snapshot buf))))
    ;; Fold lines [5..10] above viewport -> display indices shift by -5, abs-byte unchanged
    (let* ((fs (rope-point->byte r0 5 2))
           (fe (rope-point->byte r0 10 4))
           (fid (display-map-fold! dm fs fe #:placeholder "<F>"))
           (_ (display-map-fold! dm-ora fs fe #:placeholder "<F>"))
           (misses-before (stat dm 'misses))
           (reidx-before (stat dm 'reindexed))
           (vp-fold (display-snapshot-rows (display-map-snapshot dm) 25 20))
           (vp-fold-ora (display-snapshot-rows (display-map-snapshot dm-ora) 25 20)))
      (test-equal "G7 Tier 2 fold above viewport -> 0 new misses" misses-before (stat dm 'misses))
      (test-equal "G7 Tier 2 fold above viewport -> 20 re-index hits"
                  (+ reidx-before 20) (stat dm 'reindexed))
      (test-equal "G7 Tier 2 updated display-row-index exact" 25 (display-row-index (car vp-fold)))
      (test-assert "G7 Tier 2 fold reuses eq? display-row-segments verbatim"
        (every (lambda (a b) (eq? (display-row-segments a) (display-row-segments b))) vp0 vp-fold))
      (test-assert "G7 Tier 2 fold matches uncached oracle bit-for-bit"
        (rows-structurally-equal? vp-fold vp-fold-ora))
      ;; Add virtual 'above block at line 2 -> display indices shift by +1
      (let* ((a2 (buffer-anchor-at buf (rope-point->byte r0 2 0) 'left))
             (_ (display-map-add-block! dm a2 'above '(";; header block")))
             (_ (display-map-add-block! dm-ora a2 'above '(";; header block")))
             (vp-blk (display-snapshot-rows (display-map-snapshot dm) 26 20))
             (vp-blk-ora (display-snapshot-rows (display-map-snapshot dm-ora) 26 20)))
        (test-equal "G7 Tier 2 block above viewport -> 0 new misses" misses-before (stat dm 'misses))
        (test-assert "G7 Tier 2 block reuses eq? display-row-segments"
          (every (lambda (a b) (eq? (display-row-segments a) (display-row-segments b))) vp0 vp-blk))
        (test-assert "G7 Tier 2 block matches uncached oracle bit-for-bit"
          (rows-structurally-equal? vp-blk vp-blk-ora)))
      ;; Unfold + wrap lines [0..4] at wrap-width 18 -> body lines [30..49] shift down & re-index
      (display-map-unfold! dm fid)
      (display-map-unfold! dm-ora (fold-range-id (car (display-map-folds dm-ora))))
      (display-map-set-wrap-width! dm 18)
      (display-map-set-wrap-width! dm-ora 18)
      (let* ((ds-w (display-map-snapshot dm))
             (ds-w-ora (display-map-snapshot dm-ora))
             (start-drow (display-point-row (buffer-byte->display-point ds-w-ora (rope-point->byte r0 30 0))))
             (vp-w (display-snapshot-rows ds-w start-drow 20))
             (vp-w-ora (display-snapshot-rows ds-w-ora start-drow 20)))
        (test-equal "G7 Tier 2 wrap above viewport -> 0 new misses" misses-before (stat dm 'misses))
        (test-assert "G7 Tier 2 wrap reuses eq? display-row-segments"
          (every (lambda (a b) (eq? (display-row-segments a) (display-row-segments b))) vp0 vp-w))
        (test-assert "G7 Tier 2 wrap matches uncached oracle bit-for-bit"
          (rows-structurally-equal? vp-w vp-w-ora)))))

  ;; 3. Tier 3 byte-rebase hits across ALL segment kinds + raw 0x80..0xFF bytes + dual-snapshot
  (let* ((bv (u8-list->bytevector
              (append
               (bytevector->u8-list (string->utf8 "header line\n"))          ; row 0
               (bytevector->u8-list (string->utf8 "\n"))                     ; row 1 (empty)
               (bytevector->u8-list (string->utf8 "plain ascii line\n"))     ; row 2 ('buffer compact)
               (bytevector->u8-list (string->utf8 "raw:"))
               '(#xFF #x80)
               (bytevector->u8-list (string->utf8 "λ"))
               '(#xC2 10)                                                    ; row 3 (raw bytes + UTF-8)
               (bytevector->u8-list (string->utf8 "\ttabbed\tline\n"))       ; row 4 ('tab-spaces + inlays)
               (bytevector->u8-list (string->utf8 "fold-start here\n"))      ; row 5 (fold + blocks)
               (bytevector->u8-list (string->utf8 "fold-end tail\n"))        ; row 6
               (bytevector->u8-list (string->utf8 "final line")))))          ; row 7
         (buf (make-buffer bv #:name "g7-tier3-raw.bin"))
         (dm (make-display-map buf #:tab-width 4))
         (dm-ora (make-display-map buf #:tab-width 4 #:row-cache-limit 0))
         (r0 (buffer-snapshot-rope (buffer-snapshot buf)))
         (r4-b (rope-point->byte r0 4 0))
         (r5-b (rope-point->byte r0 5 0))
         (r6-b (rope-point->byte r0 6 0))
         (a-inl-b (buffer-anchor-at buf (+ r4-b 4) 'left))
         (a-inl-a (buffer-anchor-at buf (+ r4-b 7) 'right))
         (a-blk-a (buffer-anchor-at buf r5-b 'left))
         (a-blk-b (buffer-anchor-at buf r6-b 'right)))
    (for-each (lambda (d)
                (display-map-add-inlay! d a-inl-b "<B>" #:side 'before)
                (display-map-add-inlay! d a-inl-a ":A" #:side 'after)
                (display-map-fold! d (+ r5-b 5) (+ r6-b 8) #:placeholder "<FOLD>")
                (display-map-add-block! d a-blk-a 'above '("ABOVE-BLK"))
                (display-map-add-block! d a-blk-b 'below '("BELOW-BLK")))
              (list dm dm-ora))
    (let* ((ds0 (display-map-snapshot dm))
           (total (display-snapshot-row-count ds0))
           (vp-before (display-snapshot-rows ds0 1 (- total 1)))
           (misses0 (stat dm 'misses))
           (reidx0 (stat dm 'reindexed)))
      ;; Insert 21 bytes at byte 0 -> shifts every downstream row by delta-b = +21
      (buffer-insert! buf 0 "INSERTED-PREFIX-12345")
      (let* ((ds1 (display-map-snapshot dm))
             (ds1-ora (display-map-snapshot dm-ora))
             (vp-after (display-snapshot-rows ds1 1 (- total 1)))
             (vp-after-ora (display-snapshot-rows ds1-ora 1 (- total 1))))
        (test-equal "G7 Tier 3 edit above viewport -> 0 new misses" misses0 (stat dm 'misses))
        (test-equal "G7 Tier 3 edit above viewport -> all downstream rows rebased"
                    (+ reidx0 (- total 1)) (stat dm 'reindexed))
        (test-assert "G7 Tier 3 rebased rows reuse eq? display-segment-text on every segment"
          (every (lambda (ra rb)
                   (every (lambda (sa sb) (eq? (display-segment-text sa) (display-segment-text sb)))
                          (display-row-segments ra)
                          (display-row-segments rb)))
                 vp-before vp-after))
        (test-assert "G7 Tier 3 rebased rows (all 5 stages + raw bytes + empty) match uncached oracle"
          (rows-structurally-equal? vp-after vp-after-ora))
        ;; Verify exact byte <-> display-point roundtrip across EVERY byte of raw-byte row 3
        (let* ((r1 (buffer-snapshot-rope (display-snapshot-buffer-snapshot ds1)))
               (row3-s (rope-point->byte r1 3 0))
               (row3-e (let-values (((_s e) (rope-line-byte-range r1 3))) e)))
          ;; Bytes on row 3: "raw:" (4B) + #xFF (1B) + #x80 (1B) + "λ" (2B) + #xC2 (1B) = 9B
          (for-each (lambda (rel-b)
                      (let* ((b (+ row3-s rel-b))
                             (dpt (buffer-byte->display-point ds1 b))
                             (back (display-point->buffer-byte ds1 dpt)))
                        (test-equal (format #f "G7 Tier 3 raw-byte roundtrip rel-b=~a" rel-b)
                                    b back)))
                    '(0 1 2 3 4 5 6 8 9))
          (test-equal "G7 Tier 3 raw-byte line length exact" 9 (- row3-e row3-s)))
        ;; Same-frame dual-snapshot access (ds0 then ds1) does not double-count cur-count
        (let ((entries-before (stat dm 'current-entries)))
          (let ((vp-old-again (display-snapshot-rows ds0 1 (- total 1))))
            (test-assert "G7 dual-snapshot ds0 stays exact after ds1 rebase"
              (rows-structurally-equal? vp-before vp-old-again))
            (test-equal "G7 dual-snapshot overwrite preserves exact current-entries count"
                        entries-before (stat dm 'current-entries)))))))

  ;; 4. Two-generation eviction, automatic cap, bulk bypass, clear & disabled modes
  (let* ((lines (map (lambda (i) (format #f "cap-row-~3,'0d" i)) (iota 100)))
         (buf (make-buffer (string-join lines "\n") #:name "g7-cap.txt"))
         (dm (make-display-map buf #:row-cache-limit 16))
         (ds (display-map-snapshot dm)))
    (test-equal "G7 custom row-cache-limit" 16 (display-map-row-cache-limit dm))
    ;; Sweep 10-row windows across all 100 rows without calling end-frame!
    (do ((start 0 (+ start 10))) ((>= start 100))
      (display-snapshot-rows ds start 10)
      (test-assert "G7 auto-cap keeps current <= limit and previous <= limit"
        (and (<= (stat dm 'current-entries) 16)
             (<= (stat dm 'previous-entries) 16))))
    ;; Bulk scan (batch-len 100 > limit 16) bypasses cache and preserves active [0..9]
    (display-map-clear-row-cache! dm)
    (test-equal "G7 clear-row-cache! empties both generations"
                '(0 0) (list (stat dm 'current-entries) (stat dm 'previous-entries)))
    (let* ((vp0 (display-snapshot-rows ds 0 10))
           (misses-before (stat dm 'misses))
           (bulk (display-snapshot-rows ds 0 100)))
      (test-equal "G7 bulk scan returns all 100 rows" 100 (length bulk))
      (test-equal "G7 bulk scan bypasses cache (0 misses recorded)" misses-before (stat dm 'misses))
      (test-assert "G7 bulk scan leaves active viewport [0..9] eq? cached"
        (every eq? vp0 (display-snapshot-rows ds 0 10))))
    ;; Two idle end-frame! calls drain both generations; 3rd idle end-frame! does 0 flips
    (display-map-end-frame! dm)
    (display-map-end-frame! dm)
    (test-equal "G7 two idle end-frame! calls drain cache to 0/0"
                '(0 0) (list (stat dm 'current-entries) (stat dm 'previous-entries)))
    (let ((flips-idle (stat dm 'flips)))
      (display-map-end-frame! dm)
      (test-equal "G7 third idle end-frame! short-circuits with 0 flips"
                  flips-idle (stat dm 'flips)))
    ;; Disabled cache (0 and #f) + invalid negative limit validation
    (let* ((dm0 (make-display-map buf #:row-cache-limit 0))
           (dmf (make-display-map buf #:row-cache-limit #f))
           (r0 (display-snapshot-rows dm0 0 10))
           (rf (display-snapshot-rows dmf 0 10)))
      (test-equal "G7 limit=0 reports 0" 0 (display-map-row-cache-limit dm0))
      (test-equal "G7 limit=#f reports 0" 0 (display-map-row-cache-limit dmf))
      (test-equal "G7 limit=0 stats stay 0" '(0 0 0)
                  (list (stat dm0 'hits) (stat dm0 'misses) (stat dm0 'flips)))
      (test-assert "G7 disabled end-frame! / clear return #t"
        (and (display-map-end-frame! dm0) (display-map-clear-row-cache! dmf)))
      (test-assert "G7 disabled snapshots match cached structurally"
        (and (rows-structurally-equal? r0 rf)
             (rows-structurally-equal? r0 (display-snapshot-rows ds 0 10))))
      (test-assert "G7 negative row-cache-limit rejected"
        (raises-assertion? (lambda () (make-display-map buf #:row-cache-limit -1))))))

  ;; 5. Multi-Fiber concurrent reads + end-frame! stress (Fibers already loaded above)
  (let* ((lines (map (lambda (i) (format #f "conc-~3,'0d: ~a" i (make-string 32 #\z))) (iota 160)))
         (buf (make-buffer (string-join lines "\n") #:name "g7-fibers.txt"))
         (dm (make-display-map buf #:row-cache-limit 64))
         (dm-ora (make-display-map buf #:row-cache-limit 0))
         (ds (display-map-snapshot dm))
         (oracle-all (list->vector (display-snapshot-rows (display-map-snapshot dm-ora) 0 160)))
         (fibers-mod (resolve-interface '(fibers)))
         (ch-mod (resolve-interface '(fibers channels)))
         (run-fibers (module-ref fibers-mod 'run-fibers))
         (spawn-fiber (module-ref fibers-mod 'spawn-fiber))
         (make-channel (module-ref ch-mod 'make-channel))
         (put-message (module-ref ch-mod 'put-message))
         (get-message (module-ref ch-mod 'get-message))
         (bad-count 0))
    (run-fibers
     (lambda ()
       (let ((ch (make-channel)))
         (for-each
          (lambda (fid)
            (spawn-fiber
             (lambda ()
               (do ((iter 0 (+ iter 1))) ((>= iter 60))
                 (let* ((start (modulo (+ (* fid 23) (* iter 7)) 130))
                        (rows (display-snapshot-rows ds start 20))
                        (single (display-snapshot-row-at ds (+ start 5))))
                   (unless (and (= (length rows) 20)
                                (string=? (display-row-text (car rows))
                                          (display-row-text (vector-ref oracle-all start)))
                                (string=? (display-row-text single)
                                          (display-row-text (vector-ref oracle-all (+ start 5)))))
                     (set! bad-count (+ bad-count 1)))
                   (when (and (= fid 0) (= (modulo iter 5) 0))
                     (display-map-end-frame! dm))))
               (put-message ch 'done))))
          '(0 1 2 3))
         (do ((k 0 (+ k 1))) ((>= k 4)) (get-message ch))))
     #:parallelism 2 #:hz 100 #:drain? #t)
    (test-equal "G7 4-Fiber concurrent row-cache reads + frame flips -> 0 mismatches" 0 bad-count)
    (test-assert "G7 post-concurrency stats bounded"
      (and (<= (stat dm 'current-entries) 64)
           (<= (stat dm 'previous-entries) 64)
           (> (stat dm 'hits) 0)))))

;;; ============================================================================
;;; T4 — Random Multi-Line DisplayMap Coordinate Round-Trip Properties
;;; ============================================================================

(test-group "t4-display-coordinate-roundtrip-properties"
  (define (anchor-locus=? a b)
    (and (not (anchor-locus<? a b)) (not (anchor-locus<? b a))))

  (define %t4-dm-lines
    (vector
     "  hello world foo bar baz qux"
     "\tindented\twith\ttabs\t123456"
     ""
     "unicode λμν €£¥ 漢字かな カタカナ"
     "emoji 😀🚀🎉 family 👨‍👩‍👧 combining e\u0301 a\u0300"
     "    deeply indented long line with several words to wrap cleanly"
     "NoSpacesSuperLongToken_0123456789_ABCDEFGHIJKLMNOPQRSTUVWXYZ"
     "short"))

  (define (verify-dm-roundtrips! label dsnap folded-ranges)
    (let* ((bsnap (display-snapshot-buffer-snapshot dsnap))
           (rope (buffer-snapshot-rope bsnap))
           (total (rope-byte-length rope))
           (total-rows (display-snapshot-row-count dsnap))
           (prev-dpt #f)
           (mismatches 0))
      (do ((b 0 (+ b 1))) ((> b total))
        (when (rope-valid-char-boundary? rope b)
          (let* ((dpt (buffer-byte->display-point dsnap b))
                 (ridx (display-point-row dpt))
                 (drow (and (< ridx total-rows) (display-snapshot-row-at dsnap ridx)))
                 (b-rt (display-point->buffer-byte dsnap dpt))
                 (dpt-rt (buffer-byte->display-point dsnap b-rt)))
            (unless (and drow
                         (not (eq? (display-row-kind drow) 'block-line))
                         (or (not prev-dpt)
                             (not (display-point<? dpt prev-dpt)))
                         (rope-valid-char-boundary? rope b-rt)
                         (display-point=? dpt-rt dpt))
              (set! mismatches (+ mismatches 1)))
            ;; Strict bijection check when strictly outside folds and next boundary advances display-point
            (let ((in-fold? (any (lambda (fr) (and (> b (car fr)) (< b (cdr fr)))) folded-ranges)))
              (unless in-fold?
                (let ((next-b (and (< b total) (rope-clip-offset rope (+ b 1) 'right))))
                  (when (or (not next-b)
                            (display-point<? dpt (buffer-byte->display-point dsnap next-b)))
                    (unless (= b-rt b)
                      (set! mismatches (+ mismatches 1)))))))
            (set! prev-dpt dpt))))
      (test-equal (format #f "T4 ~a display coords round-trip -> 0 mismatches" label)
        0 mismatches)))

  (let ((wrap-opts '(#f 12 20 32))
        (tab-opts '(4 8))
        (indent-opts '(same #f 3)))
    (for-each
     (lambda (base-cfg)
       (let ((tag (car base-cfg))
             (base (cadr base-cfg)))
         (let ((run
                (lambda ()
                  (let ((rng (make-prng (derive-seed (test-seed) (if base #xD4B2 #xD4B6)))))
                    (do ((trial 0 (+ trial 1))) ((>= trial 8))
                      (let* ((nlines (+ 15 (rng 18)))
                             (text (string-join
                                    (map (lambda (_i)
                                           (vector-ref %t4-dm-lines
                                                       (rng (vector-length %t4-dm-lines))))
                                         (iota nlines))
                                    "\n"))
                             (wrap-w (list-ref wrap-opts (rng (length wrap-opts))))
                             (tab-w (list-ref tab-opts (rng (length tab-opts))))
                             (word-wrap? (= (rng 2) 0))
                             (cont-ind (list-ref indent-opts (rng (length indent-opts))))
                             (buf (make-buffer text #:name (format #f "t4-dm-~a-~a" tag trial)))
                             (dm (make-display-map buf
                                                   #:wrap-width wrap-w
                                                   #:tab-width tab-w
                                                   #:break-opportunities-fn
                                                   (if word-wrap? default-break-opportunities-fn #f)
                                                   #:continuation-indent cont-ind))
                             (rope (buffer-snapshot-rope (buffer-snapshot buf)))
                             (total (rope-byte-length rope))
                             (folded-ranges '()))
                        ;; Add 1..3 folds
                        (let ((nfolds (+ 1 (rng 3))))
                          (do ((k 0 (+ k 1))) ((>= k nfolds))
                            (when (> total 8)
                              (let* ((p1 (rope-clip-offset rope (rng total) 'left))
                                     (p2 (rope-clip-offset rope (min total (+ p1 2 (rng 24))) 'right)))
                                (when (< p1 p2)
                                  (display-map-fold! dm
                                                     (buffer-anchor-at buf p1 'left)
                                                     (buffer-anchor-at buf p2 'right))
                                  (set! folded-ranges (cons (cons p1 p2) folded-ranges)))))))
                        ;; Add 1..3 inlays ('before and 'after)
                        (let ((ninlays (+ 1 (rng 3))))
                          (do ((k 0 (+ k 1))) ((>= k ninlays))
                            (let ((p (rope-clip-offset rope (if (= total 0) 0 (rng (+ total 1))) 'left))
                                  (side (if (= (rng 2) 0) 'before 'after)))
                              (display-map-add-inlay! dm
                                                      (buffer-anchor-at buf p (if (eq? side 'before) 'left 'right))
                                                      ":h" #:side side))))
                        ;; Add 1..2 virtual blocks ('above and 'below)
                        (let ((nblocks (+ 1 (rng 2))))
                          (do ((k 0 (+ k 1))) ((>= k nblocks))
                            (let ((p (rope-clip-offset rope (if (= total 0) 0 (rng (+ total 1))) 'left))
                                  (place (if (= (rng 2) 0) 'above 'below)))
                              (display-map-add-block! dm (buffer-anchor-at buf p 'left) place '("[hdr]")))))
                        (let* ((ds (display-map-snapshot dm))
                               (rt (display-snapshot-rows-sumtree ds))
                               (sum (sumtree-summary rt)))
                          (test-assert (format #f "T4 ~a-~a display-map invariants" tag trial)
                            (and (sumtree-check-invariants! rt)
                                 (sumtree-map-check-invariants! (display-map-inlay-map dm))
                                 (sumtree-map-check-invariants! (display-map-fold-map dm) #:aug=? anchor-locus=?)
                                 (sumtree-map-check-invariants! (display-map-block-map dm))
                                 (= (vector-ref sum 2) total)
                                 (= (vector-ref sum 3) (rope-line-count rope))))
                          (verify-dm-roundtrips! (format #f "~a-~a" tag trial) ds folded-ranges))))))))
           (if base
               (call-with-test-sumtree-base base run)
               (run)))))
     '(("b6" #f)
       ("b2" 2)))))

(finish-test-suite! "guixmacs-display-map")
