;;; guixmacs --- Double-Buffered <text-surface> with UAX #29 Wide-Char Healing (M2C-1)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers (uses call-with-eval-cleanup)
;;;   - INV-TTY2: Wide-char (width=2) overwrite healing & clip-boundary conservation
;;;   - Pointer-free u32vector/u64vector/u8vector backing grids for Whippet moving GC

(define-module (guixmacs tty surface)
  #:use-module (srfi srfi-4)
  #:use-module (rnrs bytevectors)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:use-module (guixmacs ui design)
  #:export (;; Cell encoding constants
            %cell-wide-cont
            %cell-cluster-bit
            %cell-cluster-mask
            ;; Surface grid & double-buffered <text-surface>
            <surface-grid>
            surface-grid?
            sg-rows
            sg-cols
            sg-cps
            sg-styles
            sg-widths
            sg-clusters
            sg-cluster-count
            <text-surface>
            text-surface?
            make-text-surface
            surface-rows
            surface-cols
            surface-back
            surface-front
            surface-front-valid?
            surface-commit-epoch
            surface-cursor-row
            surface-cursor-col
            surface-cursor-visible?
            surface-cursor-shape
            surface-front-cursor-row
            surface-front-cursor-col
            surface-front-cursor-visible?
            surface-front-cursor-shape
            surface-resize!
            surface-clear!
            surface-with-clip!
            surface-set-cursor!
            surface-put-cluster!
            surface-draw-utf8!
            surface-draw-string!
            surface-fill-rect!
            surface-draw-hline!
            surface-draw-vline!
            surface-draw-box!
            surface-blit-front-rect!
            surface-commit-back-to-front!
            ;; Hashing & equality for ANSI delta encoder
            surface-grid-row-hash!
            surface-cells-equal?
            surface-rows-equal?
            surface-grid-cell-bytes
            ;; Golden inspection & invariant checks
            surface-cell-string
            surface-cell-style
            surface-cell-width
            surface-row-style-spans
            surface->lines
            text-surface-check-invariants!))

;;; ============================================================================
;;; 1. Constants, UTF-8 Single-Codepoint Encoding & Record Types
;;; ============================================================================

(define %cell-wide-cont    #x7fffffff)
(define %cell-cluster-bit  #x80000000)
(define %cell-cluster-mask #x7fffffff)
(define %space-cp          32)

(define %hash60-mask #x0fffffffffffffff)

(define-inlinable (mix-hash60 h val)
  ;; 100% unboxed 60-bit fixnum mixer (max intermediate < 2^56 << 2^61 - 1; 0 B alloc).
  (let* ((x  (logand (logxor h val) %hash60-mask))
         (lo (logand x #x3fffffff))
         (hi (ash x -30)))
    (logand (logxor (+ (* lo #x1000193) hi)
                    (* hi #x10001b3))
            %hash60-mask)))

(define-inlinable (valid-unicode-scalar? cp)
  (and (integer? cp) (exact? cp)
       (>= cp 0) (<= cp #x10ffff)
       (not (and (>= cp #xd800) (<= cp #xdfff)))))

(define-inlinable (terminal-control-cp? cp)
  (or (< cp #x20) (and (>= cp #x7f) (<= cp #x9f))))

(define-inlinable (safe-cell-scalar? cp)
  (and (valid-unicode-scalar? cp) (not (terminal-control-cp? cp))))

(define (assert-style who st)
  (unless (style? st)
    (raise-assertion-error who (format #f "expected packed style fixnum, got ~s" st))))

(define (assert-exact-int who val)
  (unless (and (integer? val) (exact? val))
    (raise-assertion-error who (format #f "expected exact integer, got ~s" val))))

(define (bv-has-control-byte-pattern? bv)
  ;; Fast byte scan: returns #t if bv contains C0 (< #x20), DEL (#x7f), or UTF-8 C1 (#xc2 #x80..#x9f).
  (let ((n (bytevector-length bv)))
    (let lp ((i 0))
      (if (>= i n)
          #f
          (let ((b (bytevector-u8-ref bv i)))
            (cond
             ((or (< b #x20) (= b #x7f)) #t)
             ((and (= b #xc2)
                   (< (+ i 1) n)
                   (let ((b1 (bytevector-u8-ref bv (+ i 1))))
                     (and (>= b1 #x80) (<= b1 #x9f))))
              #t)
             (else (lp (+ i 1)))))))))

(define (clean-cluster-bv? bv)
  ;; #t iff bv is a non-empty valid UTF-8 bytevector containing zero C0/DEL/C1 controls.
  (and (bytevector? bv)
       (> (bytevector-length bv) 0)
       (not (bv-has-control-byte-pattern? bv))
       (utf8-valid? bv)))

(define (sanitize-utf8-cluster-slice bv off blen)
  (let ((sub (make-bytevector blen)))
    (bytevector-copy! bv off sub 0 blen)
    (if (clean-cluster-bv? sub)
        sub
        (let* ((s (utf8->string-lossy sub))
               (len (string-length s))
               (out (string-copy s)))
          (do ((i 0 (+ i 1))) ((>= i len))
            (let ((cp (char->integer (string-ref out i))))
              (when (terminal-control-cp? cp)
                (string-set! out i #\space))))
          (string->utf8 out)))))

(define (encode-cp-utf8 cp)
  (let ((safe (if (safe-cell-scalar? cp) cp %space-cp)))
    (cond
     ((<= safe #x7f)
      (let ((bv (make-bytevector 1)))
        (bytevector-u8-set! bv 0 safe)
        bv))
     ((<= safe #x7ff)
      (let ((bv (make-bytevector 2)))
        (bytevector-u8-set! bv 0 (logior #xc0 (ash safe -6)))
        (bytevector-u8-set! bv 1 (logior #x80 (logand safe #x3f)))
        bv))
     ((<= safe #xffff)
      (let ((bv (make-bytevector 3)))
        (bytevector-u8-set! bv 0 (logior #xe0 (ash safe -12)))
        (bytevector-u8-set! bv 1 (logior #x80 (logand (ash safe -6) #x3f)))
        (bytevector-u8-set! bv 2 (logior #x80 (logand safe #x3f)))
        bv))
     (else
      (let ((bv (make-bytevector 4)))
        (bytevector-u8-set! bv 0 (logior #xf0 (ash safe -18)))
        (bytevector-u8-set! bv 1 (logior #x80 (logand (ash safe -12) #x3f)))
        (bytevector-u8-set! bv 2 (logior #x80 (logand (ash safe -6) #x3f)))
        (bytevector-u8-set! bv 3 (logior #x80 (logand safe #x3f)))
        bv)))))

(define-hot-record-type <surface-grid>
  (%make-surface-grid rows cols cps styles widths clusters cluster-count row-hashes row-hashes-valid)
  surface-grid?
  (rows             sg-rows)
  (cols             sg-cols)
  (cps              sg-cps)
  (styles           sg-styles)
  (widths           sg-widths)
  (clusters         sg-clusters          set-sg-clusters!)
  (cluster-count    sg-cluster-count     set-sg-cluster-count!)
  (row-hashes       sg-row-hashes)
  (row-hashes-valid sg-row-hashes-valid))

(define (make-surface-grid rows cols)
  (let* ((n (* rows cols))
         (cps (make-u32vector n %space-cp))
         (styles (make-u64vector n %default-style))
         (widths (make-u8vector n 1))
         (clusters (make-vector 16 #f))
         (rhashes (make-u64vector rows 0))
         (rvalid (make-u8vector rows 0)))
    (%make-surface-grid rows cols cps styles widths clusters 0 rhashes rvalid)))

(define-hot-record-type <text-surface>
  (%make-text-surface rows cols back front front-valid? commit-epoch
                      clip-x0 clip-y0 clip-x1 clip-y1
                      cursor-row cursor-col cursor-visible? cursor-shape
                      front-cursor-row front-cursor-col front-cursor-visible? front-cursor-shape
                      scan-scratch)
  text-surface?
  (rows                  surface-rows                  set-surf-rows!)
  (cols                  surface-cols                  set-surf-cols!)
  (back                  surface-back                  set-surf-back!)
  (front                 surface-front                 set-surf-front!)
  (front-valid?          surface-front-valid?          set-surf-front-valid?!)
  (commit-epoch          surface-commit-epoch          set-surf-commit-epoch!)
  (clip-x0               surf-clip-x0                  set-surf-clip-x0!)
  (clip-y0               surf-clip-y0                  set-surf-clip-y0!)
  (clip-x1               surf-clip-x1                  set-surf-clip-x1!)
  (clip-y1               surf-clip-y1                  set-surf-clip-y1!)
  (cursor-row            surface-cursor-row            set-surf-cursor-row!)
  (cursor-col            surface-cursor-col            set-surf-cursor-col!)
  (cursor-visible?       surface-cursor-visible?       set-surf-cursor-visible?!)
  (cursor-shape          surface-cursor-shape          set-surf-cursor-shape!)
  (front-cursor-row      surface-front-cursor-row      set-surf-front-cursor-row!)
  (front-cursor-col      surface-front-cursor-col      set-surf-front-cursor-col!)
  (front-cursor-visible? surface-front-cursor-visible? set-surf-front-cursor-visible?!)
  (front-cursor-shape    surface-front-cursor-shape    set-surf-front-cursor-shape!)
  (scan-scratch          surf-scan-scratch             set-surf-scan-scratch!))

(define (assert-surface who surf)
  (unless (text-surface? surf)
    (raise-assertion-error who (format #f "expected <text-surface>, got ~s" surf))))

(define (assert-dims who rows cols)
  (unless (and (integer? rows) (exact? rows) (>= rows 0) (<= rows 4096)
               (integer? cols) (exact? cols) (>= cols 0) (<= cols 4096))
    (raise-assertion-error who (format #f "invalid surface dimensions ~sx~s" rows cols))))

(define (make-text-surface rows cols)
  (assert-dims 'make-text-surface rows cols)
  (%make-text-surface rows cols
                      (make-surface-grid rows cols)
                      (make-surface-grid rows cols)
                      #f 0
                      0 0 cols rows
                      0 0 #t 'block
                      0 0 #t 'block
                      (make-u32vector 512 0)))

(define (surface-resize! surf rows cols)
  (assert-surface 'surface-resize! surf)
  (assert-dims 'surface-resize! rows cols)
  (set-surf-rows! surf rows)
  (set-surf-cols! surf cols)
  (set-surf-back! surf (make-surface-grid rows cols))
  (set-surf-front! surf (make-surface-grid rows cols))
  (set-surf-front-valid?! surf #f)
  (set-surf-commit-epoch! surf 0)
  (set-surf-clip-x0! surf 0)
  (set-surf-clip-y0! surf 0)
  (set-surf-clip-x1! surf cols)
  (set-surf-clip-y1! surf rows)
  (set-surf-cursor-row! surf (if (> rows 0) (min (surface-cursor-row surf) (- rows 1)) 0))
  (set-surf-cursor-col! surf (if (> cols 0) (min (surface-cursor-col surf) (- cols 1)) 0))
  #t)

;;; ============================================================================
;;; 2. Low-Level Grid Helpers & Wide-Char Healing (INV-TTY2)
;;; ============================================================================

(define-inlinable (grid-cluster-gc-threshold grid)
  (max 64 (* 2 (sg-rows grid) (sg-cols grid))))

(define (grid-compact-clusters! grid)
  ;; Reclaims overwritten cluster bytevectors in one O(rows*cols) pass.
  ;; Row hashes and cell equality compare contents rather than IDs, so no hash invalidation is needed.
  (let* ((cnt (sg-cluster-count grid))
         (old-vec (sg-clusters grid))
         (cps (sg-cps grid))
         (n (u32vector-length cps))
         (remap (make-s32vector (max 1 cnt) -1))
         (live-rev '())
         (next-id 0))
    (do ((i 0 (+ i 1))) ((>= i n))
      (let ((cp (u32vector-ref cps i)))
        (when (and (not (= cp %cell-wide-cont))
                   (not (= (logand cp %cell-cluster-bit) 0)))
          (let* ((old-id (logand cp %cell-cluster-mask))
                 (mapped (s32vector-ref remap old-id)))
            (if (>= mapped 0)
                (u32vector-set! cps i (logior %cell-cluster-bit mapped))
                (let ((id next-id))
                  (s32vector-set! remap old-id id)
                  (set! live-rev (cons (vector-ref old-vec old-id) live-rev))
                  (set! next-id (+ id 1))
                  (u32vector-set! cps i (logior %cell-cluster-bit id))))))))
    (let* ((new-cap (let lp ((c 16))
                      (if (>= c (max 16 (* next-id 2))) c (lp (* c 2)))))
           (new-vec (make-vector new-cap #f)))
      (let lp ((rest live-rev) (k (- next-id 1)))
        (unless (null? rest)
          (vector-set! new-vec k (car rest))
          (lp (cdr rest) (- k 1))))
      (set-sg-clusters! grid new-vec)
      (set-sg-cluster-count! grid next-id))))

(define (grid-intern-cluster! grid bv)
  (when (>= (sg-cluster-count grid) (grid-cluster-gc-threshold grid))
    (grid-compact-clusters! grid))
  (let* ((cnt (sg-cluster-count grid))
         (vec (sg-clusters grid))
         (cap (vector-length vec)))
    (when (>= cnt cap)
      (let* ((new-cap (* cap 2))
             (nv (make-vector new-cap #f)))
        (do ((i 0 (+ i 1))) ((>= i cnt))
          (vector-set! nv i (vector-ref vec i)))
        (set-sg-clusters! grid nv)
        (set! vec nv)))
    (vector-set! vec cnt bv)
    (set-sg-cluster-count! grid (+ cnt 1))
    (logior %cell-cluster-bit cnt)))

(define (grid-intern-at-cell! grid idx bv)
  ;; Reuse the existing cluster slot when overwriting a cell with identical UTF-8 bytes.
  (let ((old-cp (u32vector-ref (sg-cps grid) idx)))
    (if (and (not (= old-cp %cell-wide-cont))
             (not (= (logand old-cp %cell-cluster-bit) 0)))
        (let ((cid (logand old-cp %cell-cluster-mask)))
          (if (and (< cid (sg-cluster-count grid))
                   (bytevector=? (vector-ref (sg-clusters grid) cid) bv))
              old-cp
              (grid-intern-cluster! grid bv)))
        (grid-intern-cluster! grid bv))))

(define (grid-clear-clusters! grid)
  (let ((cnt (sg-cluster-count grid))
        (vec (sg-clusters grid)))
    (do ((i 0 (+ i 1))) ((>= i cnt))
      (vector-set! vec i #f))
    (set-sg-cluster-count! grid 0)))

(define-inlinable (grid-invalidate-row! grid row)
  (u8vector-set! (sg-row-hashes-valid grid) row 0))

(define-inlinable (grid-find-lead-col ws base col)
  (let lp ((c col))
    (if (and (> c 0) (= (u8vector-ref ws (+ base c)) 0))
        (lp (- c 1))
        c)))

(define (grid-heal-cell! grid row col fill-style)
  ;; Before overwriting (row, col), heal all cells belonging to any multi-column cluster touching it.
  (let* ((cols (sg-cols grid))
         (base (* row cols))
         (idx (+ base col))
         (cps (sg-cps grid))
         (sts (sg-styles grid))
         (ws (sg-widths grid))
         (w (u8vector-ref ws idx)))
    (cond
     ((>= w 2)
      ;; Overwriting lead cell of w-column cluster: clear all w-1 continuation cells.
      (let ((limit (min cols (+ col w))))
        (do ((c (+ col 1) (+ c 1))) ((>= c limit))
          (let ((cidx (+ base c)))
            (u32vector-set! cps cidx %space-cp)
            (u64vector-set! sts cidx fill-style)
            (u8vector-set! ws cidx 1)))))
     ((= w 0)
      ;; Overwriting continuation cell: walk left to lead cell and clear entire cluster span.
      (let* ((lead-c (grid-find-lead-col ws base col))
             (lead-w (max 1 (u8vector-ref ws (+ base lead-c))))
             (limit (min cols (+ lead-c lead-w))))
        (do ((c lead-c (+ c 1))) ((>= c limit))
          (let ((cidx (+ base c)))
            (u32vector-set! cps cidx %space-cp)
            (u64vector-set! sts cidx fill-style)
            (u8vector-set! ws cidx 1))))))))

(define (surface-grid-cell-bytes grid idx)
  (let ((cp (u32vector-ref (sg-cps grid) idx)))
    (cond
     ((= cp %cell-wide-cont) #vu8())
     ((not (= (logand cp %cell-cluster-bit) 0))
      (vector-ref (sg-clusters grid) (logand cp %cell-cluster-mask)))
     (else (encode-cp-utf8 cp)))))

(define (surface-cells-equal? g1 g2 idx)
  (let ((s1 (u64vector-ref (sg-styles g1) idx))
        (s2 (u64vector-ref (sg-styles g2) idx))
        (w1 (u8vector-ref (sg-widths g1) idx))
        (w2 (u8vector-ref (sg-widths g2) idx)))
    (and (= s1 s2)
         (= w1 w2)
         (let ((c1 (u32vector-ref (sg-cps g1) idx))
               (c2 (u32vector-ref (sg-cps g2) idx)))
           (cond
            ((and (= (logand c1 %cell-cluster-bit) 0)
                  (= (logand c2 %cell-cluster-bit) 0))
             (= c1 c2))
            ((and (not (= (logand c1 %cell-cluster-bit) 0))
                  (not (= (logand c2 %cell-cluster-bit) 0)))
             (bytevector=? (vector-ref (sg-clusters g1) (logand c1 %cell-cluster-mask))
                           (vector-ref (sg-clusters g2) (logand c2 %cell-cluster-mask))))
            (else #f))))))

(define (surface-rows-equal? front back row)
  ;; Zero-rehash row comparison: uses cached hashes ONLY when both are already valid,
  ;; otherwise scans cells once directly with hoisted typed-vector pointers.
  (if (and (= (u8vector-ref (sg-row-hashes-valid front) row) 1)
           (= (u8vector-ref (sg-row-hashes-valid back) row) 1)
           (not (= (u64vector-ref (sg-row-hashes front) row)
                   (u64vector-ref (sg-row-hashes back) row))))
      #f
      (let* ((cols (sg-cols front))
             (base (* row cols))
             (end (+ base cols))
             (fcps (sg-cps front)) (bcps (sg-cps back))
             (fsts (sg-styles front)) (bsts (sg-styles back))
             (fws (sg-widths front)) (bws (sg-widths back))
             (fcl (sg-clusters front)) (bcl (sg-clusters back)))
        (let loop ((idx base))
          (if (>= idx end)
              #t
              (if (and (= (u64vector-ref fsts idx) (u64vector-ref bsts idx))
                       (= (u8vector-ref fws idx) (u8vector-ref bws idx)))
                  (let ((c1 (u32vector-ref fcps idx))
                        (c2 (u32vector-ref bcps idx)))
                    (cond
                     ((and (= (logand c1 %cell-cluster-bit) 0)
                           (= (logand c2 %cell-cluster-bit) 0))
                      (if (= c1 c2) (loop (+ idx 1)) #f))
                     ((and (not (= (logand c1 %cell-cluster-bit) 0))
                           (not (= (logand c2 %cell-cluster-bit) 0)))
                      (if (bytevector=? (vector-ref fcl (logand c1 %cell-cluster-mask))
                                        (vector-ref bcl (logand c2 %cell-cluster-mask)))
                          (loop (+ idx 1))
                          #f))
                     (else #f)))
                  #f))))))

(define (surface-grid-row-hash! grid row)
  (let ((valid (sg-row-hashes-valid grid))
        (rhashes (sg-row-hashes grid)))
    (if (= (u8vector-ref valid row) 1)
        (u64vector-ref rhashes row)
        (let* ((cols (sg-cols grid))
               (base (* row cols))
               (cps (sg-cps grid))
               (sts (sg-styles grid))
               (ws (sg-widths grid))
               (clusters (sg-clusters grid)))
          (let loop ((c 0) (h #x043f6a8885a308d3))
            (if (>= c cols)
                (begin
                  (u64vector-set! rhashes row h)
                  (u8vector-set! valid row 1)
                  h)
                (let* ((idx (+ base c))
                       (cp (u32vector-ref cps idx))
                       (st (u64vector-ref sts idx))
                       (w (u8vector-ref ws idx))
                       (h1 (mix-hash60 (mix-hash60 h st) w))
                       (h2 (if (not (= (logand cp %cell-cluster-bit) 0))
                               (let* ((bv (vector-ref clusters (logand cp %cell-cluster-mask)))
                                      (blen (bytevector-length bv)))
                                 (let blp ((i 0) (bh (mix-hash60 h1 (+ #x80000000 blen))))
                                   (if (>= i blen)
                                       bh
                                       (blp (+ i 1)
                                            (mix-hash60 bh (+ (* i 131) (bytevector-u8-ref bv i)))))))
                               (mix-hash60 h1 cp))))
                  (loop (+ c 1) h2))))))))

;;; ============================================================================
;;; 3. Surface Operations & Drawing Primitives
;;; ============================================================================

(define* (surface-clear! surf #:optional (style %default-style))
  (assert-surface 'surface-clear! surf)
  (assert-style 'surface-clear! style)
  (let* ((g (surface-back surf))
         (rows (sg-rows g))
         (cols (sg-cols g))
         (n (* rows cols))
         (cps (sg-cps g))
         (sts (sg-styles g))
         (ws (sg-widths g))
         (rv (sg-row-hashes-valid g)))
    (grid-clear-clusters! g)
    (do ((i 0 (+ i 1))) ((>= i n))
      (u32vector-set! cps i %space-cp)
      (u64vector-set! sts i style)
      (u8vector-set! ws i 1))
    (do ((r 0 (+ r 1))) ((>= r rows))
      (u8vector-set! rv r 0))
    #t))

(define (surface-with-clip! surf x y w h thunk)
  ;; Intersects [x, x+w) x [y, y+h) with current clip rect; unwind-safe without dynamic-wind (INV-F1).
  (assert-surface 'surface-with-clip! surf)
  (assert-exact-int 'surface-with-clip! x)
  (assert-exact-int 'surface-with-clip! y)
  (assert-exact-int 'surface-with-clip! w)
  (assert-exact-int 'surface-with-clip! h)
  (unless (procedure? thunk)
    (raise-assertion-error 'surface-with-clip! (format #f "expected procedure, got ~s" thunk)))
  (let ((ox0 (surf-clip-x0 surf))
        (oy0 (surf-clip-y0 surf))
        (ox1 (surf-clip-x1 surf))
        (oy1 (surf-clip-y1 surf)))
    (let* ((nx0 (max ox0 (min ox1 x)))
           (ny0 (max oy0 (min oy1 y)))
           (nx1 (max nx0 (min ox1 (+ x (max 0 w)))))
           (ny1 (max ny0 (min oy1 (+ y (max 0 h))))))
      (set-surf-clip-x0! surf nx0)
      (set-surf-clip-y0! surf ny0)
      (set-surf-clip-x1! surf nx1)
      (set-surf-clip-y1! surf ny1)
      (call-with-eval-cleanup
        (lambda ()
          (set-surf-clip-x0! surf ox0)
          (set-surf-clip-y0! surf oy0)
          (set-surf-clip-x1! surf ox1)
          (set-surf-clip-y1! surf oy1))
        thunk))))

(define* (surface-set-cursor! surf row col #:key (visible? #t) (shape 'block))
  (assert-surface 'surface-set-cursor! surf)
  (assert-exact-int 'surface-set-cursor! row)
  (assert-exact-int 'surface-set-cursor! col)
  (unless (memq shape '(block bar underline))
    (raise-assertion-error 'surface-set-cursor!
                           (format #f "invalid cursor shape ~s" shape)))
  (let ((rows (surface-rows surf))
        (cols (surface-cols surf)))
    (set-surf-cursor-row! surf (if (> rows 0) (max 0 (min (- rows 1) row)) 0))
    (set-surf-cursor-col! surf (if (> cols 0) (max 0 (min (- cols 1) col)) 0))
    (set-surf-cursor-visible?! surf (and visible? #t))
    (set-surf-cursor-shape! surf shape)
    #t))

(define (grid-attach-combining! grid row col utf8-bv)
  ;; Appends zero-width combining bytes onto the lead cell of the cluster at (row, col).
  (let* ((cols (sg-cols grid))
         (base (* row cols))
         (cps (sg-cps grid))
         (ws (sg-widths grid))
         (lead-c (grid-find-lead-col ws base col))
         (target-idx (+ base lead-c))
         (cur-cp (u32vector-ref cps target-idx))
         (base-bv (cond
                   ((= cur-cp %cell-wide-cont) #vu8(32))
                   ((not (= (logand cur-cp %cell-cluster-bit) 0))
                    (vector-ref (sg-clusters grid) (logand cur-cp %cell-cluster-mask)))
                   (else (encode-cp-utf8 cur-cp))))
         (blen (bytevector-length base-bv))
         (alen (bytevector-length utf8-bv))
         (merged (make-bytevector (+ blen alen))))
    (bytevector-copy! base-bv 0 merged 0 blen)
    (bytevector-copy! utf8-bv 0 merged blen alen)
    (u32vector-set! cps target-idx (grid-intern-cluster! grid merged))
    (grid-invalidate-row! grid row)))

(define (surface-put-cluster-raw! surf row col width cp-or-bv style)
  ;; Internal unchecked writer assuming row in [clip-y0, clip-y1) and col in [clip-x0, clip-x1).
  (let* ((g (surface-back surf))
         (cols (sg-cols g))
         (base (* row cols))
         (cx0 (surf-clip-x0 surf))
         (cx1 (surf-clip-x1 surf))
         (cps (sg-cps g))
         (sts (sg-styles g))
         (ws (sg-widths g)))
    (cond
     ((= width 0)
      ;; Standalone zero-width combining mark attaches to preceding cell in active clip row.
      (when (and (> col cx0) (bytevector? cp-or-bv) (clean-cluster-bv? cp-or-bv))
        (grid-attach-combining! g row (- col 1) cp-or-bv))
      0)
     ((= width 1)
      (let ((idx (+ base col))
            (val (if (bytevector? cp-or-bv)
                     (grid-intern-at-cell! g (+ base col) cp-or-bv)
                     cp-or-bv)))
        (grid-heal-cell! g row col style)
        (u32vector-set! cps idx val)
        (u64vector-set! sts idx style)
        (u8vector-set! ws idx 1)
        (grid-invalidate-row! g row)
        1))
     (else
      ;; Generalized multi-column cluster (width >= 2).
      (if (or (> width 255) (> (+ col width) cx1))
          ;; INV-TTY2: cluster would cross right clip boundary or exceed u8 width -> fill safe spaces.
          (begin
            (do ((c col (+ c 1))) ((>= c cx1))
              (let ((cidx (+ base c)))
                (grid-heal-cell! g row c style)
                (u32vector-set! cps cidx %space-cp)
                (u64vector-set! sts cidx style)
                (u8vector-set! ws cidx 1)))
            (grid-invalidate-row! g row)
            (- cx1 col))
          (let ((idx (+ base col))
                (val (if (bytevector? cp-or-bv)
                         (grid-intern-at-cell! g (+ base col) cp-or-bv)
                         cp-or-bv)))
            (do ((k 0 (+ k 1))) ((>= k width))
              (grid-heal-cell! g row (+ col k) style))
            (u32vector-set! cps idx val)
            (u64vector-set! sts idx style)
            (u8vector-set! ws idx width)
            (do ((k 1 (+ k 1))) ((>= k width))
              (let ((cidx (+ idx k)))
                (u32vector-set! cps cidx %cell-wide-cont)
                (u64vector-set! sts cidx style)
                (u8vector-set! ws cidx 0)))
            (grid-invalidate-row! g row)
            width))))))

(define* (surface-put-cluster! surf row col width cp-or-bv #:optional (style %default-style))
  (assert-surface 'surface-put-cluster! surf)
  (assert-exact-int 'surface-put-cluster! row)
  (assert-exact-int 'surface-put-cluster! col)
  (assert-style 'surface-put-cluster! style)
  (unless (and (integer? width) (exact? width) (>= width 0) (<= width 255))
    (raise-assertion-error 'surface-put-cluster!
                           (format #f "expected width in [0, 255], got ~s" width)))
  (let ((payload
         (cond
          ((integer? cp-or-bv)
           (unless (safe-cell-scalar? cp-or-bv)
             (raise-assertion-error 'surface-put-cluster!
                                    (format #f "unsafe or invalid scalar codepoint ~s" cp-or-bv)))
           (if (= width 0)
               (encode-cp-utf8 cp-or-bv)
               cp-or-bv))
          ((bytevector? cp-or-bv)
           (unless (clean-cluster-bv? cp-or-bv)
             (raise-assertion-error 'surface-put-cluster!
                                    "cluster bytevector must be non-empty valid UTF-8 without C0/DEL/C1 controls"))
           cp-or-bv)
          (else
           (raise-assertion-error 'surface-put-cluster!
                                  (format #f "expected scalar codepoint or UTF-8 bytevector, got ~s" cp-or-bv))))))
    (let ((cy0 (surf-clip-y0 surf))
          (cy1 (surf-clip-y1 surf))
          (cx0 (surf-clip-x0 surf))
          (cx1 (surf-clip-x1 surf)))
      (if (and (>= row cy0) (< row cy1) (>= col cx0) (< col cx1))
          (surface-put-cluster-raw! surf row col width payload style)
          0))))

(define (ensure-scan-scratch! surf required-words)
  (let ((buf (surf-scan-scratch surf)))
    (if (>= (u32vector-length buf) required-words)
        buf
        (let* ((new-len (let lp ((n (max 512 (* (u32vector-length buf) 2))))
                          (if (>= n required-words) n (lp (* n 2)))))
               (nbuf (make-u32vector new-len 0)))
          (set-surf-scan-scratch! surf nbuf)
          nbuf))))

(define (utf8-cluster-starts-with-control? bv start-off blen cp)
  (if (= cp #xffffffff)
      (let ((b0 (bytevector-u8-ref bv start-off)))
        (or (< b0 #x20)
            (= b0 #x7f)
            (and (= b0 #xc2)
                 (> blen 1)
                 (let ((b1 (bytevector-u8-ref bv (+ start-off 1))))
                   (and (>= b1 #x80) (<= b1 #x9f))))))
      (terminal-control-cp? cp)))

(define* (surface-draw-utf8! surf x y bv #:optional (style %default-style)
                             #:key (off 0) (len (- (bytevector-length bv) off)) (max-cols #f))
  (assert-surface 'surface-draw-utf8! surf)
  (assert-exact-int 'surface-draw-utf8! x)
  (assert-exact-int 'surface-draw-utf8! y)
  (assert-style 'surface-draw-utf8! style)
  (when max-cols (assert-exact-int 'surface-draw-utf8! max-cols))
  (let* ((slice-len (validate-bv-slice 'surface-draw-utf8! bv off len))
         (cy0 (surf-clip-y0 surf))
         (cy1 (surf-clip-y1 surf))
         (cx0 (surf-clip-x0 surf))
         (cx1 (surf-clip-x1 surf))
         (col-limit (if max-cols (min cx1 (+ x (max 0 max-cols))) cx1)))
    (if (or (< y cy0) (>= y cy1) (<= slice-len 0) (>= cx0 col-limit) (>= x col-limit))
        0
        (let* ((scratch (let scan-lp ((buf (surf-scan-scratch surf)))
                          (let ((rc (gm-utf8-scan-clusters! bv off slice-len buf)))
                            (if (< rc 0)
                                (scan-lp (ensure-scan-scratch! surf (- rc)))
                                (cons rc buf)))))
               (n (car scratch))
               (buf (cdr scratch)))
          (let loop ((i 0) (col x))
            (if (or (>= i n) (>= col col-limit))
                (- col x)
                (let* ((w0 (* i 4))
                       (rel-b (u32vector-ref buf w0))
                       (blen  (u32vector-ref buf (+ w0 1)))
                       (raw-cw (u32vector-ref buf (+ w0 2)))
                       (raw-cp (u32vector-ref buf (+ w0 3)))
                       (ctrl? (utf8-cluster-starts-with-control? bv (+ off rel-b) blen raw-cp))
                       (cw (if ctrl? 1 raw-cw))
                       (cp (if ctrl? %space-cp raw-cp)))
                  (cond
                   ((= cw 0)
                    (when (and (>= col cx0) (< col col-limit))
                      (let ((cbv (sanitize-utf8-cluster-slice bv (+ off rel-b) blen)))
                        (surface-put-cluster-raw! surf y col 0 cbv style)))
                    (loop (+ i 1) col))
                   ((<= (+ col cw) cx0)
                    ;; Completely left of clip region.
                    (loop (+ i 1) (+ col cw)))
                   ((< col cx0)
                    ;; Multi-column cluster straddles left clip boundary: paint spaces inside [cx0, col-limit).
                    (let ((stop (min (+ col cw) col-limit)))
                      (do ((c cx0 (+ c 1))) ((>= c stop))
                        (surface-put-cluster-raw! surf y c 1 %space-cp style))
                      (loop (+ i 1) stop)))
                   ((and (>= cw 2) (> (+ col cw) col-limit))
                    ;; Multi-column cluster would exceed max-cols or right clip edge: stop cleanly.
                    (- col x))
                   ((> cw 255)
                    (do ((c col (+ c 1))) ((>= c (+ col cw)))
                      (surface-put-cluster-raw! surf y c 1 %space-cp style))
                    (loop (+ i 1) (+ col cw)))
                   (else
                    (let ((payload (if (= cp #xffffffff)
                                       (sanitize-utf8-cluster-slice bv (+ off rel-b) blen)
                                       cp)))
                      (surface-put-cluster-raw! surf y col cw payload style)
                      (loop (+ i 1) (+ col cw))))))))))))

(define (string-cluster-starts-with-control? str start-idx cp)
  (if (= cp #xffffffff)
      (terminal-control-cp? (char->integer (string-ref str start-idx)))
      (terminal-control-cp? cp)))

(define (sanitize-string-cluster s)
  (let ((len (string-length s)))
    (if (let lp ((i 0))
          (cond
           ((>= i len) #f)
           ((terminal-control-cp? (char->integer (string-ref s i))) #t)
           (else (lp (+ i 1)))))
        (let ((out (string-copy s)))
          (do ((i 0 (+ i 1))) ((>= i len))
            (when (terminal-control-cp? (char->integer (string-ref out i)))
              (string-set! out i #\space)))
          (string->utf8 out))
        (string->utf8 s))))

(define (ascii-printable-slice? str start end)
  (let lp ((i start))
    (if (>= i end)
        #t
        (let ((cp (char->integer (string-ref str i))))
          (if (and (>= cp 32) (< cp 127))
              (lp (+ i 1))
              #f)))))

(define* (surface-draw-string! surf x y str #:optional (style %default-style)
                               #:key (start 0) (end (string-length str)) (max-cols #f))
  (assert-surface 'surface-draw-string! surf)
  (assert-exact-int 'surface-draw-string! x)
  (assert-exact-int 'surface-draw-string! y)
  (assert-style 'surface-draw-string! style)
  (when max-cols (assert-exact-int 'surface-draw-string! max-cols))
  (unless (string? str)
    (raise-assertion-error 'surface-draw-string! (format #f "expected string, got ~s" str)))
  (let ((slen (string-length str)))
    (unless (and (integer? start) (exact? start) (>= start 0)
                 (integer? end) (exact? end) (<= start end) (<= end slen))
      (raise-assertion-error 'surface-draw-string!
                             (format #f "invalid string slice [~s, ~s) for length ~a" start end slen))))
  (let* ((cy0 (surf-clip-y0 surf))
         (cy1 (surf-clip-y1 surf))
         (cx0 (surf-clip-x0 surf))
         (cx1 (surf-clip-x1 surf))
         (col-limit (if max-cols (min cx1 (+ x (max 0 max-cols))) cx1)))
    (cond
     ((or (< y cy0) (>= y cy1) (>= start end) (>= cx0 col-limit) (>= x col-limit))
      0)
     ((ascii-printable-slice? str start end)
      ;; Pure printable-ASCII fast path: 1 column per char, preserves INV-TTY2 healing.
      (let ((avail (min (- end start) (- col-limit x))))
        (if (<= avail 0)
            0
            (let ((c-start (max x cx0))
                  (c-end (+ x avail)))
              (when (< c-start c-end)
                (let* ((g (surface-back surf))
                       (base (* y (sg-cols g)))
                       (cps (sg-cps g))
                       (sts (sg-styles g))
                       (ws (sg-widths g)))
                  (let lp ((col c-start) (si (+ start (- c-start x))))
                    (when (< col c-end)
                      (let ((idx (+ base col)))
                        (when (not (= (u8vector-ref ws idx) 1))
                          (grid-heal-cell! g y col style))
                        (u32vector-set! cps idx (char->integer (string-ref str si)))
                        (u64vector-set! sts idx style)
                        (u8vector-set! ws idx 1))
                      (lp (+ col 1) (+ si 1))))
                  (grid-invalidate-row! g y)))
              avail))))
     (else
      (let* ((scratch (let scan-lp ((buf (surf-scan-scratch surf)))
                        (let ((rc (gm-string-scan-clusters! str start end buf)))
                          (if (< rc 0)
                              (scan-lp (ensure-scan-scratch! surf (- rc)))
                              (cons rc buf)))))
             (n (car scratch))
             (buf (cdr scratch)))
        (let loop ((i 0) (col x))
          (if (or (>= i n) (>= col col-limit))
              (- col x)
              (let* ((w0 (* i 4))
                     (rel-c (u32vector-ref buf w0))
                     (clen  (u32vector-ref buf (+ w0 1)))
                     (raw-cw (u32vector-ref buf (+ w0 2)))
                     (raw-cp (u32vector-ref buf (+ w0 3)))
                     (ctrl? (string-cluster-starts-with-control? str (+ start rel-c) raw-cp))
                     (cw (if ctrl? 1 raw-cw))
                     (cp (if ctrl? %space-cp raw-cp)))
                (cond
                 ((= cw 0)
                  (when (and (>= col cx0) (< col col-limit))
                    (let ((cbv (sanitize-string-cluster
                                (substring str (+ start rel-c) (+ start rel-c clen)))))
                      (surface-put-cluster-raw! surf y col 0 cbv style)))
                  (loop (+ i 1) col))
                 ((<= (+ col cw) cx0)
                  (loop (+ i 1) (+ col cw)))
                 ((< col cx0)
                  (let ((stop (min (+ col cw) col-limit)))
                    (do ((c cx0 (+ c 1))) ((>= c stop))
                      (surface-put-cluster-raw! surf y c 1 %space-cp style))
                    (loop (+ i 1) stop)))
                 ((and (>= cw 2) (> (+ col cw) col-limit))
                  (- col x))
                 ((> cw 255)
                  (do ((c col (+ c 1))) ((>= c (+ col cw)))
                    (surface-put-cluster-raw! surf y c 1 %space-cp style))
                  (loop (+ i 1) (+ col cw)))
                 (else
                  (let ((payload (if (= cp #xffffffff)
                                     (sanitize-string-cluster
                                      (substring str (+ start rel-c) (+ start rel-c clen)))
                                     cp)))
                    (surface-put-cluster-raw! surf y col cw payload style)
                    (loop (+ i 1) (+ col cw)))))))))))))

(define (assert-width1-fill-cp who cp)
  (let ((code (cond
               ((char? cp) (char->integer cp))
               ((and (integer? cp) (exact? cp)) cp)
               (else
                (raise-assertion-error who (format #f "expected char or codepoint, got ~s" cp))))))
    (unless (and (safe-cell-scalar? code) (= (gm-unicode-char-width code) 1))
      (raise-assertion-error who
                             (format #f "fill codepoint must be safe width-1 scalar, got ~s" cp)))
    code))

(define* (surface-fill-rect! surf x y w h #:optional (cp %space-cp) (style %default-style))
  (assert-surface 'surface-fill-rect! surf)
  (assert-exact-int 'surface-fill-rect! x)
  (assert-exact-int 'surface-fill-rect! y)
  (assert-exact-int 'surface-fill-rect! w)
  (assert-exact-int 'surface-fill-rect! h)
  (assert-style 'surface-fill-rect! style)
  (let* ((y0 (max (surf-clip-y0 surf) y))
         (y1 (min (surf-clip-y1 surf) (+ y (max 0 h))))
         (x0 (max (surf-clip-x0 surf) x))
         (x1 (min (surf-clip-x1 surf) (+ x (max 0 w))))
         (code (assert-width1-fill-cp 'surface-fill-rect! cp)))
    (when (and (< x0 x1) (< y0 y1))
      (let* ((g (surface-back surf))
             (cols (sg-cols g))
             (cps (sg-cps g))
             (sts (sg-styles g))
             (ws (sg-widths g)))
        (do ((r y0 (+ r 1))) ((>= r y1))
          (let ((base (* r cols)))
            (do ((c x0 (+ c 1))) ((>= c x1))
              (let ((idx (+ base c)))
                (when (not (= (u8vector-ref ws idx) 1))
                  (grid-heal-cell! g r c style))
                (u32vector-set! cps idx code)
                (u64vector-set! sts idx style)
                (u8vector-set! ws idx 1)))
            (grid-invalidate-row! g r)))))
    #t))

(define* (surface-draw-hline! surf x y len #:optional (cp #\─) (style %default-style))
  (assert-surface 'surface-draw-hline! surf)
  (assert-exact-int 'surface-draw-hline! len)
  (let ((code (assert-width1-fill-cp 'surface-draw-hline! cp)))
    (surface-fill-rect! surf x y (max 0 len) 1 code style)))

(define* (surface-draw-vline! surf x y len #:optional (cp #\│) (style %default-style))
  (assert-surface 'surface-draw-vline! surf)
  (assert-exact-int 'surface-draw-vline! len)
  (let ((code (assert-width1-fill-cp 'surface-draw-vline! cp)))
    (surface-fill-rect! surf x y 1 (max 0 len) code style)))

(define (box-glyphs kind)
  (case kind
    ((single)  (vector #x250c #x2510 #x2514 #x2518 #x2500 #x2502)) ;; ┌ ┐ └ ┘ ─ │
    ((rounded) (vector #x256d #x256e #x2570 #x256f #x2500 #x2502)) ;; ╭ ╮ ╰ ╯ ─ │
    ((double)  (vector #x2554 #x2557 #x255a #x255d #x2550 #x2551)) ;; ╔ ╗ ╚ ╝ ═ ║
    ((heavy)   (vector #x250f #x2513 #x2517 #x251b #x2501 #x2503)) ;; ┏ ┓ ┗ ┛ ━ ┃
    ((ascii)   (vector #x2b   #x2b   #x2b   #x2b   #x2d   #x7c))   ;; + + + + - |
    (else (raise-assertion-error 'surface-draw-box!
                                 (format #f "unknown box style ~s" kind)))))

(define* (surface-draw-box! surf x y w h #:optional (style %default-style)
                            #:key (kind 'single) (title #f) (title-style style))
  (assert-surface 'surface-draw-box! surf)
  (when (and (>= w 2) (>= h 2))
    (let* ((gs (box-glyphs kind))
           (tl (vector-ref gs 0)) (tr (vector-ref gs 1))
           (bl (vector-ref gs 2)) (br (vector-ref gs 3))
           (hz (vector-ref gs 4)) (vt (vector-ref gs 5))
           (x2 (+ x w -1))
           (y2 (+ y h -1)))
      (surface-put-cluster! surf y x 1 tl style)
      (surface-put-cluster! surf y x2 1 tr style)
      (surface-put-cluster! surf y2 x 1 bl style)
      (surface-put-cluster! surf y2 x2 1 br style)
      (when (> w 2)
        (surface-draw-hline! surf (+ x 1) y (- w 2) hz style)
        (surface-draw-hline! surf (+ x 1) y2 (- w 2) hz style))
      (when (> h 2)
        (surface-draw-vline! surf x (+ y 1) (- h 2) vt style)
        (surface-draw-vline! surf x2 (+ y 1) (- h 2) vt style))
      (when (and (string? title) (> (string-length title) 0) (> w 4))
        (surface-draw-string! surf (+ x 2) y title title-style #:max-cols (- w 4))))))

(define (surface-blit-front-rect! surf x y w h)
  ;; Fast C-speed memcpy of an unchanged opaque rectangle from committed front -> back.
  ;; Preserves INV-TTY2 boundary healing and re-interns multi-scalar clusters when present.
  (assert-surface 'surface-blit-front-rect! surf)
  (assert-exact-int 'surface-blit-front-rect! x)
  (assert-exact-int 'surface-blit-front-rect! y)
  (assert-exact-int 'surface-blit-front-rect! w)
  (assert-exact-int 'surface-blit-front-rect! h)
  (if (not (surface-front-valid? surf))
      #f
      (let* ((y0 (max (surf-clip-y0 surf) y))
             (y1 (min (surf-clip-y1 surf) (+ y (max 0 h))))
             (x0 (max (surf-clip-x0 surf) x))
             (x1 (min (surf-clip-x1 surf) (+ x (max 0 w)))))
        (when (and (< x0 x1) (< y0 y1))
          (let* ((front (surface-front surf))
                 (back (surface-back surf))
                 (cols (sg-cols back))
                 (span (- x1 x0))
                 (fcps (sg-cps front)) (bcps (sg-cps back))
                 (fsts (sg-styles front)) (bsts (sg-styles back))
                 (fws (sg-widths front)) (bws (sg-widths back))
                 (fcnt (sg-cluster-count front))
                 (fcl (sg-clusters front))
                 (frh (sg-row-hashes front)) (brh (sg-row-hashes back))
                 (frv (sg-row-hashes-valid front)) (brv (sg-row-hashes-valid back))
                 (full-row? (and (= x0 0) (= x1 cols))))
            (do ((r y0 (+ r 1))) ((>= r y1))
              (let* ((base (* r cols))
                     (i0 (+ base x0))
                     (i1 (+ base x1)))
                (when (not (= (u8vector-ref bws i0) 1))
                  (grid-heal-cell! back r x0 %default-style))
                (when (not (= (u8vector-ref bws (- i1 1)) 1))
                  (grid-heal-cell! back r (- x1 1) %default-style))
                (bytevector-copy! fcps (* i0 4) bcps (* i0 4) (* span 4))
                (bytevector-copy! fsts (* i0 8) bsts (* i0 8) (* span 8))
                (bytevector-copy! fws  i0       bws  i0       span)
                ;; Heal if front slice cut through a multi-column cluster at x0 or x1-1.
                (when (= (u8vector-ref bws i0) 0)
                  (let lp ((k i0))
                    (when (and (< k i1) (= (u8vector-ref bws k) 0))
                      (u32vector-set! bcps k %space-cp)
                      (u8vector-set! bws k 1)
                      (lp (+ k 1)))))
                (let ((rw (u8vector-ref bws (- i1 1))))
                  (when (and (>= rw 2) (> (+ (- x1 1) rw) x1))
                    (u32vector-set! bcps (- i1 1) %space-cp)
                    (u8vector-set! bws (- i1 1) 1)))
                (when (> fcnt 0)
                  (do ((idx i0 (+ idx 1))) ((>= idx i1))
                    (let ((cp (u32vector-ref bcps idx)))
                      (when (and (not (= cp %cell-wide-cont))
                                 (not (= (logand cp %cell-cluster-bit) 0)))
                        (u32vector-set! bcps idx
                                        (grid-intern-cluster!
                                         back (vector-ref fcl (logand cp %cell-cluster-mask))))))))
                (if (and full-row? (= (u8vector-ref frv r) 1))
                    (begin
                      (u64vector-set! brh r (u64vector-ref frh r))
                      (u8vector-set! brv r 1))
                    (grid-invalidate-row! back r))))))
        #t)))

(define (surface-commit-back-to-front! surf)
  ;; Copies back grid + live clusters into front grid and records committed cursor state.
  ;; Leaves back grid intact for partial dirty-rect Draw passes.
  (assert-surface 'surface-commit-back-to-front! surf)
  (let* ((b (surface-back surf))
         (f (surface-front surf))
         (rows (sg-rows b))
         (cols (sg-cols b))
         (n (* rows cols))
         (bcps (sg-cps b)) (fcps (sg-cps f))
         (bsts (sg-styles b)) (fsts (sg-styles f))
         (bws (sg-widths b)) (fws (sg-widths f))
         (brh (sg-row-hashes b)) (frh (sg-row-hashes f))
         (brv (sg-row-hashes-valid b)) (frv (sg-row-hashes-valid f))
         (bcnt (sg-cluster-count b))
         (bcl (sg-clusters b)))
    (bytevector-copy! bcps 0 fcps 0 (* n 4))
    (bytevector-copy! bsts 0 fsts 0 (* n 8))
    (bytevector-copy! bws 0 fws 0 n)
    (bytevector-copy! brh 0 frh 0 (* rows 8))
    (bytevector-copy! brv 0 frv 0 rows)
    (let ((fcl (sg-clusters f)))
      (when (or (< (vector-length fcl) bcnt)
                (> (vector-length fcl) (max 16 (* 2 (vector-length bcl)))))
        (set! fcl (make-vector (vector-length bcl) #f))
        (set-sg-clusters! f fcl))
      (let ((old-fcnt (sg-cluster-count f)))
        (do ((i 0 (+ i 1))) ((>= i bcnt))
          (vector-set! fcl i (vector-ref bcl i)))
        (do ((i bcnt (+ i 1))) ((>= i old-fcnt))
          (vector-set! fcl i #f)))
      (set-sg-cluster-count! f bcnt))
    (set-surf-front-cursor-row! surf (surface-cursor-row surf))
    (set-surf-front-cursor-col! surf (surface-cursor-col surf))
    (set-surf-front-cursor-visible?! surf (surface-cursor-visible? surf))
    (set-surf-front-cursor-shape! surf (surface-cursor-shape surf))
    (set-surf-front-valid?! surf #t)
    (set-surf-commit-epoch! surf (+ (surface-commit-epoch surf) 1))
    #t))

;;; ============================================================================
;;; 4. Golden Inspection & Structural Invariants
;;; ============================================================================

(define (surface-pick-grid surf buffer)
  (case buffer
    ((back) (surface-back surf))
    ((front) (surface-front surf))
    (else (raise-assertion-error 'surface-pick-grid
                                 (format #f "expected 'back or 'front, got ~s" buffer)))))

(define* (surface-cell-string surf row col #:key (buffer 'back))
  (assert-surface 'surface-cell-string surf)
  (let* ((g (surface-pick-grid surf buffer))
         (idx (+ (* row (sg-cols g)) col)))
    (utf8->string (surface-grid-cell-bytes g idx))))

(define* (surface-cell-style surf row col #:key (buffer 'back))
  (assert-surface 'surface-cell-style surf)
  (let* ((g (surface-pick-grid surf buffer))
         (idx (+ (* row (sg-cols g)) col)))
    (u64vector-ref (sg-styles g) idx)))

(define* (surface-cell-width surf row col #:key (buffer 'back))
  (assert-surface 'surface-cell-width surf)
  (let* ((g (surface-pick-grid surf buffer))
         (idx (+ (* row (sg-cols g)) col)))
    (u8vector-ref (sg-widths g) idx)))

(define* (surface-row-style-spans surf row #:key (buffer 'back))
  ;; Returns list of (start-col end-col style) runs covering row.
  (assert-surface 'surface-row-style-spans surf)
  (let* ((g (surface-pick-grid surf buffer))
         (cols (sg-cols g))
         (base (* row cols))
         (sts (sg-styles g)))
    (if (= cols 0)
        '()
        (let loop ((c 1) (s0 0) (st0 (u64vector-ref sts base)) (acc '()))
          (if (>= c cols)
              (reverse (cons (list s0 cols st0) acc))
              (let ((st (u64vector-ref sts (+ base c))))
                (if (= st st0)
                    (loop (+ c 1) s0 st0 acc)
                    (loop (+ c 1) c st (cons (list s0 c st0) acc)))))))))

(define* (surface->lines surf #:key (buffer 'back) (trim-trailing? #f))
  (assert-surface 'surface->lines surf)
  (let* ((g (surface-pick-grid surf buffer))
         (rows (sg-rows g))
         (cols (sg-cols g))
         (cps (sg-cps g))
         (ws (sg-widths g))
         (clusters (sg-clusters g)))
    (let rloop ((r 0) (acc '()))
      (if (>= r rows)
          (reverse acc)
          (let* ((base (* r cols))
                 (parts
                  (let cloop ((c 0) (ps '()))
                    (if (>= c cols)
                        (reverse ps)
                        (let* ((idx (+ base c))
                               (w (u8vector-ref ws idx)))
                          (if (= w 0)
                              (cloop (+ c 1) ps)
                              (let ((cp (u32vector-ref cps idx)))
                                (cloop (+ c 1)
                                       (cons (if (not (= (logand cp %cell-cluster-bit) 0))
                                                 (utf8->string (vector-ref clusters (logand cp %cell-cluster-mask)))
                                                 (string (integer->char cp)))
                                             ps))))))))
                 (line (apply string-append parts)))
            (rloop (+ r 1)
                   (cons (if trim-trailing? (string-trim-right line #\space) line) acc)))))))

(define (text-surface-check-invariants! surf)
  ;; Verifies INV-TTY2 wide-char lead/continuation pairing, cluster IDs, and bounds.
  (assert-surface 'text-surface-check-invariants! surf)
  (define (check-grid name g)
    (let* ((rows (sg-rows g))
           (cols (sg-cols g))
           (n (* rows cols))
           (cps (sg-cps g))
           (ws (sg-widths g))
           (ccnt (sg-cluster-count g))
           (cvec (sg-clusters g)))
      (unless (and (= rows (surface-rows surf))
                   (= cols (surface-cols surf))
                   (= (u32vector-length cps) n)
                   (= (u64vector-length (sg-styles g)) n)
                   (= (u8vector-length ws) n)
                   (= (u64vector-length (sg-row-hashes g)) rows)
                   (= (u8vector-length (sg-row-hashes-valid g)) rows)
                   (<= ccnt (vector-length cvec)))
        (raise-assertion-error 'text-surface-check-invariants!
                               (format #f "~a grid backing array length mismatch" name)))
      (do ((r 0 (+ r 1))) ((>= r rows))
        (let ((base (* r cols)))
          (do ((c 0 (+ c 1))) ((>= c cols))
            (let* ((idx (+ base c))
                   (cp (u32vector-ref cps idx))
                   (w (u8vector-ref ws idx)))
              (cond
               ((>= w 2)
                (when (> (+ c w) cols)
                  (raise-assertion-error 'text-surface-check-invariants!
                                         (format #f "~a multi-col lead width=~a overflows row at (~a, ~a)" name w r c)))
                (do ((k 1 (+ k 1))) ((>= k w))
                  (when (or (not (= (u8vector-ref ws (+ idx k)) 0))
                            (not (= (u32vector-ref cps (+ idx k)) %cell-wide-cont)))
                    (raise-assertion-error 'text-surface-check-invariants!
                                           (format #f "~a broken multi-col continuation at (~a, ~a)+~a" name r c k)))))
               ((= w 0)
                (let* ((lead-c (if (> c 0) (grid-find-lead-col ws base c) 0))
                       (lead-w (u8vector-ref ws (+ base lead-c))))
                  (when (or (= c 0)
                            (< lead-w 2)
                            (>= c (+ lead-c lead-w))
                            (not (= cp %cell-wide-cont)))
                    (raise-assertion-error 'text-surface-check-invariants!
                                           (format #f "~a orphaned wide-char continuation at (~a, ~a)" name r c)))))
               ((= w 1)
                (when (= cp %cell-wide-cont)
                  (raise-assertion-error 'text-surface-check-invariants!
                                         (format #f "~a width=1 cell holds wide-cont sentinel at (~a, ~a)" name r c))))
               (else
                (raise-assertion-error 'text-surface-check-invariants!
                                       (format #f "~a invalid cell width ~a at (~a, ~a)" name w r c))))
              (when (not (= cp %cell-wide-cont))
                (if (not (= (logand cp %cell-cluster-bit) 0))
                    (let ((cid (logand cp %cell-cluster-mask)))
                      (unless (and (< cid ccnt) (clean-cluster-bv? (vector-ref cvec cid)))
                        (raise-assertion-error 'text-surface-check-invariants!
                                               (format #f "~a invalid or unsafe cluster id ~a at (~a, ~a)" name cid r c))))
                    (unless (safe-cell-scalar? cp)
                      (raise-assertion-error 'text-surface-check-invariants!
                                             (format #f "~a unsafe scalar cp=~s at (~a, ~a)" name cp r c)))))))))))
  (check-grid 'back (surface-back surf))
  (when (surface-front-valid? surf)
    (check-grid 'front (surface-front surf)))
  #t)
