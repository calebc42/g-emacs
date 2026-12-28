;;; guixmacs --- Foundation Composable Widget Library (M2C-2 Step 4)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Jetpack Compose-style foundation widgets over M2B Compose runtime
;;; and M2C-2 Modifier.Node / single-pass LayoutNode engine:
;;;   - Layout, Box, Row, Column, Spacer
;;;   - Text (UAX #29 multi-column scan, hard newlines, soft-wrap, clip/ellipsis)
;;;   - Divider, SplitPane, Overlay, SubcomposeLayout
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers
;;;   - INV-TTY2: Never tear multi-column (width >= 2) grapheme clusters
;;;   - INV-LAY1/2/3: Memoized measure-policy/draw-fn/modifier, split layout vs
;;;                   paint updaters, bounded SubcomposeLayout pool & local capture
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs ui foundation)
  #:use-module (ice-9 atomic)
  #:use-module (srfi srfi-4)
  #:use-module (guixmacs kernel raw)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs compose runtime)
  #:use-module (guixmacs compose macros)
  #:use-module (guixmacs ui design)
  #:use-module (guixmacs tty surface)
  #:use-module (guixmacs ui modifier)
  #:use-module (guixmacs ui layout)
  #:export (;; Pure UAX #29 text layout & measurement
            <text-line>
            text-line?
            text-line-start
            text-line-end
            text-line-width
            text-line-ellipsis?
            <text-layout>
            text-layout?
            text-layout-lines
            text-layout-width
            text-layout-height
            text-layout-did-overflow?
            string-display-width
            measure-and-wrap-text
            ;; Foundation composable widgets
            Layout
            Box
            Row
            Column
            Spacer
            Text
            Divider
            SplitPane
            Overlay
            SubcomposeLayout))

;;; Save modifier constructors before defining widgets / local names.
(define %mod-chain modifier)
(define %mod-z-index z-index)
(define %mod-align align)

;;; ============================================================================
;;; 1. Validation & UAX #29 Cluster Scanning / Text Layout Engine
;;; ============================================================================

(define %valid-box-alignments
  '(top-start top-center top-end
    center-start center center-end
    bottom-start bottom-center bottom-end
    left right top bottom start end))

(define %valid-flex-arrangements
  '(start center end space-between space-around space-evenly))

(define %valid-row-cross-alignments
  '(start center end top bottom stretch))

(define %valid-col-cross-alignments
  '(start center end left right stretch))

(define %valid-text-alignments
  '(left center right start end))

(define %valid-overflows
  '(clip ellipsis))

(define (assert-nonneg-int who val)
  (unless (and (integer? val) (exact? val) (>= val 0))
    (raise-assertion-error who (format #f "expected non-negative exact integer, got ~s" val))))

(define (assert-exact-int who val)
  (unless (and (integer? val) (exact? val))
    (raise-assertion-error who (format #f "expected exact integer, got ~s" val))))

(define (assert-finite-real who val)
  (unless (and (real? val) (finite? val))
    (raise-assertion-error who (format #f "expected finite real number, got ~s" val))))

(define (assert-modifier who mod)
  (unless (or (not mod) (modifier? mod) (modifier-element? mod))
    (raise-assertion-error who (format #f "expected #f, <modifier>, or <modifier-element>, got ~s" mod))))

(define (valid-style-spec? val)
  (or (not val) (style? val) (symbol? val) (procedure? val)))

(define (assert-style-spec who val)
  (unless (valid-style-spec? val)
    (raise-assertion-error
     who (format #f "expected #f, packed style, face symbol, or 0-arg thunk, got ~s" val))))

(define (eval-paint-style who paint-style)
  (if (procedure? paint-style)
      (let ((st (paint-style)))
        (unless (style? st)
          (raise-assertion-error who (format #f "style thunk must return packed style, got ~s" st)))
        st)
      paint-style))

(define-inlinable (terminal-control-cp? cp)
  (or (< cp #x20) (and (>= cp #x7f) (<= cp #x9f))))

(define-inlinable (safe-unicode-scalar? cp)
  (and (integer? cp) (exact? cp)
       (>= cp 0) (<= cp #x10ffff)
       (not (and (>= cp #xd800) (<= cp #xdfff)))))

(define (resolve-width1-glyph who g default-char)
  (if (not g)
      (char->integer default-char)
      (let ((cp (cond
                 ((char? g) (char->integer g))
                 ((and (integer? g) (exact? g)) g)
                 (else
                  (raise-assertion-error who (format #f "expected #f, char, or codepoint, got ~s" g))))))
        (unless (and (safe-unicode-scalar? cp)
                     (not (terminal-control-cp? cp))
                     (= (gm-unicode-char-width cp) 1))
          (raise-assertion-error who (format #f "glyph must be safe width-1 scalar, got ~s" g)))
        cp)))

(define %max-pooled-scan-u32-len 16384) ;; 64 KiB (4,096 clusters) max retained pool buffer
(define-once %foundation-scan-scratch-atom (make-atomic-box (make-u32vector 256 0)))

(define (call-with-scanned-clusters str start end proc)
  ;; Thread/fiber-safe & bounded cluster scanner using atomic take/return pooling.
  ;; Zero dynamic-wind barriers (INV-F1); oversized buffers (> 64 KiB) are GC'd.
  (let* ((claimed (atomic-box-swap! %foundation-scan-scratch-atom #f))
         (active-buf (or claimed (make-u32vector 256 0))))
    (call-with-eval-cleanup
      (lambda ()
        (cond
         ((<= (u32vector-length active-buf) %max-pooled-scan-u32-len)
          (atomic-box-set! %foundation-scan-scratch-atom active-buf))
         ((and claimed (<= (u32vector-length claimed) %max-pooled-scan-u32-len))
          (atomic-box-set! %foundation-scan-scratch-atom claimed))))
      (lambda ()
        (let lp ((buf active-buf))
          (let ((rc (gm-string-scan-clusters! str start end buf)))
            (if (< rc 0)
                (let* ((need (max (* 2 (u32vector-length buf)) (- rc)))
                       (nbuf (make-u32vector need 0)))
                  (set! active-buf nbuf)
                  (lp nbuf))
                (proc rc buf))))))))

(define-inlinable (cluster-rel-char buf i)
  (u32vector-ref buf (* i 4)))

(define-inlinable (cluster-char-len buf i)
  (u32vector-ref buf (+ (* i 4) 1)))

(define (cluster-sanitized-width str p-start buf i)
  (let* ((w0 (* i 4))
         (rel-c (u32vector-ref buf w0))
         (raw-cw (u32vector-ref buf (+ w0 2)))
         (raw-cp (u32vector-ref buf (+ w0 3)))
         (ctrl? (if (= raw-cp #xffffffff)
                    (terminal-control-cp? (char->integer (string-ref str (+ p-start rel-c))))
                    (terminal-control-cp? raw-cp))))
    (if ctrl? 1 raw-cw)))

(define (cluster-space? str p-start buf i)
  (let* ((w0 (* i 4))
         (raw-cp (u32vector-ref buf (+ w0 3))))
    (if (= raw-cp 32)
        #t
        (and (= raw-cp #xffffffff)
             (= (u32vector-ref buf (+ w0 1)) 1)
             (char=? (string-ref str (+ p-start (u32vector-ref buf w0))) #\space)))))

(define (string-display-width str . rest)
  (unless (string? str)
    (raise-assertion-error 'string-display-width (format #f "expected string, got ~s" str)))
  (let* ((slen (string-length str))
         (start (if (pair? rest) (car rest) 0))
         (end (if (and (pair? rest) (pair? (cdr rest))) (cadr rest) slen)))
    (when (and (pair? rest) (pair? (cdr rest)) (pair? (cddr rest)))
      (raise-assertion-error 'string-display-width "expected 1 to 3 arguments"))
    (unless (and (integer? start) (exact? start) (>= start 0)
                 (integer? end) (exact? end) (<= start end) (<= end slen))
      (raise-assertion-error 'string-display-width
                             (format #f "invalid slice [~s, ~s) for length ~a" start end slen)))
    (if (>= start end)
        0
        (call-with-scanned-clusters
         str start end
         (lambda (n buf)
           (let lp ((i 0) (col 0))
             (if (>= i n)
                 col
                 (lp (+ i 1) (+ col (cluster-sanitized-width str start buf i))))))))))

(define-hot-record-type <text-line>
  (%make-text-line start end width ellipsis?)
  text-line?
  (start     text-line-start)
  (end       text-line-end)
  (width     text-line-width)
  (ellipsis? text-line-ellipsis?))

(define-hot-record-type <text-layout>
  (%make-text-layout lines width height did-overflow?)
  text-layout?
  (lines         text-layout-lines)
  (width         text-layout-width)
  (height        text-layout-height)
  (did-overflow? text-layout-did-overflow?))

(define (sum-cluster-widths str p-start buf n)
  (let lp ((i 0) (col 0))
    (if (>= i n)
        col
        (lp (+ i 1) (+ col (cluster-sanitized-width str p-start buf i))))))

(define (truncate-clusters-to-width str p-start buf n avail-w)
  ;; Stops at the FIRST cluster whose sanitized width would exceed avail-w.
  ;; Never tears a multi-column cluster and never skips past it to trailing zero-width marks.
  (let lp ((i 0) (col 0) (cur-end p-start))
    (if (>= i n)
        (values cur-end col #f)
        (let ((cw (cluster-sanitized-width str p-start buf i)))
          (if (> (+ col cw) avail-w)
              (values cur-end col #t)
              (let ((c-end (+ p-start (cluster-rel-char buf i) (cluster-char-len buf i))))
                (lp (+ i 1) (+ col cw) c-end)))))))

(define (find-paragraph-end str start slen)
  ;; Returns (values p-end next-start) splitting on #\newline (stripping preceding #\return).
  (let lp ((i start))
    (cond
     ((>= i slen)
      (let ((p-end (if (and (> i start) (char=? (string-ref str (- i 1)) #\return))
                       (- i 1)
                       i)))
        (values p-end #f)))
     ((char=? (string-ref str i) #\newline)
      (let ((p-end (if (and (> i start) (char=? (string-ref str (- i 1)) #\return))
                       (- i 1)
                       i)))
        (values p-end (+ i 1))))
     (else (lp (+ i 1))))))

(define (ellipsize-last-line text ln max-w)
  (if (text-line-ellipsis? ln)
      ln
      (let ((ls (text-line-start ln))
            (le (text-line-end ln))
            (lw (text-line-width ln)))
        (cond
         ((>= max-w %constraint-infinity)
          (%make-text-line ls le (+ lw 1) #t))
         ((= max-w 0)
          (%make-text-line ls ls 0 #f))
         ((<= (+ lw 1) max-w)
          (%make-text-line ls le (+ lw 1) #t))
         ((>= ls le)
          (%make-text-line ls ls 1 #t))
         (else
          (call-with-scanned-clusters
           text ls le
           (lambda (n buf)
             (call-with-values
               (lambda () (truncate-clusters-to-width text ls buf n (- max-w 1)))
               (lambda (e used-w _trunc?)
                 (%make-text-line ls e (+ used-w 1) #t))))))))))

(define* (measure-and-wrap-text text max-w
                                #:key
                                (soft-wrap? #f)
                                (overflow 'clip)
                                (max-lines #f)
                                (max-h %constraint-infinity))
  (unless (string? text)
    (raise-assertion-error 'measure-and-wrap-text (format #f "expected string, got ~s" text)))
  (assert-nonneg-int 'measure-and-wrap-text max-w)
  (assert-nonneg-int 'measure-and-wrap-text max-h)
  (unless (boolean? soft-wrap?)
    (raise-assertion-error 'measure-and-wrap-text (format #f "expected boolean soft-wrap?, got ~s" soft-wrap?)))
  (unless (memq overflow %valid-overflows)
    (raise-assertion-error 'measure-and-wrap-text (format #f "unknown overflow ~s" overflow)))
  (when max-lines
    (unless (and (integer? max-lines) (exact? max-lines) (>= max-lines 1))
      (raise-assertion-error 'measure-and-wrap-text
                             (format #f "max-lines must be #f or exact integer >= 1, got ~s" max-lines))))
  (let* ((slen (string-length text))
         (h-cap (if (< max-h %constraint-infinity) max-h #f))
         (eff-max-lines (cond
                         ((and max-lines h-cap) (min max-lines h-cap))
                         (max-lines max-lines)
                         (else h-cap))))
    (if (and eff-max-lines (= eff-max-lines 0))
        (%make-text-layout #() 0 0 (> slen 0))
        (let ((bounded-w? (< max-w %constraint-infinity))
              (emitted-rev '())
              (emitted-count 0)
              (did-overflow? #f)
              (vertical-overflow? #f))
          (define (push-line! ln)
            (set! emitted-rev (cons ln emitted-rev))
            (set! emitted-count (+ emitted-count 1)))
          (define (at-line-limit?)
            (and eff-max-lines (>= emitted-count eff-max-lines)))
          (define (skip-spaces str p-start buf n idx)
            (let lp ((k idx))
              (if (and (< k n) (cluster-space? str p-start buf k))
                  (lp (+ k 1))
                  k)))
          (define (layout-paragraph-nowrap! p-start p-end)
            (if (>= p-start p-end)
                (push-line! (%make-text-line p-start p-start 0 #f))
                (call-with-scanned-clusters
                 text p-start p-end
                 (lambda (n buf)
                   (let ((full-w (sum-cluster-widths text p-start buf n)))
                     (if (or (not bounded-w?) (<= full-w max-w))
                         (push-line! (%make-text-line p-start p-end full-w #f))
                         (begin
                           (set! did-overflow? #t)
                           (if (eq? overflow 'ellipsis)
                               (if (= max-w 0)
                                   (push-line! (%make-text-line p-start p-start 0 #f))
                                   (call-with-values
                                     (lambda () (truncate-clusters-to-width text p-start buf n (- max-w 1)))
                                     (lambda (e used-w _t?)
                                       (push-line! (%make-text-line p-start e (+ used-w 1) #t)))))
                               (call-with-values
                                 (lambda () (truncate-clusters-to-width text p-start buf n max-w))
                                 (lambda (e used-w _t?)
                                   (push-line! (%make-text-line p-start e used-w #f))))))))))))
          (define (layout-paragraph-wrap! p-start p-end)
            (cond
             ((>= p-start p-end)
              (push-line! (%make-text-line p-start p-start 0 #f)))
             ((= max-w 0)
              (set! did-overflow? #t)
              (push-line! (%make-text-line p-start p-start 0 #f)))
             (else
              (call-with-scanned-clusters
               text p-start p-end
               (lambda (n buf)
                  (let line-lp ((c0 0))
                    (when (< c0 n)
                      (if (at-line-limit?)
                          (set! vertical-overflow? #t)
                          (let ((cw0 (cluster-sanitized-width text p-start buf c0)))
                            (if (> cw0 max-w)
                                ;; Single cluster wider than max-w: emit without tearing or looping.
                                (let ((ch0 (+ p-start (cluster-rel-char buf c0))))
                                  (set! did-overflow? #t)
                                  (push-line! (if (eq? overflow 'ellipsis)
                                                  (%make-text-line ch0 ch0 1 #t)
                                                  (%make-text-line ch0 ch0 0 #f)))
                                  (line-lp (+ c0 1)))
                                (let ((line-start-ch (+ p-start (cluster-rel-char buf c0))))
                                  (let scan-lp ((i c0)
                                                (col 0)
                                                (has-sp? #f)
                                                (break-ch line-start-ch)
                                                (break-w 0)
                                                (sp-end-c c0)
                                                (in-sp? #f))
                                    (if (>= i n)
                                        (push-line! (%make-text-line line-start-ch p-end col #f))
                                        (let ((cw (cluster-sanitized-width text p-start buf i)))
                                          (if (<= (+ col cw) max-w)
                                              (if (cluster-space? text p-start buf i)
                                                  (if in-sp?
                                                      (scan-lp (+ i 1) (+ col cw)
                                                               has-sp? break-ch break-w (+ i 1) #t)
                                                      (scan-lp (+ i 1) (+ col cw)
                                                               #t (+ p-start (cluster-rel-char buf i))
                                                               col (+ i 1) #t))
                                                  (scan-lp (+ i 1) (+ col cw)
                                                           has-sp? break-ch break-w sp-end-c #f))
                                              ;; Exceeded max-w at cluster i.
                                              (cond
                                               ((cluster-space? text p-start buf i)
                                                (push-line! (%make-text-line
                                                             line-start-ch
                                                             (+ p-start (cluster-rel-char buf i))
                                                             col #f))
                                                (let ((nxt (skip-spaces text p-start buf n i)))
                                                  (when (< nxt n) (line-lp nxt))))
                                               ((and has-sp? (> break-w 0))
                                                (push-line! (%make-text-line line-start-ch break-ch break-w #f))
                                                (let ((nxt (skip-spaces text p-start buf n sp-end-c)))
                                                  (when (< nxt n) (line-lp nxt))))
                                               (has-sp?
                                                ;; Leading spaces before an overlong token: skip cleanly.
                                                (let ((nxt (skip-spaces text p-start buf n sp-end-c)))
                                                  (if (< nxt n)
                                                      (line-lp nxt)
                                                      (push-line! (%make-text-line line-start-ch p-end col #f)))))
                                               (else
                                                (push-line! (%make-text-line
                                                             line-start-ch
                                                             (+ p-start (cluster-rel-char buf i))
                                                             col #f))
                                                (line-lp i))))))))))))))))))
          ;; Walk paragraphs lazily up to eff-max-lines.
          (let para-lp ((p-start 0))
            (if (at-line-limit?)
                (set! vertical-overflow? #t)
                (call-with-values
                  (lambda () (find-paragraph-end text p-start slen))
                  (lambda (p-end next-start)
                    (if (and soft-wrap? bounded-w?)
                        (layout-paragraph-wrap! p-start p-end)
                        (layout-paragraph-nowrap! p-start p-end))
                    (when (and next-start (not vertical-overflow?))
                      (para-lp next-start))))))
          (when vertical-overflow?
            (set! did-overflow? #t)
            (when (and (eq? overflow 'ellipsis) (pair? emitted-rev))
              (set-car! emitted-rev (ellipsize-last-line text (car emitted-rev) max-w))))
          (let* ((ordered (reverse emitted-rev))
                 (vec (list->vector ordered))
                 (h (vector-length vec))
                 (w (let lp ((i 0) (mx 0))
                      (if (>= i h)
                          mx
                          (let ((lw (text-line-width (vector-ref vec i))))
                            (lp (+ i 1) (if (> lw mx) lw mx)))))))
            (%make-text-layout vec w h did-overflow?))))))

;;; ============================================================================
;;; 2. Per-Node Persistent State Helpers (Split Layout vs Paint Updates)
;;; ============================================================================

(define-hot-record-type <text-node-state>
  (%make-text-node-state text overflow soft-wrap? max-lines align-sym
                         style-val rev applied-layout-rev applied-paint-rev
                         cache-valid? cached-max-w cached-max-h cached-layout
                         measure-fn draw-fn)
  text-node-state?
  (text               tns-text               set-tns-text!)
  (overflow           tns-overflow           set-tns-overflow!)
  (soft-wrap?         tns-soft-wrap?         set-tns-soft-wrap?!)
  (max-lines          tns-max-lines          set-tns-max-lines!)
  (align-sym          tns-align              set-tns-align!)
  (style-val          tns-style              set-tns-style!)
  (rev                tns-rev                set-tns-rev!)
  (applied-layout-rev tns-applied-layout-rev set-tns-applied-layout-rev!)
  (applied-paint-rev  tns-applied-paint-rev  set-tns-applied-paint-rev!)
  (cache-valid?       tns-cache-valid?       set-tns-cache-valid?!)
  (cached-max-w       tns-cached-max-w       set-tns-cached-max-w!)
  (cached-max-h       tns-cached-max-h       set-tns-cached-max-h!)
  (cached-layout      tns-cached-layout      set-tns-cached-layout!)
  (measure-fn         tns-measure-fn         set-tns-measure-fn!)
  (draw-fn            tns-draw-fn            set-tns-draw-fn!))

(define (tns-next-rev! ts)
  (let ((n (+ (tns-rev ts) 1)))
    (set-tns-rev! ts n)
    n))

(define (text-compute-layout! ts mxw mxh)
  (if (and (tns-cache-valid? ts)
           (= mxw (tns-cached-max-w ts))
           (= mxh (tns-cached-max-h ts)))
      (tns-cached-layout ts)
      (let ((lay (measure-and-wrap-text (tns-text ts) mxw
                                        #:soft-wrap? (tns-soft-wrap? ts)
                                        #:overflow (tns-overflow ts)
                                        #:max-lines (tns-max-lines ts)
                                        #:max-h mxh)))
        (set-tns-cached-max-w! ts mxw)
        (set-tns-cached-max-h! ts mxh)
        (set-tns-cached-layout! ts lay)
        (set-tns-cache-valid?! ts #t)
        lay)))

(define (text-resolve-draw-layout ts w h)
  ;; Never mutates cached measure state during draw (unmeasured or shrunk-box safe).
  (if (tns-cache-valid? ts)
      (let ((lay (tns-cached-layout ts)))
        (if (and (<= (text-layout-width lay) w)
                 (<= (vector-length (text-layout-lines lay)) h))
            lay
            (measure-and-wrap-text (tns-text ts) w
                                   #:soft-wrap? (tns-soft-wrap? ts)
                                   #:overflow (tns-overflow ts)
                                   #:max-lines (tns-max-lines ts)
                                   #:max-h h)))
      (measure-and-wrap-text (tns-text ts) w
                             #:soft-wrap? (tns-soft-wrap? ts)
                             #:overflow (tns-overflow ts)
                             #:max-lines (tns-max-lines ts)
                             #:max-h h)))

(define (make-text-node-state)
  (let ((ts (%make-text-node-state "" 'clip #f #f 'left %default-style
                                    0 -1 -1
                                    #f -1 -1 #f
                                    #f #f)))
    (set-tns-measure-fn!
     ts
     (lambda (_node constraints)
       (let* ((mxw (constraints-max-w constraints))
              (mxh (constraints-max-h constraints))
              (lay (text-compute-layout! ts mxw mxh)))
         (pack-size (constrain-width constraints (text-layout-width lay))
                    (constrain-height constraints (text-layout-height lay))))))
    (set-tns-draw-fn!
     ts
     (lambda (_node surf cx cy w h)
       (when (and (> w 0) (> h 0))
         (let* ((eff-style (eval-paint-style 'Text (tns-style ts)))
                (lay (text-resolve-draw-layout ts w h))
                (txt (tns-text ts))
                (lines (text-layout-lines lay))
                (nlines (min (vector-length lines) h))
                (al (tns-align ts)))
           (do ((r 0 (+ r 1))) ((>= r nlines))
             (let* ((ln (vector-ref lines r))
                    (ls (text-line-start ln))
                    (le (text-line-end ln))
                    (lw (text-line-width ln))
                    (el? (text-line-ellipsis? ln))
                    (dx (case al
                          ((center)    (quotient (max 0 (- w lw)) 2))
                          ((right end) (max 0 (- w lw)))
                          (else        0)))
                    (avail (max 0 (- w dx))))
               (when (> avail 0)
                 (when (< ls le)
                   (surface-draw-string! surf (+ cx dx) (+ cy r) txt eff-style
                                         #:start ls #:end le #:max-cols avail))
                 (when el?
                   (let ((el-off (max 0 (- lw 1))))
                     (when (< el-off avail)
                       (surface-put-cluster! surf (+ cy r) (+ cx dx el-off) 1 #x2026 eff-style)))))))))))
    ts))

(define (update-text-layout-props! node tok)
  (let ((rev (vector-ref tok 0))
        (ts  (vector-ref tok 1)))
    (unless (= rev (tns-applied-layout-rev ts))
      (set-tns-text! ts (vector-ref tok 2))
      (set-tns-overflow! ts (vector-ref tok 3))
      (set-tns-soft-wrap?! ts (vector-ref tok 4))
      (set-tns-max-lines! ts (vector-ref tok 5))
      (set-tns-align! ts (vector-ref tok 6))
      (set-tns-applied-layout-rev! ts rev)
      (set-tns-cache-valid?! ts #f)
      (set-layout-node-measure-policy! node (tns-measure-fn ts))
      (set-layout-node-draw-fn! node (tns-draw-fn ts))
      (layout-node-mark-layout-dirty! node)
      (layout-node-mark-draw-dirty! node))))

(define (update-text-paint-props! node tok)
  (let ((rev (vector-ref tok 0))
        (ts  (vector-ref tok 1)))
    (unless (= rev (tns-applied-paint-rev ts))
      (set-tns-style! ts (vector-ref tok 2))
      (set-tns-applied-paint-rev! ts rev)
      (set-layout-node-draw-fn! node (tns-draw-fn ts))
      (layout-node-mark-draw-dirty! node))))

(define-hot-record-type <divider-node-state>
  (%make-divider-node-state glyph-cp style-val rev applied-rev draw-fn)
  divider-node-state?
  (glyph-cp    dns-glyph-cp    set-dns-glyph-cp!)
  (style-val   dns-style       set-dns-style!)
  (rev         dns-rev         set-dns-rev!)
  (applied-rev dns-applied-rev set-dns-applied-rev!)
  (draw-fn     dns-draw-fn     set-dns-draw-fn!))

(define (dns-next-rev! ds)
  (let ((n (+ (dns-rev ds) 1)))
    (set-dns-rev! ds n)
    n))

(define (make-divider-node-state)
  (let ((ds (%make-divider-node-state #x2500 %default-style 0 -1 #f)))
    (set-dns-draw-fn!
     ds
     (lambda (_node surf cx cy w h)
       (when (and (> w 0) (> h 0))
         (surface-fill-rect! surf cx cy w h
                             (dns-glyph-cp ds)
                             (eval-paint-style 'Divider (dns-style ds))))))
    ds))

(define (update-divider-paint-props! node tok)
  (let ((rev (vector-ref tok 0))
        (ds  (vector-ref tok 1)))
    (unless (= rev (dns-applied-rev ds))
      (set-dns-glyph-cp! ds (vector-ref tok 2))
      (set-dns-style! ds (vector-ref tok 3))
      (set-dns-applied-rev! ds rev)
      (set-layout-node-draw-fn! node (dns-draw-fn ds))
      (layout-node-mark-draw-dirty! node))))

(define-hot-record-type <split-divider-state>
  (%make-split-divider-state divider? orientation glyph-cp style-val rev applied-rev draw-fn)
  split-divider-state?
  (divider?    sds-divider?    set-sds-divider?!)
  (orientation sds-orientation set-sds-orientation!)
  (glyph-cp    sds-glyph-cp    set-sds-glyph-cp!)
  (style-val   sds-style       set-sds-style!)
  (rev         sds-rev         set-sds-rev!)
  (applied-rev sds-applied-rev set-sds-applied-rev!)
  (draw-fn     sds-draw-fn     set-sds-draw-fn!))

(define (sds-next-rev! ss)
  (let ((n (+ (sds-rev ss) 1)))
    (set-sds-rev! ss n)
    n))

(define (make-split-divider-state)
  (let ((ss (%make-split-divider-state #t 'horizontal #x2502 %default-style 0 -1 #f)))
    (set-sds-draw-fn!
     ss
     (lambda (node surf cx cy w h)
       (when (and (sds-divider? ss) (> w 0) (> h 0))
         (let ((kids (layout-node-children node)))
           (when (and (pair? kids) (pair? (cdr kids)))
             (let ((k0 (car kids))
                   (k1 (cadr kids))
                   (eff-style (eval-paint-style 'SplitPane (sds-style ss)))
                   (gl (sds-glyph-cp ss)))
               (if (eq? (sds-orientation ss) 'horizontal)
                   (let* ((k0-w (layout-node-width k0))
                          (div-w (- (layout-node-x k1) k0-w)))
                     (when (> div-w 0)
                       (surface-fill-rect! surf (+ cx k0-w) cy div-w h gl eff-style)))
                   (let* ((k0-h (layout-node-height k0))
                          (div-h (- (layout-node-y k1) k0-h)))
                     (when (> div-h 0)
                       (surface-fill-rect! surf cx (+ cy k0-h) w div-h gl eff-style))))))))))
    ss))

(define (update-split-divider-paint! node tok)
  (let ((rev (vector-ref tok 0))
        (ss  (vector-ref tok 1)))
    (unless (= rev (sds-applied-rev ss))
      (set-sds-divider?! ss (vector-ref tok 2))
      (set-sds-orientation! ss (vector-ref tok 3))
      (set-sds-glyph-cp! ss (vector-ref tok 4))
      (set-sds-style! ss (vector-ref tok 5))
      (set-sds-applied-rev! ss rev)
      (set-layout-node-draw-fn! node (sds-draw-fn ss))
      (layout-node-mark-draw-dirty! node))))

(define (update-subcompose-pool-capacity! node cap)
  (let ((sc (layout-node-ensure-subcompose-state! node #:max-pool-per-type cap)))
    (subcompose-set-max-pool-per-type! sc cap)))

(define (update-subcompose-parent-locals! node locals-map)
  (let ((sc (layout-node-ensure-subcompose-state! node)))
    (subcompose-set-parent-locals! sc locals-map)))

;;; Shared singletons for fixed factory/policy slots (zero per-recompose allocation).
(define-once %pane-box-policy
  (make-box-measure-policy #:alignment 'top-start #:propagate-min-constraints? #f))

(define-once %pane-clip-modifier
  (clip-to-bounds))

(define-once %stretch-horiz-mod
  (%mod-align 'stretch-horizontal))

(define-once %stretch-vert-mod
  (%mod-align 'stretch-vertical))

(define-once %divider-horiz-1-mod
  (%mod-chain (%mod-align 'stretch-horizontal)
              (parent-data-modifier 'flex-reserved-main 1)))

(define-once %divider-vert-1-mod
  (%mod-chain (%mod-align 'stretch-vertical)
              (parent-data-modifier 'flex-reserved-main 1)))

(define (modifier-has-layout-cap? mod)
  (cond
   ((not mod) #f)
   ((modifier-element? mod) (not (= (logand (me-caps mod) CAP_LAYOUT) 0)))
   ((modifier? mod)
    (let* ((evs (modifier-elements mod))
           (n (vector-length evs)))
      (let lp ((i 0))
        (cond
         ((>= i n) #f)
         ((not (= (logand (me-caps (vector-ref evs i)) CAP_LAYOUT) 0)) #t)
         (else (lp (+ i 1)))))))
   (else #f)))

(define (elem-constrains-axis? elem horiz-axis?)
  (let ((tag (me-type-tag elem)))
    (if horiz-axis?
        (or (memq tag '(fill-max-width fill-max-size))
            (and (eq? tag 'size-in)
                 (let ((cs (me-props elem)))
                   (or (> (constraints-min-w cs) 0)
                       (< (constraints-max-w cs) %constraint-infinity)))))
        (or (memq tag '(fill-max-height fill-max-size))
            (and (eq? tag 'size-in)
                 (let ((cs (me-props elem)))
                   (or (> (constraints-min-h cs) 0)
                       (< (constraints-max-h cs) %constraint-infinity))))))))

(define (modifier-constrains-axis? mod horiz-axis?)
  (cond
   ((not mod) #f)
   ((modifier-element? mod) (elem-constrains-axis? mod horiz-axis?))
   ((modifier? mod)
    (let* ((evs (modifier-elements mod))
           (n (vector-length evs)))
      (let lp ((i 0))
        (cond
         ((>= i n) #f)
         ((elem-constrains-axis? (vector-ref evs i) horiz-axis?) #t)
         (else (lp (+ i 1)))))))
   (else #f)))

(define-once %make-layout-node-plain
  (lambda () (make-layout-node #:tag 'layout)))

(define-once %make-box-node
  (lambda () (make-layout-node #:tag 'box)))

(define-once %make-row-node
  (lambda () (make-layout-node #:tag 'row)))

(define-once %make-column-node
  (lambda () (make-layout-node #:tag 'column)))

(define-once %make-spacer-node
  (lambda () (make-layout-node #:tag 'spacer)))

(define-once %make-text-node
  (lambda () (make-layout-node #:tag 'text)))

(define-once %make-divider-node
  (lambda () (make-layout-node #:tag 'divider)))

(define-once %make-split-pane-node
  (lambda () (make-layout-node #:tag 'split-pane)))

(define-once %make-split-pane-slot0
  (lambda () (make-layout-node #:tag 'split-pane-first)))

(define-once %make-split-pane-slot1
  (lambda () (make-layout-node #:tag 'split-pane-second)))

(define-once %make-overlay-node
  (lambda () (make-layout-node #:tag 'overlay)))

(define-once %make-subcompose-node
  (lambda () (make-layout-node #:tag 'subcompose-layout)))

;;; ============================================================================
;;; 3. Foundation Composable Widgets (Positional define-composable + define* API)
;;; ============================================================================

;; --- 1. Layout ---
(define-composable (%layout-impl tag-sym mod policy dfn content-fn)
  (emit-node %make-layout-node-plain
             ((set-layout-node-tag! tag-sym)
              (set-layout-node-modifier! mod)
              (set-layout-node-measure-policy! policy)
              (set-layout-node-draw-fn! dfn))
    (when content-fn (content-fn))))

(define* (Layout #:key
                 (tag 'layout)
                 (modifier %empty-modifier)
                 (measure-policy empty-measure-policy)
                 (draw-fn #f)
                 (content #f))
  (unless (symbol? tag)
    (raise-assertion-error 'Layout (format #f "tag must be a symbol, got ~s" tag)))
  (assert-modifier 'Layout modifier)
  (unless (procedure? measure-policy)
    (raise-assertion-error 'Layout "measure-policy must be a procedure"))
  (when (and draw-fn (not (procedure? draw-fn)))
    (raise-assertion-error 'Layout "draw-fn must be #f or a procedure"))
  (when (and content (not (procedure? content)))
    (raise-assertion-error 'Layout "content must be #f or a procedure"))
  (%layout-impl (current-composer) tag modifier measure-policy draw-fn content 0))

;; --- 2. Box ---
(define-composable (%box-impl mod content-align prop-min? content-fn)
  (let ((policy (remember (content-align prop-min?)
                  (make-box-measure-policy #:alignment content-align
                                           #:propagate-min-constraints? prop-min?))))
    (emit-node %make-box-node
               ((set-layout-node-modifier! mod)
                (set-layout-node-measure-policy! policy))
      (when content-fn (content-fn)))))

(define* (Box #:key
              (modifier %empty-modifier)
              (content-alignment 'top-start)
              (propagate-min-constraints? #f)
              (content #f))
  (assert-modifier 'Box modifier)
  (unless (memq content-alignment %valid-box-alignments)
    (raise-assertion-error 'Box (format #f "unknown content-alignment ~s" content-alignment)))
  (unless (boolean? propagate-min-constraints?)
    (raise-assertion-error 'Box "propagate-min-constraints? must be boolean"))
  (when (and content (not (procedure? content)))
    (raise-assertion-error 'Box "content must be #f or a procedure"))
  (%box-impl (current-composer) modifier content-alignment propagate-min-constraints? content 0))

;; --- 3. Row ---
(define-composable (%row-impl mod spacing-val arr-sym cross-sym content-fn)
  (let ((policy (remember (spacing-val arr-sym cross-sym)
                  (make-flex-measure-policy 'horizontal
                                            #:spacing spacing-val
                                            #:arrangement arr-sym
                                            #:cross-alignment cross-sym))))
    (emit-node %make-row-node
               ((set-layout-node-modifier! mod)
                (set-layout-node-measure-policy! policy))
      (when content-fn (content-fn)))))

(define* (Row #:key
              (modifier %empty-modifier)
              (spacing 0)
              (arrangement 'start)
              (vertical-alignment 'start)
              (content #f))
  (assert-modifier 'Row modifier)
  (assert-nonneg-int 'Row spacing)
  (unless (memq arrangement %valid-flex-arrangements)
    (raise-assertion-error 'Row (format #f "unknown arrangement ~s" arrangement)))
  (unless (memq vertical-alignment %valid-row-cross-alignments)
    (raise-assertion-error 'Row (format #f "unknown vertical-alignment ~s" vertical-alignment)))
  (when (and content (not (procedure? content)))
    (raise-assertion-error 'Row "content must be #f or a procedure"))
  (%row-impl (current-composer) modifier spacing arrangement vertical-alignment content 0))

;; --- 4. Column ---
(define-composable (%column-impl mod spacing-val arr-sym cross-sym content-fn)
  (let ((policy (remember (spacing-val arr-sym cross-sym)
                  (make-flex-measure-policy 'vertical
                                            #:spacing spacing-val
                                            #:arrangement arr-sym
                                            #:cross-alignment cross-sym))))
    (emit-node %make-column-node
               ((set-layout-node-modifier! mod)
                (set-layout-node-measure-policy! policy))
      (when content-fn (content-fn)))))

(define* (Column #:key
                 (modifier %empty-modifier)
                 (spacing 0)
                 (arrangement 'start)
                 (horizontal-alignment 'start)
                 (content #f))
  (assert-modifier 'Column modifier)
  (assert-nonneg-int 'Column spacing)
  (unless (memq arrangement %valid-flex-arrangements)
    (raise-assertion-error 'Column (format #f "unknown arrangement ~s" arrangement)))
  (unless (memq horizontal-alignment %valid-col-cross-alignments)
    (raise-assertion-error 'Column (format #f "unknown horizontal-alignment ~s" horizontal-alignment)))
  (when (and content (not (procedure? content)))
    (raise-assertion-error 'Column "content must be #f or a procedure"))
  (%column-impl (current-composer) modifier spacing arrangement horizontal-alignment content 0))

;; --- 5. Spacer ---
(define-composable (%spacer-impl mod w-val h-val)
  (let ((policy (remember (w-val h-val)
                  (lambda (_node c)
                    (pack-size (constrain-width c w-val)
                               (constrain-height c h-val))))))
    (emit-node %make-spacer-node
               ((set-layout-node-modifier! mod)
                (set-layout-node-measure-policy! policy)))))

(define* (Spacer #:key
                 (modifier %empty-modifier)
                 (width 0)
                 (height 0))
  (assert-modifier 'Spacer modifier)
  (assert-nonneg-int 'Spacer width)
  (assert-nonneg-int 'Spacer height)
  (%spacer-impl (current-composer) modifier width height 0))

;; --- 6. Text ---
(define-composable (%text-impl text-str mod style-spec ov-sym wrap? max-l align-sym)
  (let* ((paint-style (cond
                       ((symbol? style-spec)
                        (theme-face (current-composition-local %local-theme) style-spec))
                       ((not style-spec) %default-style)
                       (else style-spec)))
         (ts (remember (make-text-node-state)))
         (layout-tok (remember (text-str ov-sym wrap? max-l align-sym)
                       (vector (tns-next-rev! ts) ts text-str ov-sym wrap? max-l align-sym)))
         (paint-tok (remember (paint-style)
                      (vector (tns-next-rev! ts) ts paint-style))))
    (emit-node %make-text-node
               ((set-layout-node-modifier! mod)
                (update-text-layout-props! layout-tok)
                (update-text-paint-props! paint-tok)))))

(define* (Text text #:key
               (modifier %empty-modifier)
               (style %default-style)
               (overflow 'clip)
               (soft-wrap? #f)
               (max-lines #f)
               (align 'left))
  (unless (string? text)
    (raise-assertion-error 'Text (format #f "expected string text, got ~s" text)))
  (assert-modifier 'Text modifier)
  (assert-style-spec 'Text style)
  (unless (memq overflow %valid-overflows)
    (raise-assertion-error 'Text (format #f "unknown overflow ~s" overflow)))
  (unless (boolean? soft-wrap?)
    (raise-assertion-error 'Text "soft-wrap? must be boolean"))
  (when max-lines
    (unless (and (integer? max-lines) (exact? max-lines) (>= max-lines 1))
      (raise-assertion-error 'Text (format #f "max-lines must be #f or exact integer >= 1, got ~s" max-lines))))
  (unless (memq align %valid-text-alignments)
    (raise-assertion-error 'Text (format #f "unknown align ~s" align)))
  (%text-impl (current-composer) text modifier style overflow soft-wrap? max-lines align 0))

;; --- 7. Divider ---
(define-composable (%divider-impl mod orient-sym glyph-cp style-spec thick-val)
  (let* ((paint-style (cond
                       ((not style-spec)
                        (theme-face (current-composition-local %local-theme) 'border))
                       ((symbol? style-spec)
                        (theme-face (current-composition-local %local-theme) style-spec))
                       (else style-spec)))
         (ds (remember (make-divider-node-state)))
         (policy (remember (orient-sym thick-val)
                   (if (eq? orient-sym 'horizontal)
                       (lambda (_node c)
                         (pack-size (if (constraints-has-bounded-w? c)
                                        (constraints-max-w c)
                                        (constraints-min-w c))
                                    (constrain-height c thick-val)))
                       (lambda (_node c)
                         (pack-size (constrain-width c thick-val)
                                    (if (constraints-has-bounded-h? c)
                                        (constraints-max-h c)
                                        (constraints-min-h c)))))))
         (paint-tok (remember (glyph-cp paint-style)
                      (vector (dns-next-rev! ds) ds glyph-cp paint-style)))
         (eff-mod (remember (mod orient-sym thick-val)
                    (let ((horiz-axis? (eq? orient-sym 'horizontal)))
                      (if (modifier-constrains-axis? mod horiz-axis?)
                          mod
                          (let ((base (if (modifier-has-layout-cap? mod)
                                          (if horiz-axis? %stretch-horiz-mod %stretch-vert-mod)
                                          (if (= thick-val 1)
                                              (if horiz-axis? %divider-horiz-1-mod %divider-vert-1-mod)
                                              (%mod-chain (if horiz-axis? %stretch-horiz-mod %stretch-vert-mod)
                                                          (parent-data-modifier 'flex-reserved-main thick-val))))))
                            (if (or (not mod) (modifier-empty? mod))
                                base
                                (modifier-then mod base))))))))
    (emit-node %make-divider-node
               ((set-layout-node-modifier! eff-mod)
                (set-layout-node-measure-policy! policy)
                (update-divider-paint-props! paint-tok)))))

(define* (Divider #:key
                  (modifier %empty-modifier)
                  (orientation 'horizontal)
                  (glyph #f)
                  (style #f)
                  (thickness 1))
  (assert-modifier 'Divider modifier)
  (unless (memq orientation '(horizontal vertical))
    (raise-assertion-error 'Divider (format #f "orientation must be 'horizontal or 'vertical, got ~s" orientation)))
  (assert-nonneg-int 'Divider thickness)
  (assert-style-spec 'Divider style)
  (let ((cp (resolve-width1-glyph 'Divider glyph (if (eq? orientation 'horizontal) #\─ #\│))))
    (%divider-impl (current-composer) modifier orientation cp style thickness 0)))

;; --- 8. SplitPane ---
(define-composable (%split-pane-impl first-fn second-fn mod orient-sym ratio-val
                                     fix-first fix-second min-first min-second
                                     div? div-style-spec div-glyph-cp)
  (let* ((paint-style (cond
                       ((not div?) %default-style)
                       ((not div-style-spec)
                        (theme-face (current-composition-local %local-theme) 'border))
                       ((symbol? div-style-spec)
                        (theme-face (current-composition-local %local-theme) div-style-spec))
                       (else div-style-spec)))
         (ss (remember (make-split-divider-state)))
         (policy (remember (orient-sym ratio-val fix-first fix-second min-first min-second div?)
                   (make-split-pane-measure-policy orient-sym
                                                   #:ratio ratio-val
                                                   #:fixed-first fix-first
                                                   #:fixed-second fix-second
                                                   #:min-first min-first
                                                   #:min-second min-second
                                                   #:divider? div?)))
         (paint-tok (remember (div? orient-sym div-glyph-cp paint-style)
                      (vector (sds-next-rev! ss) ss div? orient-sym div-glyph-cp paint-style))))
    (emit-node %make-split-pane-node
               ((set-layout-node-modifier! mod)
                (set-layout-node-measure-policy! policy)
                (update-split-divider-paint! paint-tok))
      (emit-node %make-split-pane-slot0
                 ((set-layout-node-modifier! %pane-clip-modifier)
                  (set-layout-node-measure-policy! %pane-box-policy))
        (first-fn))
      (emit-node %make-split-pane-slot1
                 ((set-layout-node-modifier! %pane-clip-modifier)
                  (set-layout-node-measure-policy! %pane-box-policy))
        (second-fn)))))

(define* (SplitPane first second
                    #:key
                    (modifier %empty-modifier)
                    (orientation 'horizontal)
                    (ratio 0.5)
                    (fixed-first #f)
                    (fixed-second #f)
                    (min-first 0)
                    (min-second 0)
                    (divider? #t)
                    (divider-style #f)
                    (divider-glyph #f))
  (unless (procedure? first)
    (raise-assertion-error 'SplitPane "first pane must be a procedure"))
  (unless (procedure? second)
    (raise-assertion-error 'SplitPane "second pane must be a procedure"))
  (assert-modifier 'SplitPane modifier)
  (unless (memq orientation '(horizontal vertical))
    (raise-assertion-error 'SplitPane
                           (format #f "orientation must be 'horizontal or 'vertical, got ~s" orientation)))
  (assert-finite-real 'SplitPane ratio)
  (unless (and (>= ratio 0.0) (<= ratio 1.0))
    (raise-assertion-error 'SplitPane
                           (format #f "ratio must be in [0.0, 1.0], got ~s" ratio)))
  (when fixed-first (assert-nonneg-int 'SplitPane fixed-first))
  (when fixed-second (assert-nonneg-int 'SplitPane fixed-second))
  (when (and fixed-first fixed-second)
    (raise-assertion-error 'SplitPane
                           "fixed-first and fixed-second cannot both be non-#f"))
  (assert-nonneg-int 'SplitPane min-first)
  (assert-nonneg-int 'SplitPane min-second)
  (unless (boolean? divider?)
    (raise-assertion-error 'SplitPane "divider? must be boolean"))
  (assert-style-spec 'SplitPane divider-style)
  (let ((cp (resolve-width1-glyph 'SplitPane divider-glyph
                                  (if (eq? orientation 'horizontal) #\│ #\─))))
    (%split-pane-impl (current-composer) first second modifier orientation ratio
                      fixed-first fixed-second min-first min-second
                      divider? divider-style cp 0)))

;; --- 9. Overlay ---
(define-composable (%overlay-impl mod z-val content-align scrim-spec scrim-cp content-fn)
  (let* ((eff-scrim (cond
                     ((not scrim-spec) #f)
                     ((symbol? scrim-spec)
                      (theme-face (current-composition-local %local-theme) scrim-spec))
                     (else scrim-spec)))
         (eff-mod (remember (mod z-val content-align eff-scrim scrim-cp)
                    (if eff-scrim
                        (modifier-then
                         (%mod-chain (%mod-z-index z-val)
                                     (match-parent-size)
                                     (background eff-scrim #:glyph scrim-cp)
                                     (clip-to-bounds))
                         mod)
                        (modifier-then
                         mod
                         (%mod-chain (%mod-z-index z-val)
                                     (%mod-align content-align))))))
         (policy (remember (content-align)
                   (make-box-measure-policy #:alignment content-align))))
    (emit-node %make-overlay-node
               ((set-layout-node-modifier! eff-mod)
                (set-layout-node-measure-policy! policy))
      (when content-fn (content-fn)))))

(define* (Overlay #:key
                  (modifier %empty-modifier)
                  (z-index 100)
                  (content-alignment 'center)
                  (scrim-style #f)
                  (scrim-glyph #\space)
                  (content #f))
  (assert-modifier 'Overlay modifier)
  (assert-exact-int 'Overlay z-index)
  (unless (memq content-alignment %valid-box-alignments)
    (raise-assertion-error 'Overlay (format #f "unknown content-alignment ~s" content-alignment)))
  (assert-style-spec 'Overlay scrim-style)
  (let ((cp (resolve-width1-glyph 'Overlay scrim-glyph #\space)))
    (when (and content (not (procedure? content)))
      (raise-assertion-error 'Overlay "content must be #f or a procedure"))
    (%overlay-impl (current-composer) modifier z-index content-alignment scrim-style cp content 0)))

;; --- 10. SubcomposeLayout ---
(define-composable (%subcompose-layout-impl measure-fn mod pool-cap)
  (let ((parent-locals (composer-capture-locals-snapshot (current-composer)))
        (policy (remember (measure-fn pool-cap)
                  (lambda (node constraints)
                    (let ((sc (layout-node-ensure-subcompose-state! node #:max-pool-per-type pool-cap)))
                      (measure-fn
                       node
                       constraints
                       (lambda (slot-id content-type thunk)
                         (subcompose-slot! sc slot-id content-type thunk))))))))
    (emit-node %make-subcompose-node
               ((set-layout-node-modifier! mod)
                (set-layout-node-measure-policy! policy)
                (update-subcompose-pool-capacity! pool-cap)
                (update-subcompose-parent-locals! parent-locals)))))

(define* (SubcomposeLayout measure-fn
                           #:key
                           (modifier %empty-modifier)
                           (pool-capacity 8))
  (unless (procedure? measure-fn)
    (raise-assertion-error 'SubcomposeLayout "measure-fn must be a procedure"))
  (assert-modifier 'SubcomposeLayout modifier)
  (assert-nonneg-int 'SubcomposeLayout pool-capacity)
  (%subcompose-layout-impl (current-composer) measure-fn modifier pool-capacity 0))
