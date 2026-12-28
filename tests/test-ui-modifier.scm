;;; guixmacs --- SRFI-64 unit & zero-alloc suite for Modifier.Node & SizeConstraint (M2C-2 Step 2)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-64)
             (system base compile)
             (system vm program)
             (guixmacs result)
             (guixmacs ui design)
             (guixmacs tty surface)
             (guixmacs tty input)
             (guixmacs ui modifier))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-ui-modifier.scm"))
                "/test-support.scm"))

(define (compiled-modifier-proc? proc suffix)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file)
                     (string-suffix? suffix file)))))))

(define %modifier-compiled?
  (and (compiled-modifier-proc? reconcile-modifier-chain! "modifier.scm")
       (compiled-modifier-proc? modifier-chain-measure! "modifier.scm")))

(define (raises-assertion? thunk)
  (let ((caught #f))
    (with-exception-handler
      (lambda (ex) (set! caught (assertion-failure? ex)))
      thunk
      #:unwind? #t)
    caught))

(define (make-probe-element tag caps props log-fn)
  (make-modifier-element
   #:type-tag tag
   #:caps caps
   #:props props
   #:equal-fn equal?
   #:create-fn
   (lambda (p)
     (make-modifier-node
      #:type-tag tag
      #:kind-mask caps
      #:props p
      #:state (list 'state p)
      #:on-attach! (lambda (n) (log-fn (list 'attach tag (mn-props n))))
      #:on-detach! (lambda (n) (log-fn (list 'detach tag (mn-props n))))))
   #:update-fn
   (lambda (_n new-p)
     (log-fn (list 'update tag new-p))
     (caps->dirty-mask caps))))

(test-begin "guixmacs-ui-modifier")

;;; ============================================================================
;;; Group 1: 60-Bit SizeConstraint & Packed Geometry
;;; ============================================================================

(test-group "size-constraints-and-packed-geometry"
  (let ((c-unb (make-constraints))
        (c-bnd (make-constraints #:min-w 4 #:max-w 80 #:min-h 2 #:max-h 24))
        (c-max (make-constraints #:min-w %max-constraint-dim
                                 #:max-w %max-constraint-dim
                                 #:min-h 0
                                 #:max-h 'infinity))
        (c-tight (tight-constraints 40 12)))
    (test-assert "unbounded constraints valid" (constraints? c-unb))
    (test-assert "bounded constraints valid" (constraints? c-bnd))
    (test-assert "max-dim constraints valid" (constraints? c-max))
    (test-assert "tight constraints valid" (constraints? c-tight))
    (test-equal "unbounded unpacked fields"
                (list 0 %constraint-infinity 0 %constraint-infinity #f #f)
                (list (constraints-min-w c-unb) (constraints-max-w c-unb)
                      (constraints-min-h c-unb) (constraints-max-h c-unb)
                      (constraints-has-bounded-w? c-unb)
                      (constraints-has-bounded-h? c-unb)))
    (test-equal "bounded unpacked fields"
                '(4 80 2 24 #t #t #f #f)
                (list (constraints-min-w c-bnd) (constraints-max-w c-bnd)
                      (constraints-min-h c-bnd) (constraints-max-h c-bnd)
                      (constraints-has-bounded-w? c-bnd)
                      (constraints-has-bounded-h? c-bnd)
                      (constraints-tight-w? c-bnd)
                      (constraints-tight-h? c-bnd)))
    (test-equal "tight flags" '(#t #t 40 12)
                (list (constraints-tight-w? c-tight)
                      (constraints-tight-h? c-tight)
                      (constraints-min-w c-tight)
                      (constraints-min-h c-tight)))
    (test-equal "constrain-width clamps low/mid/high"
                '(4 30 80)
                (list (constrain-width c-bnd -5)
                      (constrain-width c-bnd 30)
                      (constrain-width c-bnd 999)))
    (test-equal "constrain-height clamps low/mid/high"
                '(2 10 24)
                (list (constrain-height c-bnd -1)
                      (constrain-height c-bnd 10)
                      (constrain-height c-bnd 999)))

    ;; offset-constraints clamping & infinity preservation
    (let ((off-neg (offset-constraints c-bnd -10 -50))
          (off-pos (offset-constraints c-unb -2 -3))
          (off-big (offset-constraints c-bnd 50000 50000)))
      (test-equal "offset negative clamps cleanly to 0"
                  '(0 70 0 0)
                  (list (constraints-min-w off-neg) (constraints-max-w off-neg)
                        (constraints-min-h off-neg) (constraints-max-h off-neg)))
      (test-equal "offset preserves infinity"
                  (list 0 %constraint-infinity 0 %constraint-infinity)
                  (list (constraints-min-w off-pos) (constraints-max-w off-pos)
                        (constraints-min-h off-pos) (constraints-max-h off-pos)))
      (test-equal "offset clamps at max-constraint-dim"
                  (list %max-constraint-dim %max-constraint-dim
                        %max-constraint-dim %max-constraint-dim)
                  (list (constraints-min-w off-big) (constraints-max-w off-big)
                        (constraints-min-h off-big) (constraints-max-h off-big))))

    ;; enforce-constraints
    (let ((enf-1 (enforce-constraints c-bnd (make-constraints #:min-w 0 #:max-w 'infinity #:min-h 10 #:max-h 100)))
          (enf-2 (enforce-constraints c-bnd (make-constraints #:min-w 100 #:max-w 200 #:min-h 0 #:max-h 1))))
      (test-equal "enforce infinity inner adopts outer max"
                  '(4 80 10 24)
                  (list (constraints-min-w enf-1) (constraints-max-w enf-1)
                        (constraints-min-h enf-1) (constraints-max-h enf-1)))
      (test-equal "enforce disjoint inner clamps to outer edges"
                  '(80 80 2 2)
                  (list (constraints-min-w enf-2) (constraints-max-w enf-2)
                        (constraints-min-h enf-2) (constraints-max-h enf-2))))

    ;; PackedSize & signed PackedOffset round-trips
    (let ((ps (pack-size 12345 6789))
          (po1 (pack-offset -12345 54321))
          (po2 (pack-offset 0 0))
          (po3 (pack-offset 12345 -54321)))
      (test-equal "pack-size roundtrip" '(12345 6789)
                  (list (unpack-size-w ps) (unpack-size-h ps)))
      (test-equal "pack-offset negative/positive" '(-12345 54321)
                  (list (unpack-offset-dx po1) (unpack-offset-dy po1)))
      (test-equal "pack-offset zero" '(0 0)
                  (list (unpack-offset-dx po2) (unpack-offset-dy po2)))
      (test-equal "pack-offset positive/negative" '(12345 -54321)
                  (list (unpack-offset-dx po3) (unpack-offset-dy po3))))

    ;; Invalid constraints rejected
    (test-assert "reject min-w = 'infinity"
                 (raises-assertion? (lambda () (make-constraints #:min-w 'infinity))))
    (test-assert "reject min-h = %constraint-infinity"
                 (raises-assertion? (lambda () (make-constraints #:min-h %constraint-infinity))))
    (test-assert "reject negative min-w"
                 (raises-assertion? (lambda () (make-constraints #:min-w -1))))
    (test-assert "reject max-w > %constraint-infinity"
                 (raises-assertion? (lambda () (make-constraints #:max-w (+ %constraint-infinity 1)))))
    (test-assert "reject min-w > max-w"
                 (raises-assertion? (lambda () (make-constraints #:min-w 10 #:max-w 5))))
    (test-assert "reject min-h > max-h"
                 (raises-assertion? (lambda () (make-constraints #:min-h 10 #:max-h 5))))
    (test-assert "constraints? rejects negative" (not (constraints? -1)))
    (test-assert "constraints? rejects bad packed min > max"
                 (not (constraints? (logior 10 (ash 5 15)))))))

;;; ============================================================================
;;; Group 2: Modifier Algebra & INV-LAY1 In-Place Reconciliation
;;; ============================================================================

(test-group "modifier-algebra-and-in-place-reconciliation"
  ;; Identity & flattening laws
  (let* ((m1 (padding 1))
         (m2 (background %default-style))
         (m12 (modifier #f m1 #f (modifier m2) %empty-modifier)))
    (test-assert "empty modifier is empty" (modifier-empty? %empty-modifier))
    (test-equal "empty modifier element count = 0" 0 (modifier-element-count %empty-modifier))
    (test-assert "modifier with only #f returns eq? empty"
                 (eq? %empty-modifier (modifier #f #f)))
    (test-assert "modifier-then empty left identity"
                 (eq? m12 (modifier-then %empty-modifier m12)))
    (test-assert "modifier-then empty right identity"
                 (eq? m12 (modifier-then m12 %empty-modifier)))
    (test-assert "single modifier with #f returns eq?"
                 (eq? m12 (modifier #f m12 #f)))
    (test-equal "flattened element count = 2" 2 (modifier-element-count m12))
    (test-assert "modifier rejects invalid arg"
                 (raises-assertion? (lambda () (modifier 'not-a-mod)))))

  ;; Steady-state in-place updates, exact DIRTY_* masks & stateful focus-target
  (let* ((owner-tag (list 'owner))
         (chain (make-modifier-node-chain owner-tag))
         (focus-events '())
         (kfn-1 (lambda (_e) #f))
         (kfn-2 (lambda (_e) #t))
         (m-init (modifier (padding 1)
                           (background %default-style)
                           (weight 2.0)
                           (focus-target #:id 'ed
                                         #:enabled? #t
                                         #:on-focus-change (lambda (f)
                                                             (set! focus-events (cons f focus-events))))
                           (on-key-event kfn-1))))
    (test-assert "empty chain invariants hold" (modifier-chain-check-invariants! chain))
    (let ((d0 (reconcile-modifier-chain! chain m-init)))
      (test-assert "initial mount sets non-zero dirty mask" (> d0 0))
      (test-assert "chain invariants hold after initial mount" (modifier-chain-check-invariants! chain)))
    (let* ((nodes-0 (modifier-chain->list chain))
           (n-pad (list-ref nodes-0 0))
           (n-bg  (list-ref nodes-0 1))
           (n-wt  (list-ref nodes-0 2))
           (n-foc (list-ref nodes-0 3))
           (n-key (list-ref nodes-0 4)))
      (test-equal "chain count = 5" 5 (modifier-chain-count chain))
      (test-assert "eq? fast path returns DIRTY_NONE"
                   (= DIRTY_NONE (reconcile-modifier-chain! chain m-init)))
      (test-assert "focus-node? true on focus-target" (focus-node? n-foc))
      (set-focus-node-focused! n-foc #t)
      (test-assert "focus node is focused" (focus-node-focused? n-foc))
      (test-equal "focus gained callback fired" '(#t) focus-events)

      ;; Update only key handler -> DIRTY_NONE, eq? preserved
      (let* ((m-key (modifier (padding 1)
                              (background %default-style)
                              (weight 2.0)
                              (focus-target #:id 'ed
                                            #:enabled? #t
                                            #:on-focus-change (focus-node-on-focus-change n-foc))
                              (on-key-event kfn-2)))
             (dk (reconcile-modifier-chain! chain m-key)))
        (test-equal "on-key-event update returns DIRTY_NONE" DIRTY_NONE dk)
        (test-assert "eq? key node preserved" (eq? n-key (list-ref (modifier-chain->list chain) 4)))
        (test-assert "key handler updated in place" (eq? kfn-2 (mn-key-fn n-key)))
        (test-assert "focused? state survived key update" (focus-node-focused? n-foc)))

      ;; Update only background -> DIRTY_DRAW
      (let* ((bg2 (make-style #:bg (color-ansi256 236)))
             (m-bg (modifier (padding 1)
                             (background bg2)
                             (weight 2.0)
                             (focus-target #:id 'ed
                                           #:enabled? #t
                                           #:on-focus-change (focus-node-on-focus-change n-foc))
                             (on-key-event kfn-2)))
             (db (reconcile-modifier-chain! chain m-bg)))
        (test-equal "background update returns DIRTY_DRAW" DIRTY_DRAW db)
        (test-assert "eq? bg node preserved" (eq? n-bg (list-ref (modifier-chain->list chain) 1))))

      ;; Update only padding -> DIRTY_LAYOUT | DIRTY_DRAW
      (let* ((bg2 (make-style #:bg (color-ansi256 236)))
             (m-pad (modifier (padding 2)
                              (background bg2)
                              (weight 2.0)
                              (focus-target #:id 'ed
                                            #:enabled? #t
                                            #:on-focus-change (focus-node-on-focus-change n-foc))
                              (on-key-event kfn-2)))
             (dp (reconcile-modifier-chain! chain m-pad)))
        (test-equal "padding update returns DIRTY_LAYOUT | DIRTY_DRAW"
                    (logior DIRTY_LAYOUT DIRTY_DRAW) dp)
        (test-assert "eq? pad node preserved" (eq? n-pad (list-ref (modifier-chain->list chain) 0))))

      ;; Update only weight -> DIRTY_PARENT_DATA | DIRTY_LAYOUT | DIRTY_DRAW
      (let* ((bg2 (make-style #:bg (color-ansi256 236)))
             (m-wt (modifier (padding 2)
                             (background bg2)
                             (weight 3.0)
                             (focus-target #:id 'ed
                                           #:enabled? #t
                                           #:on-focus-change (focus-node-on-focus-change n-foc))
                             (on-key-event kfn-2)))
             (dw (reconcile-modifier-chain! chain m-wt)))
        (test-equal "weight update returns DIRTY_PARENT_DATA | DIRTY_LAYOUT | DIRTY_DRAW"
                    (logior DIRTY_PARENT_DATA DIRTY_LAYOUT DIRTY_DRAW) dw)
        (test-assert "eq? weight node preserved" (eq? n-wt (list-ref (modifier-chain->list chain) 2))))

      ;; Disable focus-target -> clears focused?, fires #f callback, returns DIRTY_FOCUS
      (let* ((bg2 (make-style #:bg (color-ansi256 236)))
             (m-dis (modifier (padding 2)
                              (background bg2)
                              (weight 3.0)
                              (focus-target #:id 'ed
                                            #:enabled? #f
                                            #:on-focus-change (focus-node-on-focus-change n-foc))
                              (on-key-event kfn-2)))
             (df (reconcile-modifier-chain! chain m-dis)))
        (test-equal "focus disable returns DIRTY_FOCUS" DIRTY_FOCUS df)
        (test-assert "eq? focus node preserved on disable" (eq? n-foc (list-ref (modifier-chain->list chain) 3)))
        (test-assert "focus cleared on disable" (not (focus-node-focused? n-foc)))
        (test-equal "focus lost callback fired" '(#t #f) (reverse focus-events))
        (test-assert "chain invariants still hold" (modifier-chain-check-invariants! chain)))))

  ;; Structural prefix + suffix + middle insert/delete/swap + LIFO detach before FIFO attach
  (let* ((events '())
         (log! (lambda (ev) (set! events (cons ev events))))
         (chain (make-modifier-node-chain 's-owner)))
    (let ((m1 (modifier (make-probe-element 'pre CAP_LAYOUT 1 log!)
                        (make-probe-element 'a   CAP_DRAW   1 log!)
                        (make-probe-element 'b   CAP_FOCUS  1 log!)
                        (make-probe-element 'c   CAP_KEY    1 log!)
                        (make-probe-element 'suf CAP_SEMANTICS 1 log!))))
      (reconcile-modifier-chain! chain m1)
      (test-equal "initial attach runs outer-to-inner FIFO"
                  '((attach pre 1) (attach a 1) (attach b 1) (attach c 1) (attach suf 1))
                  (reverse events))
      (let* ((ns1 (modifier-chain->list chain))
             (n-pre (list-ref ns1 0))
             (n-a   (list-ref ns1 1))
             (n-c   (list-ref ns1 3))
             (n-suf (list-ref ns1 4)))
        ;; Swap a/c, remove b, insert d & e in middle while preserving pre & suf
        (set! events '())
        (let* ((m2 (modifier (make-probe-element 'pre CAP_LAYOUT 1 log!)
                             (make-probe-element 'c   CAP_KEY    2 log!)
                             (make-probe-element 'd   CAP_DRAW   1 log!)
                             (make-probe-element 'a   CAP_DRAW   1 log!)
                             (make-probe-element 'e   CAP_PLACED 1 log!)
                             (make-probe-element 'suf CAP_SEMANTICS 1 log!)))
               (d2 (reconcile-modifier-chain! chain m2))
               (ns2 (modifier-chain->list chain)))
          (test-assert "middle reorder+insert+delete preserved eq? pre/c/a/suf"
                       (and (eq? n-pre (list-ref ns2 0))
                            (eq? n-c   (list-ref ns2 1))
                            (eq? n-a   (list-ref ns2 3))
                            (eq? n-suf (list-ref ns2 5))))
          (test-assert "removed CAP_FOCUS set DIRTY_FOCUS"
                       (not (= (logand d2 DIRTY_FOCUS) 0)))
          (test-equal "detach runs LIFO before attach FIFO"
                      '((update c 2) (detach b 1) (attach d 1) (attach e 1))
                      (reverse events))
          (test-assert "aggregate mask matches active caps"
                       (= (modifier-chain-aggregate-mask chain)
                          (logior CAP_LAYOUT CAP_KEY CAP_DRAW CAP_PLACED CAP_SEMANTICS)))
          (test-assert "chain invariants hold after structural diff"
                       (modifier-chain-check-invariants! chain))

          ;; Detach -> re-attach pooling cycle preserves eq? nodes!
          (set! events '())
          (modifier-chain-detach! chain)
          (test-assert "chain marked detached" (not (modifier-chain-attached? chain)))
          (test-assert "detached chain passes invariants" (modifier-chain-check-invariants! chain))
          (test-equal "detach walked inner-to-outer LIFO"
                      '((detach suf 1) (detach e 1) (detach a 1) (detach d 1) (detach c 2) (detach pre 1))
                      (reverse events))
          (set! events '())
          (modifier-chain-attach! chain)
          (test-assert "re-attach preserved eq? nodes"
                       (and (eq? n-pre (list-ref (modifier-chain->list chain) 0))
                            (eq? n-suf (list-ref (modifier-chain->list chain) 5))))
          (test-equal "re-attach walked outer-to-inner FIFO"
                      '((attach pre 1) (attach c 2) (attach d 1) (attach a 1) (attach e 1) (attach suf 1))
                      (reverse events))
          (modifier-chain-reset! chain)
          (test-equal "reset empties chain" 0 (modifier-chain-count chain))
          (test-assert "reset chain passes invariants" (modifier-chain-check-invariants! chain)))))))

;;; ============================================================================
;;; Group 3: NodeCoordinator Geometry & Surface Drawing
;;; ============================================================================

(test-group "node-coordinator-geometry-and-surface-drawing"
  ;; Interleaved background -> padding -> rounded border -> padding -> background
  (let* ((surf (make-text-surface 6 14))
         (bg-outer (make-style #:bg (color-ansi256 235)))
         (bdr-st   (make-style #:fg (color-ansi16 14)))
         (bg-inner (make-style #:bg (color-ansi256 238)))
         (chain (make-modifier-node-chain 'box)))
    (reconcile-modifier-chain!
     chain
     (modifier (background bg-outer #:glyph #\.)
               (padding 1)
               (border #:kind 'rounded #:style bdr-st #:title "Hi")
               (padding 1)
               (background bg-inner #:glyph #\_)))
    (let* ((ps (modifier-chain-measure!
                chain
                (tight-constraints 14 6)
                (lambda (c) (pack-size (constraints-max-w c) (constraints-max-h c)))))
           (w (unpack-size-w ps))
           (h (unpack-size-h ps)))
      (test-equal "outer measured size = 14x6" '(14 6) (list w h))
      (surface-clear! surf)
      (modifier-chain-draw!
       chain surf 0 0 10 2
       (lambda (s x y _iw _ih)
         (surface-draw-string! s x y "OK" bg-inner)))
      (test-equal "interleaved coordinator lines exact"
                  '(".............."
                    ".╭─Hi───────╮."
                    ".│OK________│."
                    ".│__________│."
                    ".╰──────────╯."
                    "..............")
                  (surface->lines surf))
      (test-equal "outer cell style is bg-outer" bg-outer (surface-cell-style surf 0 0))
      (test-equal "border cell style is bdr-st" bdr-st (surface-cell-style surf 1 1))
      (test-equal "inner cell style is bg-inner" bg-inner (surface-cell-style surf 2 4))
      (test-assert "surface invariants hold" (text-surface-check-invariants! surf))))

  ;; Order sensitivity: border-then-padding vs padding-then-border
  (let* ((s1 (make-text-surface 5 7))
         (s2 (make-text-surface 5 7))
         (c1 (make-modifier-node-chain 'c1))
         (c2 (make-modifier-node-chain 'c2)))
    (reconcile-modifier-chain! c1 (modifier (border #:kind 'ascii) (padding 1)))
    (reconcile-modifier-chain! c2 (modifier (padding 1) (border #:kind 'ascii)))
    (modifier-chain-measure! c1 (tight-constraints 7 5)
                             (lambda (c) (pack-size (constraints-max-w c) (constraints-max-h c))))
    (modifier-chain-measure! c2 (tight-constraints 7 5)
                             (lambda (c) (pack-size (constraints-max-w c) (constraints-max-h c))))
    (surface-clear! s1)
    (surface-clear! s2)
    (modifier-chain-draw! c1 s1 0 0 5 3 (lambda (s x y _w _h) (surface-draw-string! s x y "X")))
    (modifier-chain-draw! c2 s2 0 0 5 3 (lambda (s x y _w _h) (surface-draw-string! s x y "X")))
    (test-equal "border->padding puts border at outer edge"
                "+-----+" (car (surface->lines s1)))
    (test-equal "padding->border insets border by 1"
                " +---+ " (list-ref (surface->lines s2) 1)))

  ;; clip-to-bounds wide-char safety (INV-TTY2)
  (let* ((surf (make-text-surface 2 10))
         (chain (make-modifier-node-chain 'clip)))
    (reconcile-modifier-chain! chain (modifier (width 5) (clip-to-bounds)))
    (modifier-chain-measure! chain (make-constraints #:max-w 10 #:max-h 2)
                             (lambda (_c) (pack-size 5 1)))
    (surface-clear! surf)
    (modifier-chain-draw! chain surf 0 0 5 1
                          (lambda (s x y _w _h)
                            (surface-draw-string! s x y "你好世界")))
    (test-equal "clip-to-bounds stopped cleanly before splitting wide char"
                "你好      " (car (surface->lines surf)))
    (test-assert "wide-char clipped surface invariants hold"
                 (text-surface-check-invariants! surf)))

  ;; draw-behind, draw-with-content (overlay + skip), reactive thunks, fill-max-*, on-placed
  (let* ((surf (make-text-surface 3 7))
         (trace '())
         (dyn-off (cons 1 1))
         (dyn-bg (make-style #:bg (color-ansi16 4)))
         (dyn-title "T")
         (placed-log '())
         (chain (make-modifier-node-chain 'dyn)))
    (reconcile-modifier-chain!
     chain
     (modifier (offset (lambda () dyn-off))
               (draw-behind (lambda (_s _x _y _w _h) (set! trace (cons 'behind trace))))
               (draw-with-content (lambda (_s _x _y _w _h draw-next!)
                                    (set! trace (cons 'pre trace))
                                    (draw-next!)
                                    (set! trace (cons 'post trace))))
               (background (lambda () dyn-bg))
               (border #:kind 'ascii #:title (lambda () dyn-title))
               (on-placed (lambda (x y w h)
                            (set! placed-log (cons (list x y w h) placed-log))))))
    (let ((ps (modifier-chain-measure! chain (make-constraints #:max-w 7 #:max-h 3)
                                       (lambda (_c) (pack-size 5 2)))))
      (test-equal "offset keeps inner size" '(5 2) (list (unpack-size-w ps) (unpack-size-h ps)))
      (modifier-chain-draw! chain surf 0 0 5 2 (lambda (_s _x _y _w _h) (set! trace (cons 'leaf trace))))
      (test-equal "draw layering order" '(behind pre leaf post) (reverse trace))
      (test-equal "border title thunk rendered at offset (1,1)"
                  " +-T-+ " (list-ref (surface->lines surf) 1))
      (modifier-chain-notify-placed! chain 0 0 5 2)
      (modifier-chain-notify-placed! chain 0 0 5 2)
      (test-equal "on-placed deduplicated identical placement" '((1 1 5 2)) placed-log)
      (modifier-chain-detach! chain)
      (modifier-chain-attach! chain)
      (modifier-chain-notify-placed! chain 0 0 5 2)
      (test-equal "on-placed fired fresh after detach/re-attach"
                  '((1 1 5 2) (1 1 5 2)) placed-log)))

  ;; draw-with-content skipping draw-next! suppresses inner draw
  (let* ((surf (make-text-surface 1 4))
         (inner-ran? #f)
         (chain (make-modifier-node-chain 'skip)))
    (reconcile-modifier-chain!
     chain
     (modifier (draw-with-content (lambda (_s _x _y _w _h _next) #f))))
    (modifier-chain-measure! chain (tight-constraints 4 1) (lambda (_c) (pack-size 4 1)))
    (modifier-chain-draw! chain surf 0 0 4 1 (lambda (_s _x _y _w _h) (set! inner-ran? #t)))
    (test-assert "skipping draw-next! suppresses content" (not inner-ran?)))

  ;; fill-max-size bounded vs infinity
  (let ((chain (make-modifier-node-chain 'fill)))
    (reconcile-modifier-chain! chain (modifier (fill-max-size 0.5)))
    (let ((p-bnd (modifier-chain-measure! chain (make-constraints #:max-w 20 #:max-h 10)
                                          (lambda (c) (pack-size (constraints-min-w c) (constraints-min-h c)))))
          (p-inf (modifier-chain-measure! chain (make-constraints)
                                          (lambda (_c) (pack-size 3 2)))))
      (test-equal "fill-max-size 0.5 bounded = 10x5" '(10 5)
                  (list (unpack-size-w p-bnd) (unpack-size-h p-bnd)))
      (test-equal "fill-max-size under infinity uses natural size" '(3 2)
                  (list (unpack-size-w p-inf) (unpack-size-h p-inf)))))

  ;; parent-data & semantics folding (outer overrides inner)
  (let ((chain (make-modifier-node-chain 'meta)))
    (test-equal "empty chain parent-data is #f" #f (modifier-chain-parent-data chain))
    (test-equal "empty chain semantics is #f" #f (modifier-chain-semantics chain))
    (reconcile-modifier-chain!
     chain
     (modifier (weight 4.0 #:fill? #f)
               (align 'center)
               (z-index 2)
               (match-parent-size)
               (parent-data-modifier 'k 'outer)
               (weight 1.0 #:fill? #t)
               (parent-data-modifier 'k 'inner)
               (semantics #:role 'button #:label "Outer" #:state '((disabled . #t)))
               (semantics #:role 'link #:label "Inner" #:state '((disabled . #f) (checked . #t)))))
    (let ((pd (modifier-chain-parent-data chain))
          (sem (modifier-chain-semantics chain)))
      (test-equal "parent-data outer wins" '(4.0 #f center #t 2 outer)
                  (list (parent-data-weight pd)
                        (parent-data-fill? pd)
                        (parent-data-align pd)
                        (parent-data-match-parent-size? pd)
                        (parent-data-z-index pd)
                        (assq-ref (parent-data-extras pd) 'k)))
      (test-equal "semantics outer wins while merging disjoint state"
                  '(button "Outer" #t #t)
                  (list (assq-ref sem 'role)
                        (assq-ref sem 'label)
                        (assq-ref (assq-ref sem 'state) 'disabled)
                        (assq-ref (assq-ref sem 'state) 'checked))))))

;;; ============================================================================
;;; Group 4: Compiled Zero-Allocation Gates (Cell 1 & Cell 2 Whippet)
;;; ============================================================================

(test-group "compiled-zero-allocation-gate"
  (when %modifier-compiled?
    (let* ((chain (make-modifier-node-chain 'bench))
           (mod (modifier (background %default-style)
                          (padding 1)
                          (border #:kind 'rounded)
                          (size-in #:min-w 4 #:max-w 80 #:min-h 2 #:max-h 24)
                          (offset 1 2)))
           (_ (reconcile-modifier-chain! chain mod))
           (c (make-constraints #:min-w 0 #:max-w 80 #:min-h 0 #:max-h 24))
           (measure-reconcile
            (compile
             '(lambda (ch m warmup n)
                (define (run-loop count)
                  (let lp ((i 0))
                    (when (< i count)
                      (reconcile-modifier-chain! ch m)
                      (lp (+ i 1)))))
                (when (> warmup 0) (run-loop warmup))
                (define (ms count)
                  (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                         (_  (run-loop count))
                         (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                    (- x1 x0)))
                (let* ((s1 (ms 1)) (l1 (ms n))
                       (s2 (ms 1)) (l2 (ms n))
                       (s3 (ms 1)) (l3 (ms n)))
                  (min (abs (- l1 s1)) (abs (- l2 s2)) (abs (- l3 s3)))))
             #:env (current-module)
             #:to 'value
             #:optimization-level 2))
           (measure-layout
            (compile
             '(lambda (ch cs warmup n)
                (let ((inner (lambda (ic)
                               (pack-size (constrain-width ic 10)
                                          (constrain-height ic 4)))))
                  (define (run-loop count)
                    (let lp ((i 0))
                      (when (< i count)
                        (modifier-chain-measure! ch cs inner)
                        (lp (+ i 1)))))
                  (when (> warmup 0) (run-loop warmup))
                  (define (ms count)
                    (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                           (_  (run-loop count))
                           (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                      (- x1 x0)))
                  (let* ((s1 (ms 1)) (l1 (ms n))
                         (s2 (ms 1)) (l2 (ms n))
                         (s3 (ms 1)) (l3 (ms n)))
                    (min (abs (- l1 s1)) (abs (- l2 s2)) (abs (- l3 s3))))))
             #:env (current-module)
             #:to 'value
             #:optimization-level 2))
           (rec-bytes (measure-reconcile chain mod 5000 10000))
           (lay-bytes (measure-layout chain c 5000 10000)))
      (format #t "  [M2C-2 Step 2 0-alloc] 10k eq? reconcile delta=~a B~%" rec-bytes)
      (format #t "  [M2C-2 Step 2 0-alloc] 10k 5-node measure delta=~a B~%" lay-bytes)
      (test-equal "10k eq? reconcile-modifier-chain! allocated 0 bytes" 0 rec-bytes)
      (test-equal "10k 5-node modifier-chain-measure! allocated 0 bytes" 0 lay-bytes))))

;;; ============================================================================
;;; Group 5: M2C-2 Adversarial Critical Regressions (F-01, F-02)
;;; ============================================================================

(test-group "m2c2-adversarial-critical-regressions"
  ;; F-01: bidirectional (offset dx dy) <-> (offset thunk) preserves eq? node & never crashes
  (let* ((chain (make-modifier-node-chain 'off-owner))
         (c (make-constraints #:min-w 0 #:max-w 40 #:min-h 0 #:max-h 20))
         (inner (lambda (_ic) (pack-size 6 2)))
         (seen-dx #f) (seen-dy #f)
         (surf (make-text-surface 10 20)))
    (reconcile-modifier-chain! chain (offset 2 3))
    (let ((n0 (modifier-chain-head chain)))
      (modifier-chain-measure! chain c inner)
      (test-equal "F-01 initial static offset (2,3)" '(2 3)
                  (list (mn-coord-dx n0) (mn-coord-dy n0)))
      ;; Switch to pair-returning thunk
      (reconcile-modifier-chain! chain (offset (lambda () '(4 . 5))))
      (test-assert "F-01 static->thunk preserved eq? node" (eq? n0 (modifier-chain-head chain)))
      (modifier-chain-measure! chain c inner)
      (test-equal "F-01 thunk pair offset (4,5)" '(4 5)
                  (list (mn-coord-dx n0) (mn-coord-dy n0)))
      ;; Switch to packed-offset-returning thunk
      (reconcile-modifier-chain! chain (offset (lambda () (pack-offset -2 1))))
      (test-assert "F-01 thunk->packed-thunk preserved eq? node" (eq? n0 (modifier-chain-head chain)))
      (modifier-chain-measure! chain c inner)
      (test-equal "F-01 packed offset (-2,1)" '(-2 1)
                  (list (mn-coord-dx n0) (mn-coord-dy n0)))
      ;; Switch back to static (dx dy)
      (reconcile-modifier-chain! chain (offset 0 0))
      (test-assert "F-01 thunk->static preserved eq? node" (eq? n0 (modifier-chain-head chain)))
      (modifier-chain-measure! chain c inner)
      (modifier-chain-draw! chain surf 1 2 6 2
                            (lambda (_s cx cy _w _h) (set! seen-dx cx) (set! seen-dy cy)))
      (test-equal "F-01 back to static (0,0) draw origin" '(1 2) (list seen-dx seen-dy))
      ;; Negative raw integer rejected as packed offset
      (reconcile-modifier-chain! chain (offset (lambda () -5)))
      (test-assert "F-01 rejects negative raw int from offset thunk"
                   (raises-assertion? (lambda () (modifier-chain-measure! chain c inner))))
      (modifier-chain-reset! chain)))

  ;; F-02A: Prepending CAP_DRAW before measured CAP_LAYOUT inherits outer (w,h) without re-layout
  (let* ((chain (make-modifier-node-chain 'f02a))
         (c (make-constraints #:min-w 0 #:max-w 20 #:min-h 0 #:max-h 10))
         (st (make-style #:fg (color-ansi16 2)))
         (surf (make-text-surface 8 12)))
    (reconcile-modifier-chain! chain (padding 2))
    (let ((ps (modifier-chain-measure! chain c (lambda (_ic) (pack-size 6 2)))))
      (test-equal "F-02A measured padded size 10x6" (list 10 6)
                  (list (unpack-size-w ps) (unpack-size-h ps))))
    (let ((d (reconcile-modifier-chain! chain (modifier (background st #:glyph #\#) (padding 2)))))
      (test-equal "F-02A prepending background only sets DIRTY_DRAW" DIRTY_DRAW d))
    ;; Draw WITHOUT re-measuring!
    (modifier-chain-draw! chain surf 0 0 6 2 (lambda (_s _x _y _w _h) #t))
    (test-equal "F-02A top-left (0,0) painted #" "#" (surface-cell-string surf 0 0))
    (test-equal "F-02A bottom-right outer (5,9) painted #" "#" (surface-cell-string surf 5 9))
    (test-equal "F-02A outside (5,10) stays blank" " " (surface-cell-string surf 5 10))
    (test-equal "F-02A outside (6,9) stays blank" " " (surface-cell-string surf 6 9))
    (modifier-chain-check-invariants! chain)
    (modifier-chain-reset! chain))

  ;; F-02B: Reordering [background, padding] <-> [padding, background] symmetrically dirties both & stays in bounds
  (let* ((chain (make-modifier-node-chain 'f02b))
         (c (make-constraints #:min-w 0 #:max-w 20 #:min-h 0 #:max-h 10))
         (st (make-style #:fg (color-ansi16 3)))
         (surf (make-text-surface 10 12)))
    (reconcile-modifier-chain! chain (modifier (background st #:glyph #\#) (padding 2)))
    (modifier-chain-measure! chain c (lambda (_ic) (pack-size 4 2))) ;; outer 8x6
    (let ((d (reconcile-modifier-chain! chain (modifier (padding 2) (background st #:glyph #\#)))))
      (test-assert "F-02B reorder dirties both LAYOUT and DRAW"
                   (and (not (= (logand d DIRTY_LAYOUT) 0))
                        (not (= (logand d DIRTY_DRAW) 0)))))
    ;; Even before re-measure, bottom-up sync reset background to (-1,-1) so it paints inner 4x2 at (2,2)!
    (modifier-chain-draw! chain surf 0 0 4 2 (lambda (_s _x _y _w _h) #t))
    (test-equal "F-02B outer (0,0) blank after reorder" " " (surface-cell-string surf 0 0))
    (test-equal "F-02B inner (2,2) painted #" "#" (surface-cell-string surf 2 2))
    (test-equal "F-02B inner (3,5) painted #" "#" (surface-cell-string surf 3 5))
    (test-equal "F-02B past inner (3,6) blank (no bleed)" " " (surface-cell-string surf 3 6))
    (test-equal "F-02B past inner (4,5) blank (no bleed)" " " (surface-cell-string surf 4 5))
    (modifier-chain-check-invariants! chain)
    (modifier-chain-reset! chain))

  ;; F-02C: Custom CAP_LAYOUT | CAP_DRAW receives exact (cw,ch) without manual set-mn-coord-w/h!
  (let* ((chain (make-modifier-node-chain 'f02c))
         (got-wh #f)
         (custom (make-modifier-element
                  #:type-tag 'custom-ld
                  #:caps (logior CAP_LAYOUT CAP_DRAW)
                  #:props #t
                  #:equal-fn eq?
                  #:create-fn (lambda (_p)
                                (make-modifier-node
                                 #:type-tag 'custom-ld
                                 #:kind-mask (logior CAP_LAYOUT CAP_DRAW)
                                 #:layout-fn (lambda (_n _c _in) (pack-size 7 3))
                                 #:draw-fn (lambda (n s x y cw ch iw ih idfn)
                                             (set! got-wh (list cw ch))
                                             (modifier-node-draw-next! n s x y iw ih idfn))))
                  #:update-fn (lambda (_n _p) DIRTY_NONE)))
         (surf (make-text-surface 5 10)))
    (reconcile-modifier-chain! chain custom)
    (modifier-chain-measure! chain (tight-constraints 10 5) (lambda (_ic) (pack-size 2 1)))
    (modifier-chain-draw! chain surf 0 0 2 1 (lambda (_s _x _y _w _h) #t))
    (test-equal "F-02C custom CAP_LAYOUT|CAP_DRAW gets cw=7 ch=3" '(7 3) got-wh)
    (modifier-chain-reset! chain))

  ;; F-09: focus-target blur callback preserved when disabled without repeating #:on-focus-change
  (let* ((events '())
         (cb (lambda (focused?) (set! events (cons focused? events))))
         (chain (make-modifier-node-chain 'f09-mod)))
    (modifier-chain-attach! chain)
    (reconcile-modifier-chain! chain (focus-target #:id 'btn #:enabled? #t #:on-focus-change cb))
    (let ((mn (modifier-chain-head chain)))
      (set-focus-node-focused! mn #t)
      (test-equal "F-09 focus gained delivered #t" '(#t) events)
      (reconcile-modifier-chain! chain (focus-target #:id 'btn #:enabled? #f))
      (test-assert "F-09 focus cleared on disable" (not (focus-node-focused? mn)))
      (test-equal "F-09 blur callback preserved & delivered #f" '(#f #t) events))
    (modifier-chain-reset! chain)))

;;; ============================================================================
;;; Group 6: M2C-2 Adversarial High Batch 2 Regressions (F-10, F-11, F-14a)
;;; ============================================================================

(test-group "m2c2-adversarial-high-batch-2-modifier"
  ;; F-10: background #:glyph eagerly rejects control chars, C1, surrogates, width-0 & width-2
  (test-assert "F-10 rejects #\\nul"
               (raises-assertion? (lambda () (background %default-style #:glyph #\nul))))
  (test-assert "F-10 rejects #\\esc"
               (raises-assertion? (lambda () (background %default-style #:glyph #\esc))))
  (test-assert "F-10 rejects #\\newline"
               (raises-assertion? (lambda () (background %default-style #:glyph #\newline))))
  (test-assert "F-10 rejects C1 #x9b"
               (raises-assertion? (lambda () (background %default-style #:glyph (integer->char #x9b)))))
  (test-assert "F-10 rejects surrogate #xd800"
               (raises-assertion? (lambda () (background %default-style #:glyph #xd800))))
  (test-assert "F-10 rejects width-0 combining #x0301"
               (raises-assertion? (lambda () (background %default-style #:glyph #x0301))))
  (test-assert "F-10 rejects width-2 CJK #\\中"
               (raises-assertion? (lambda () (background %default-style #:glyph #\中))))
  (let* ((surf (make-text-surface 1 3))
         (chain (make-modifier-node-chain 'f10-ok)))
    (reconcile-modifier-chain! chain (background %default-style #:glyph #\░))
    (modifier-chain-draw! chain surf 0 0 3 1 (lambda (_s _x _y _w _h) #t))
    (test-equal "F-10 accepts valid width-1 shade glyph" "░" (surface-cell-string surf 0 1))
    (modifier-chain-reset! chain))

  ;; F-11: pack-offset, unpack-offset-*, & offset bounds enforcement
  (let ((lo (pack-offset %min-packed-offset %max-packed-offset))
        (hi (pack-offset %max-packed-offset %min-packed-offset)))
    (test-equal "F-11 pack-offset min/max round-trip"
                (list %min-packed-offset %max-packed-offset)
                (list (unpack-offset-dx lo) (unpack-offset-dy lo)))
    (test-equal "F-11 pack-offset max/min round-trip"
                (list %max-packed-offset %min-packed-offset)
                (list (unpack-offset-dx hi) (unpack-offset-dy hi))))
  (test-assert "F-11 pack-offset rejects dx > 524287"
               (raises-assertion? (lambda () (pack-offset 524288 0))))
  (test-assert "F-11 pack-offset rejects dx < -524288"
               (raises-assertion? (lambda () (pack-offset -524289 0))))
  (test-assert "F-11 pack-offset rejects dy > 524287"
               (raises-assertion? (lambda () (pack-offset 0 524288))))
  (test-assert "F-11 2-arg offset rejects out-of-range dx"
               (raises-assertion? (lambda () (offset 524288 0))))
  (let ((chain (make-modifier-node-chain 'f11-thunk)))
    (reconcile-modifier-chain! chain (offset (lambda () '(0 . 524288))))
    (test-assert "F-11 pair thunk offset rejects out-of-range dy"
                 (raises-assertion?
                  (lambda () (modifier-chain-measure! chain (tight-constraints 4 1)
                                                      (lambda (_c) (pack-size 2 1))))))
    (modifier-chain-reset! chain))

  ;; F-14a: Throwing on-detach! / on-attach! / update-fn preserves invariants & never poisons Fast Path 1
  (let* ((chain (make-modifier-node-chain 'f14a))
         (throw-attach? #t)
         (throw-detach? #t)
         (sib-attached? #f)
         (sib-detached? #f)
         (mk-bomb
          (lambda (tag)
            (make-modifier-element
             #:type-tag tag
             #:caps CAP_DRAW
             #:props tag
             #:equal-fn eq?
             #:create-fn (lambda (p)
                           (make-modifier-node
                            #:type-tag tag
                            #:kind-mask CAP_DRAW
                            #:props p
                            #:on-attach! (lambda (_n)
                                           (when throw-attach?
                                             (error "attach boom")))
                            #:on-detach! (lambda (_n)
                                           (when throw-detach?
                                             (error "detach boom")))))
             #:update-fn (lambda (_n _p) DIRTY_DRAW))))
         (mk-sib
          (lambda (tag)
            (make-modifier-element
             #:type-tag tag
             #:caps CAP_DRAW
             #:props tag
             #:equal-fn eq?
             #:create-fn (lambda (p)
                           (make-modifier-node
                            #:type-tag tag
                            #:kind-mask CAP_DRAW
                            #:props p
                            #:on-attach! (lambda (_n) (set! sib-attached? #t))
                            #:on-detach! (lambda (_n) (set! sib-detached? #t))))
             #:update-fn (lambda (_n _p) DIRTY_DRAW))))
         (mod-pair (modifier (mk-bomb 'b1) (mk-sib 's1))))
    (modifier-chain-attach! chain)
    (let ((threw? #f))
      (with-exception-handler
        (lambda (_ex) (set! threw? #t))
        (lambda () (reconcile-modifier-chain! chain mod-pair))
        #:unwind? #t)
      (test-assert "F-14a on-attach! throw propagated" threw?))
    (test-assert "F-14a sibling on-attach! still ran despite bomb throw" sib-attached?)
    (test-assert "F-14a chain passes invariants after on-attach! throw"
                 (modifier-chain-check-invariants! chain))
    ;; Retry with same eq? mod-pair must NOT skip via poisoned Fast Path 1!
    (set! throw-attach? #f)
    (reconcile-modifier-chain! chain mod-pair)
    (test-assert "F-14a chain still passes invariants after retry"
                 (modifier-chain-check-invariants! chain))
    ;; Now remove both nodes while bomb's on-detach! throws
    (let ((threw? #f))
      (with-exception-handler
        (lambda (_ex) (set! threw? #t))
        (lambda () (reconcile-modifier-chain! chain %empty-modifier))
        #:unwind? #t)
      (test-assert "F-14a on-detach! throw propagated" threw?))
    (test-assert "F-14a sibling on-detach! still ran despite bomb throw" sib-detached?)
    (test-equal "F-14a chain cleanly emptied despite on-detach! throw" 0 (modifier-chain-count chain))
    (test-assert "F-14a chain passes invariants after on-detach! throw"
                 (modifier-chain-check-invariants! chain))
    (modifier-chain-reset! chain)))

(finish-test-suite! "guixmacs-ui-modifier")
