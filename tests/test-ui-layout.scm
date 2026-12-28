;;; guixmacs --- SRFI-64 unit & zero-alloc suite for Layout Engine, Subcompose Pool & Focus (M2C-2 Step 3)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-64)
             (system base compile)
             (system vm program)
             (guixmacs result)
             (guixmacs sumtree)
             (guixmacs compose snapshot)
             (guixmacs compose runtime)
             (guixmacs compose macros)
             (guixmacs ui design)
             (guixmacs tty surface)
             (guixmacs tty input)
             (guixmacs ui modifier)
             (guixmacs ui layout))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-ui-layout.scm"))
                "/test-support.scm"))

(define (compiled-layout-proc? proc suffix)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file)
                     (string-suffix? suffix file)))))))

(define %layout-compiled?
  (and (compiled-layout-proc? layout-tree-measure! "layout.scm")
       (compiled-layout-proc? measure-layout-node! "layout.scm")))

(define (raises-assertion? thunk)
  (let ((caught #f))
    (with-exception-handler
      (lambda (ex) (set! caught (assertion-failure? ex)))
      thunk
      #:unwind? #t)
    caught))

(define* (make-fixed-leaf tag w h #:key (mod %empty-modifier) (draw-fn #f))
  (make-layout-node
   #:tag tag
   #:modifier mod
   #:measure-policy (lambda (_n c)
                      (pack-size (constrain-width c w)
                                 (constrain-height c h)))
   #:draw-fn draw-fn))

(test-begin "guixmacs-ui-layout")

;;; ============================================================================
;;; Group 1: Single-Pass INV-LAY2, Measure Cache & 3-Phase MVCC Isolation
;;; ============================================================================

(test-group "single-pass-inv-lay2-and-measure-cache"
  ;; 1. Double measurement raises &assertion-failure (fresh and cached!)
  (let* ((child (make-fixed-leaf 'kid 5 3))
         (bad-parent (make-layout-node
                      #:tag 'bad
                      #:measure-policy (lambda (n c)
                                         (let ((k (car (layout-node-children n))))
                                           (measure-layout-node! k c)
                                           (measure-layout-node! k c))))))
    (layout-node-insert-child! bad-parent 0 child)
    (test-assert "INV-LAY2 catches double-measure of dirty child"
                 (raises-assertion?
                  (lambda () (layout-tree-measure! bad-parent (tight-constraints 20 10))))))
  (let* ((child (make-fixed-leaf 'cached-kid 5 3))
         (double-now? #f)
         (parent (make-layout-node
                  #:tag 'p
                  #:measure-policy (lambda (n c)
                                     (let ((k (car (layout-node-children n))))
                                       (let ((ps (measure-layout-node! k c)))
                                         (when double-now?
                                           (measure-layout-node! k c))
                                         (place-layout-node! k 0 0)
                                         ps))))))
    (layout-node-insert-child! parent 0 child)
    (layout-tree-measure! parent (tight-constraints 20 10))
    (set! double-now? #t)
    (layout-node-mark-layout-dirty! parent)
    (test-assert "INV-LAY2 catches double-measure even on Measure Cache hit"
                 (raises-assertion?
                  (lambda () (layout-tree-measure! parent (tight-constraints 20 10))))))

  ;; 2. Measure Cache skips clean sibling while re-measuring dirty sibling
  ;;    + 3-Phase MVCC isolation ('draw vs 'layout)
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (draw-st (make-state #\A))
         (off-st  (make-state 1))
         (m-a 0)
         (m-b 0)
         (d-a 0)
         (leaf-a (make-layout-node
                  #:tag 'a
                  #:measure-policy (lambda (_n _c)
                                     (set! m-a (+ m-a 1))
                                     (pack-size 4 1))
                  #:draw-fn (lambda (_n s x y _w _h)
                              (set! d-a (+ d-a 1))
                              (surface-put-cluster! s y x 1 (char->integer (state-ref draw-st)) %default-style))))
         (leaf-b (make-layout-node
                  #:tag 'b
                  #:modifier (offset (lambda () (cons (state-ref off-st) 0)))
                  #:measure-policy (lambda (_n _c)
                                     (set! m-b (+ m-b 1))
                                     (pack-size 3 1))))
         (root (make-layout-node
                #:tag 'root
                #:measure-policy (make-flex-measure-policy 'horizontal)))
         (surf (make-text-surface 4 20)))
    (layout-node-attach-subtree! root fobs #f)
    (layout-node-insert-child! root 0 leaf-a)
    (layout-node-insert-child! root 1 leaf-b)
    (layout-tree-measure! root (tight-constraints 20 4))
    (layout-tree-draw! root surf)
    (test-equal "initial measure counts = (1 1), draw = 1" '(1 1 1) (list m-a m-b d-a))
    (test-equal "initial draw painted A" "A" (surface-cell-string surf 0 0))

    ;; Mutate 'draw-only state -> 0 layout re-measures, draw re-runs!
    (call-with-mutable-snapshot (lambda () (state-set! draw-st #\Z)))
    (layout-tree-drain-dirty! root)
    (test-assert "draw-only write marks needs-draw? #t" (layout-tree-needs-draw? root))
    (test-assert "draw-only write keeps needs-layout? #f" (not (layout-tree-needs-layout? root)))
    (layout-tree-measure! root (tight-constraints 20 4))
    (test-equal "draw-only write executed 0 re-measures" '(1 1) (list m-a m-b))
    (layout-tree-draw! root surf)
    (test-equal "draw-only write repainted Z" "Z" (surface-cell-string surf 0 0))
    (test-equal "draw-only write ran draw-fn once more" 2 d-a)

    ;; Mutate 'layout-only state on leaf-b -> leaf-b re-measures, leaf-a hits Measure Cache!
    (call-with-mutable-snapshot (lambda () (state-set! off-st 3)))
    (layout-tree-drain-dirty! root)
    (test-assert "layout-only write marks needs-layout? #t" (layout-tree-needs-layout? root))
    (layout-tree-measure! root (tight-constraints 20 4))
    (test-equal "layout-only write re-measured b ONLY (a hit cache!)" '(1 2) (list m-a m-b))
    (test-assert "layout tree invariants hold" (layout-node-check-invariants! root))
    (layout-node-dispose-subtree! root)
    (frame-observer-stop! fobs)))

;;; ============================================================================
;;; Group 2: Built-In Measure Policies, z-index Stacking & Clipping Nesting
;;; ============================================================================

(test-group "builtin-measure-policies-and-clipping"
  ;; 1. Box: 9-way alignment, 2-stage match-parent-size & z-index stacking
  (let* ((surf (make-text-surface 5 10))
         (box (make-layout-node
               #:tag 'box
               #:measure-policy (make-box-measure-policy #:alignment 'center)))
         (bg-fill (make-layout-node
                   #:tag 'bg-fill
                   #:modifier (modifier (match-parent-size)
                                        (z-index 0)
                                        (background %default-style #:glyph #\.))))
         (hi-z (make-fixed-leaf 'hi 3 1
                                #:mod (modifier (align 'center)
                                                (z-index 5)
                                                (background %default-style #:glyph #\H))))
         (lo-z (make-fixed-leaf 'lo 5 1
                                #:mod (modifier (align 'center)
                                                (z-index 1)
                                                (background %default-style #:glyph #\L))))
         (br (make-fixed-leaf 'br 2 1
                              #:mod (modifier (align 'bottom-end)
                                              (background %default-style #:glyph #\R)))))
    (layout-node-insert-child! box 0 hi-z)
    (layout-node-insert-child! box 1 lo-z)
    (layout-node-insert-child! box 2 bg-fill)
    (layout-node-insert-child! box 3 br)
    (layout-tree-measure! box (tight-constraints 10 5))
    (test-equal "match-parent-size measured at tight 10x5"
                '(10 5) (list (layout-node-width bg-fill) (layout-node-height bg-fill)))
    (layout-tree-draw! box surf)
    (test-equal "z-index paints H over L over dots; bottom-end paints RR"
                '(".........."
                  ".........."
                  "..LHHHL..."
                  ".........."
                  "........RR")
                (surface->lines surf))
    (test-assert "box invariants hold" (layout-node-check-invariants! box))
    (layout-node-dispose-subtree! box))

  ;; 2. Row: weighted largest-remainder (10 / 3 -> 4, 3, 3), fill?=#f, unbounded fallback
  (let* ((row (make-layout-node
               #:tag 'row
               #:measure-policy (make-flex-measure-policy 'horizontal)))
         (w1 (make-fixed-leaf 'w1 1 1 #:mod (weight 1.0)))
         (w2 (make-fixed-leaf 'w2 1 1 #:mod (weight 1.0)))
         (w3 (make-fixed-leaf 'w3 1 1 #:mod (weight 1.0))))
    (layout-node-insert-child! row 0 w1)
    (layout-node-insert-child! row 1 w2)
    (layout-node-insert-child! row 2 w3)
    (layout-tree-measure! row (tight-constraints 10 1))
    (test-equal "largest-remainder weights sum to 10 (4 3 3)"
                '(4 3 3) (list (layout-node-width w1) (layout-node-width w2) (layout-node-width w3)))
    (test-equal "weighted x positions (0 4 7)"
                '(0 4 7) (list (layout-node-x w1) (layout-node-x w2) (layout-node-x w3)))
    ;; Unbounded main axis falls back to natural widths (1 1 1)
    (layout-tree-measure! row (make-constraints #:max-h 4))
    (test-equal "unbounded row uses natural child widths"
                '(1 1 1) (list (layout-node-width w1) (layout-node-width w2) (layout-node-width w3)))
    ;; fill? = #f allows child to stay smaller than allocated share
    (set-layout-node-modifier! w2 (weight 1.0 #:fill? #f))
    (layout-tree-measure! row (tight-constraints 10 1))
    (test-equal "fill?=#f keeps natural width 1 while fill?=#t expands"
                '(4 1 3) (list (layout-node-width w1) (layout-node-width w2) (layout-node-width w3)))
    (layout-node-dispose-subtree! row))

  ;; 3. All 6 flex arrangements
  (let ()
    (define (positions-for arr)
      (let ((r (make-layout-node
                #:tag 'r
                #:measure-policy (make-flex-measure-policy 'horizontal #:arrangement arr)))
            (a (make-fixed-leaf 'a 2 1))
            (b (make-fixed-leaf 'b 2 1))
            (c (make-fixed-leaf 'c 2 1)))
        (layout-node-insert-child! r 0 a)
        (layout-node-insert-child! r 1 b)
        (layout-node-insert-child! r 2 c)
        (layout-tree-measure! r (tight-constraints 12 1))
        (list (layout-node-x a) (layout-node-x b) (layout-node-x c))))
    (test-equal "arrangement start"         '(0 2 4) (positions-for 'start))
    (test-equal "arrangement center"        '(3 5 7) (positions-for 'center))
    (test-equal "arrangement end"           '(6 8 10) (positions-for 'end))
    (test-equal "arrangement space-between" '(0 5 10) (positions-for 'space-between))
    (test-equal "arrangement space-around"  '(1 5 9) (positions-for 'space-around))
    (test-equal "arrangement space-evenly"  '(2 6 9) (positions-for 'space-evenly)))

  ;; 4. Column stretch + nested padding -> border -> clip-to-bounds clipping overflowing child
  (let* ((surf (make-text-surface 5 10))
         (col (make-layout-node
               #:tag 'col
               #:modifier (modifier (padding 1)
                                    (border #:kind 'rounded)
                                    (padding 1)
                                    (clip-to-bounds))
               #:measure-policy (make-flex-measure-policy 'vertical #:cross-alignment 'stretch)))
         (kid (make-layout-node
               #:tag 'overflow-kid
               #:measure-policy (lambda (_n c) (pack-size (constraints-max-w c) 1))
               #:draw-fn (lambda (_n s x y _w _h)
                           (surface-draw-string! s x y "ABCDEFGHIJ")))))
    (layout-node-insert-child! col 0 kid)
    (layout-tree-measure! col (tight-constraints 10 5))
    (layout-tree-draw! col surf)
    (test-equal "nested border + padding + clip-to-bounds clips overflowing child"
                '("          "
                  " ╭──────╮ "
                  " │ABCDEF│ "
                  " ╰──────╯ "
                  "          ")
                (surface->lines surf))
    (test-assert "clipped surface invariants hold" (text-surface-check-invariants! surf))
    (layout-node-dispose-subtree! col))

  ;; 5. SplitPane: ratio, fixed-first, fixed-second & min clamping under tiny bounds
  (let ()
    (define (split-widths opts cw ch)
      (let ((sp (make-layout-node
                 #:tag 'sp
                 #:measure-policy (apply make-split-pane-measure-policy 'horizontal opts)))
            (p1 (make-fixed-leaf 'p1 1 1))
            (p2 (make-fixed-leaf 'p2 1 1)))
        (layout-node-insert-child! sp 0 p1)
        (layout-node-insert-child! sp 1 p2)
        (layout-tree-measure! sp (tight-constraints cw ch))
        (list (layout-node-width p1) (layout-node-x p2) (layout-node-width p2))))
    (test-equal "split ratio 0.5 with divider on 11 cols" '(5 6 5)
                (split-widths '(#:ratio 0.5 #:divider? #t) 11 4))
    (test-equal "split fixed-first 3 without divider on 10 cols" '(3 3 7)
                (split-widths '(#:fixed-first 3 #:divider? #f) 10 4))
    (test-equal "split fixed-second 4 with divider on 11 cols" '(6 7 4)
                (split-widths '(#:fixed-second 4 #:divider? #t) 11 4))
    (test-equal "split min clamping on tiny 2x2" '(1 2 0)
                (split-widths '(#:ratio 0.1 #:min-first 1 #:min-second 1 #:divider? #t) 2 2))
    (test-equal "split zero bounds 0x0 safe" '(0 0 0)
                (split-widths '(#:ratio 0.5 #:min-first 5 #:divider? #t) 0 0))))

;;; ============================================================================
;;; Group 3: SubcomposeLayout Reuse Pool (INV-LAY3) & CompositionLocal Flow
;;; ============================================================================

(test-group "subcompose-layout-reuse-pool-inv-lay3"
  (let* ((events '())
         (seen-node-by-item (make-hash-table 16))
         (seen-mod-by-item  (make-hash-table 16))
         (item-nodes '())
         (theme-loc (make-composition-local (lambda () 'light) #:name 'sub-theme))
         (draw-tint (make-state #\o))
         (range-items '(0 1 2 3))
         (host (make-layout-node #:tag 'sub-host))
         (sc (layout-node-ensure-subcompose-state! host #:max-pool-per-type 2))
         (fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (surf (make-text-surface 4 10)))
    (define (log! ev) (set! events (cons ev events)))
    (define-composable (row-item item-id)
      (disposable-effect (item-id)
        (log! (list 'enter item-id))
        (lambda () (log! (list 'exit item-id))))
      (let ((theme (current-composition-local theme-loc)))
        (emit-node
         (lambda () (make-layout-node #:tag 'row-item))
         ((set-layout-node-tag! (list 'item item-id theme))
          (set-layout-node-modifier!
           (modifier (height 1)
                     (background %default-style #:glyph (if (eq? theme 'dark) #\# #\.))))
          (set-layout-node-draw-fn!
           (lambda (_n s x y _w _h)
             (surface-put-cluster! s y x 1 (char->integer (state-ref draw-tint)) %default-style)))))))
    (set-layout-node-measure-policy!
     host
     (lambda (_n c)
       (let ((y 0)
             (kids '()))
         (for-each
          (lambda (id)
            (let ((slot-kids (subcompose-slot! sc id 'row (lambda () (row-item id)))))
              (for-each
               (lambda (k)
                 (hash-set! seen-node-by-item id k)
                 (hash-set! seen-mod-by-item id (modifier-chain-head (layout-node-modifier-chain k)))
                 (measure-layout-node! k (make-constraints #:max-w (constraints-max-w c) #:max-h 1))
                 (place-layout-node! k 0 y)
                 (set! y (+ y 1))
                 (set! kids (cons k kids)))
               slot-kids)))
          range-items)
         (set! item-nodes (reverse kids))
         (pack-size (constraints-max-w c) y))))
    (layout-node-attach-subtree! host fobs #f)
    (subcompose-set-parent-locals! sc (sumtree-map-insert (make-sumtree-map <)
                                                          (composition-local-id theme-loc) 'light))

    ;; Initial pass: items 0..3
    (layout-tree-measure! host (tight-constraints 10 4))
    (layout-tree-draw! host surf)
    (test-equal "initial active=4 pool=0" '(4 0) (list (subcompose-active-count sc) (subcompose-pool-count sc)))
    (test-equal "initial enter events 0..3"
                '((enter 0) (enter 1) (enter 2) (enter 3)) (reverse events))
    (test-assert "initial subcompose invariants hold" (layout-node-check-invariants! host))

    ;; Active subcomposed slot 'draw-only MVCC mutation -> host draw-dirty ONLY (not layout-dirty!)
    (call-with-mutable-snapshot (lambda () (state-set! draw-tint #\X)))
    (layout-tree-drain-dirty! host)
    (test-assert "subcomposed draw write marks host needs-draw? #t" (layout-tree-needs-draw? host))
    (test-assert "subcomposed draw write keeps host needs-layout? #f" (not (layout-tree-needs-layout? host)))

    ;; Scroll 0..3 -> 2..5: items 0 & 1 pool (LIFO/FIFO effects exit), items 4 & 5 RECYCLE eq? nodes!
    (set! events '())
    (let ((n0 (hash-ref seen-node-by-item 0))
          (n1 (hash-ref seen-node-by-item 1))
          (m0 (hash-ref seen-mod-by-item 0))
          (m1 (hash-ref seen-mod-by-item 1)))
      (set! range-items '(2 3 4 5))
      (layout-node-mark-layout-dirty! host)
      (layout-tree-measure! host (tight-constraints 10 4))
      (test-equal "after scroll 2..5 active=4 pool=2"
                  '(4 2) (list (subcompose-active-count sc) (subcompose-pool-count sc)))
      (test-equal "pooled slots 0 and 1 exited effects"
                  '((enter 4) (enter 5) (exit 0) (exit 1)) (reverse events))
      (test-assert "subcompose invariants hold after pooling" (layout-node-check-invariants! host))

      ;; Scroll 2..5 -> 10..13: pool has 2 entries (0, 1) -> 10 & 11 recycle eq? nodes & modifiers!
      (set! events '())
      (set! range-items '(10 11 12 13))
      (layout-node-mark-layout-dirty! host)
      (layout-tree-measure! host (tight-constraints 10 4))
      (let ((n10 (hash-ref seen-node-by-item 10))
            (n11 (hash-ref seen-node-by-item 11))
            (m10 (hash-ref seen-mod-by-item 10))
            (m11 (hash-ref seen-mod-by-item 11)))
        (test-assert "recycled items 10/11 reused eq? <layout-node>s from pool"
                     (or (and (eq? n10 n0) (eq? n11 n1))
                         (and (eq? n10 n1) (eq? n11 n0))))
        (test-assert "recycled items 10/11 reused eq? <modifier-node>s from pool"
                     (or (and (eq? m10 m0) (eq? m11 m1))
                         (and (eq? m10 m1) (eq? m11 m0))))
        ;; Pool capped strictly at max-pool-per-type = 2 even though 4 items (2,3,4,5) left!
        (test-equal "reuse pool strictly capped at max-pool-per-type=2"
                    2 (subcompose-pool-count sc 'row))
        (test-assert "subcompose invariants hold after recycling & overflow dispose"
                     (layout-node-check-invariants! host))))

    ;; Parent CompositionLocal update propagates to active slots
    (subcompose-set-parent-locals! sc (sumtree-map-insert (make-sumtree-map <)
                                                          (composition-local-id theme-loc) 'dark))
    (layout-tree-measure! host (tight-constraints 10 4))
    (test-equal "updated CompositionLocal flowed into subcomposed slot tags"
                '(item 10 dark) (layout-node-tag (car item-nodes)))

    ;; Duplicate slot-id in same pass rejected
    (set-layout-node-measure-policy!
     host
     (lambda (_n _c)
       (subcompose-slot! sc 'dup 'row (lambda () (row-item 1)))
       (subcompose-slot! sc 'dup 'row (lambda () (row-item 2)))
       (pack-size 10 4)))
    (layout-node-mark-layout-dirty! host)
    (test-assert "duplicate slot-id raises assertion"
                 (raises-assertion? (lambda () (layout-tree-measure! host (tight-constraints 10 4)))))

    (layout-node-dispose-subtree! host)
    (frame-observer-stop! fobs)))

;;; ============================================================================
;;; Group 4: Focus Ring & Two-Phase Key Routing
;;; ============================================================================

(test-group "focus-ring-and-two-phase-key-routing"
  (let* ((trace '())
         (log! (lambda (ev) (set! trace (cons ev trace))))
         (preview-block? #f)
         (leaf-consume? #f)
         (root (make-layout-node
                #:tag 'root
                #:modifier (modifier (on-preview-key-event (lambda (_e)
                                                             (log! 'root-preview)
                                                             preview-block?))
                                     (on-key-event (lambda (_e)
                                                     (log! 'root-bubble)
                                                     #t)))))
         (plain-branch (make-fixed-leaf 'plain 2 1))
         (mid (make-layout-node
               #:tag 'mid
               #:modifier (modifier (on-preview-key-event (lambda (_e) (log! 'mid-preview) #f))
                                    (on-key-event (lambda (_e) (log! 'mid-bubble) #f)))))
         (f1 (make-fixed-leaf 'f1 2 1
                              #:mod (modifier (focus-target #:id 'f1 #:enabled? #t)
                                              (on-preview-key-event (lambda (_e) (log! 'f1-preview) #f))
                                              (on-key-event (lambda (_e) (log! 'f1-bubble) leaf-consume?)))))
         (f-dis (make-fixed-leaf 'f-dis 2 1
                                 #:mod (focus-target #:id 'f-dis #:enabled? #f)))
         (f2 (make-fixed-leaf 'f2 2 1
                              #:mod (focus-target #:id 'f2 #:enabled? #t)))
         (fm (make-focus-manager root))
         (ev (make-key-event #\a)))
    (layout-node-attach-subtree! root #f #f)
    (layout-node-insert-child! root 0 plain-branch)
    (layout-node-insert-child! root 1 mid)
    (layout-node-insert-child! mid 0 f1)
    (layout-node-insert-child! mid 1 f-dis)
    (layout-node-insert-child! root 2 f2)

    ;; plain-branch has 0 CAP_FOCUS bits (O(1) pruned)
    (test-equal "plain branch lacks CAP_FOCUS"
                0 (logand (layout-node-subtree-cap-mask plain-branch) CAP_FOCUS))

    ;; focus-next! / focus-prev! skip disabled node & wrap around
    (focus-next! fm)
    (test-equal "first focus-next! selects f1" 'f1 (focus-current-id fm))
    (focus-next! fm)
    (test-equal "second focus-next! skips f-dis -> f2" 'f2 (focus-current-id fm))
    (focus-next! fm)
    (test-equal "third focus-next! wraps to f1" 'f1 (focus-current-id fm))
    (focus-prev! fm)
    (test-equal "focus-prev! wraps to f2" 'f2 (focus-current-id fm))
    (test-assert "request-focus! 'f1 succeeds" (request-focus! fm 'f1))
    (test-equal "current focus is f1" 'f1 (focus-current-id fm))

    ;; Two-phase capture-then-bubble ordering
    (set! trace '())
    (test-assert "key consumed by root-bubble" (dispatch-key-to-layout! root fm ev))
    (test-equal "exact preview->bubble order"
                '(root-preview mid-preview f1-preview f1-bubble mid-bubble root-bubble)
                (reverse trace))

    ;; Leaf consumes in bubble -> mid/root bubble skipped
    (set! trace '())
    (set! leaf-consume? #t)
    (dispatch-key-to-layout! root fm ev)
    (test-equal "leaf bubble stopped propagation"
                '(root-preview mid-preview f1-preview f1-bubble)
                (reverse trace))

    ;; Root preview short-circuits everything
    (set! trace '())
    (set! preview-block? #t)
    (dispatch-key-to-layout! root fm ev)
    (test-equal "root preview short-circuited" '(root-preview) (reverse trace))

    ;; Automatic focus repair on disable & removal
    (set-layout-node-modifier! f1 (focus-target #:id 'f1 #:enabled? #f))
    (focus-repair! fm)
    (test-equal "focus repaired to f2 when f1 disabled" 'f2 (focus-current-id fm))
    (layout-node-remove-range! root 2 1)
    (focus-repair! fm)
    (test-equal "focus cleared when last enabled target removed" #f (focus-current-id fm))
    (layout-node-dispose-subtree! root)))

;;; ============================================================================
;;; Group 5: Compiled Zero-Allocation Clean-Frame Gate (Cell 1 & Cell 2 Whippet)
;;; ============================================================================

(test-group "compiled-zero-allocation-gate"
  (when %layout-compiled?
    (let* ((fobs (make-frame-snapshot-observer))
           (_ (frame-observer-start! fobs))
           (root (make-layout-node
                  #:tag 'bench-root
                  #:measure-policy (make-flex-measure-policy 'horizontal)))
           (c1 (make-fixed-leaf 'c1 10 4 #:mod (padding 1)))
           (c2 (make-fixed-leaf 'c2 20 4 #:mod (border #:kind 'rounded)))
           (cs (tight-constraints 80 24)))
      (layout-node-attach-subtree! root fobs #f)
      (layout-node-insert-child! root 0 c1)
      (layout-node-insert-child! root 1 c2)
      (layout-tree-measure! root cs)
      (let* ((measure-clean
              (compile
               '(lambda (r c warmup n)
                  (define (run-loop count)
                    (let lp ((i 0))
                      (when (< i count)
                        (layout-tree-measure! r c)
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
             (delta (measure-clean root cs 5000 10000)))
        (format #t "  [M2C-2 Step 3 0-alloc] 10k clean layout-tree-measure! delta=~a B~%" delta)
        (test-equal "10k clean layout-tree-measure! allocated 0 bytes" 0 delta))
      (layout-node-dispose-subtree! root)
      (frame-observer-stop! fobs))))

;;; ============================================================================
;;; Group 6: M2C-2 Adversarial Critical Regressions (F-03, F-04)
;;; ============================================================================

(test-group "m2c2-adversarial-critical-regressions"
  ;; F-03A: Upward child-draw-dirty? propagation when root outer size stays constant
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (row (make-layout-node
               #:tag 'row
               #:measure-policy (make-flex-measure-policy 'horizontal)))
         (c1 (make-fixed-leaf 'c1 5 1 #:mod (weight 1.0 #:fill? #t)))
         (c2 (make-fixed-leaf 'c2 5 1))
         (surf (make-text-surface 2 20)))
    (layout-node-attach-subtree! row fobs #f)
    (layout-node-insert-child! row 0 c1)
    (layout-node-insert-child! row 1 c2)
    (layout-tree-measure! row (make-constraints #:min-w 20 #:max-w %constraint-infinity #:min-h 1 #:max-h 1))
    (layout-tree-draw! row surf)
    (test-assert "F-03A clean after initial draw" (not (layout-tree-needs-draw? row)))
    (layout-tree-measure! row (tight-constraints 20 1))
    (test-equal "F-03A root outer size stayed 20x1" '(20 1)
                (list (layout-node-width row) (layout-node-height row)))
    (test-equal "F-03A c1 grew to 15 and c2 shifted to 15" '(15 15)
                (list (layout-node-width c1) (layout-node-x c2)))
    (test-assert "F-03A root reports needs-draw? #t" (layout-tree-needs-draw? row))
    (test-assert "F-03A invariants pass with dirty children" (layout-node-check-invariants! row))
    (layout-tree-draw! row surf)
    (test-assert "F-03A clean after redraw" (not (layout-tree-needs-draw? row)))
    (layout-node-dispose-subtree! row)
    (frame-observer-stop! fobs))

  ;; F-03B: Clamped outer (size 10 4) with changing inner offset dx marks root needs-draw?
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (dx-st (make-state 0))
         (leaf (make-fixed-leaf 'off-leaf 4 2
                                #:mod (modifier (size 10 4)
                                                (offset (lambda () (cons (state-ref dx-st) 0))))))
         (surf (make-text-surface 5 12)))
    (layout-node-attach-subtree! leaf fobs #f)
    (layout-tree-measure! leaf (tight-constraints 10 4))
    (layout-tree-draw! leaf surf)
    (test-assert "F-03B clean initially" (and (not (layout-tree-needs-layout? leaf))
                                              (not (layout-tree-needs-draw? leaf))))
    ;; Auto-draining needs-layout? sees Layout-phase state write without manual drain!
    (state-set! dx-st 3)
    (test-assert "F-03B needs-layout? auto-drains MVCC write" (layout-tree-needs-layout? leaf))
    (layout-tree-measure! leaf (tight-constraints 10 4))
    (test-assert "F-03B needs-draw? #t after dx change with same 10x4 outer size"
                 (layout-tree-needs-draw? leaf))
    (layout-tree-draw! leaf surf)
    (layout-node-dispose-subtree! leaf)
    (frame-observer-stop! fobs))

  ;; F-03C: Draw-phase state write auto-drains in layout-tree-needs-draw?
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (ch-st (make-state #\A))
         (leaf (make-fixed-leaf 'drw-leaf 2 1
                                #:draw-fn (lambda (_n s x y _w _h)
                                            (surface-put-cluster! s y x 1 (char->integer (state-ref ch-st)) %default-style))))
         (surf (make-text-surface 2 4)))
    (layout-node-attach-subtree! leaf fobs #f)
    (layout-tree-measure! leaf (tight-constraints 2 1))
    (layout-tree-draw! leaf surf)
    (state-set! ch-st #\B)
    (test-assert "F-03C needs-draw? auto-drains Draw-phase write" (layout-tree-needs-draw? leaf))
    (test-assert "F-03C needs-layout? stays #f on Draw-phase write" (not (layout-tree-needs-layout? leaf)))
    (layout-node-dispose-subtree! leaf)
    (frame-observer-stop! fobs))

  ;; F-04A: Recycled SubcomposeLayout slot with eq? nested box & grandchild renders non-blank and keeps 'layout reactivity
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (off-st (make-state 0))
         (slot-ids '(0))
         (shared-box-policy (make-box-measure-policy))
         (shared-mod (offset (lambda () (cons (state-ref off-st) 0))))
         (host (make-layout-node #:tag 'f04a-host))
         (sc (layout-node-ensure-subcompose-state! host #:max-pool-per-type 2))
         (surf (make-text-surface 2 12))
         (seen-grand #f))
    (define-composable (nested-item)
      (emit-node (lambda () (make-layout-node #:tag 'nested-box))
                 ((set-layout-node-measure-policy! shared-box-policy))
        (emit-node (lambda () (make-layout-node #:tag 'grand))
                   ((set-layout-node-modifier! shared-mod)
                    (set-layout-node-measure-policy! (lambda (_n _c) (pack-size 1 1)))
                    (set-layout-node-draw-fn! (lambda (n s x y _w _h)
                                                (set! seen-grand n)
                                                (surface-put-cluster! s y x 1 (char->integer #\@) %default-style)))))))
    (set-layout-node-measure-policy!
     host
     (lambda (_n c)
       (for-each (lambda (sid)
                   (let ((kids (subcompose-slot! sc sid 'nested nested-item)))
                     (when (pair? kids)
                       (measure-layout-node! (car kids) c)
                       (place-layout-node! (car kids) 0 0))))
                 slot-ids)
       (pack-size 12 2)))
    (layout-node-attach-subtree! host fobs #f)
    (layout-tree-measure! host (tight-constraints 12 2))
    (layout-tree-draw! host surf)
    (let ((g0 seen-grand))
      (test-equal "F-04A initial @ at col 0" "@" (surface-cell-string surf 0 0))
      ;; Pool slot 0
      (set! slot-ids '())
      (layout-node-mark-layout-dirty! host)
      (layout-tree-measure! host (tight-constraints 12 2))
      (test-equal "F-04A pooled count=1" 1 (subcompose-pool-count sc))
      ;; Mutate layout-phase state WHILE pooled!
      (state-set! off-st 4)
      ;; Recycle into slot 1 at identical constraints (12x2)
      (set! slot-ids '(1))
      (layout-node-mark-layout-dirty! host)
      (layout-tree-measure! host (tight-constraints 12 2))
      (layout-tree-draw! host surf)
      (test-assert "F-04A recycled grandchild eq?" (eq? g0 seen-grand))
      (test-assert "F-04A recycled grandchild placed?=#t" (layout-node-placed? g0))
      (test-equal "F-04A recycled @ rendered at updated offset col 4" "@" (surface-cell-string surf 0 4))
      ;; Verify 'layout subscription survived recycling!
      (state-set! off-st 7)
      (test-assert "F-04A recycled 'layout subscription still wakes host"
                   (layout-tree-needs-layout? host))
      (layout-tree-measure! host (tight-constraints 12 2))
      (layout-tree-draw! host surf)
      (test-equal "F-04A @ moved to col 7 after post-recycle mutation" "@" (surface-cell-string surf 0 7))
      (layout-node-check-invariants! host))
    (layout-node-dispose-subtree! host)
    (frame-observer-stop! fobs))

  ;; F-04B: Mid-measure mount effect writing sub-comp state via call-with-mutable-snapshot never wedges!
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (st (make-state #\0))
         (host (make-layout-node #:tag 'f04b-host))
         (sc (layout-node-ensure-subcompose-state! host #:max-pool-per-type 2))
         (surf (make-text-surface 1 4)))
    (define-composable (self-init)
      (disposable-effect ()
        (call-with-mutable-snapshot
         (lambda () (state-set! st #\1)))
        #f)
      (let ((ch (state-ref st)))
        (emit-node (lambda () (make-layout-node #:tag 'leaf))
                   ((set-layout-node-measure-policy! (lambda (_n _c) (pack-size 1 1)))
                    (set-layout-node-draw-fn!
                     (lambda (_n s x y _w _h)
                       (surface-put-cluster! s y x 1 (char->integer ch) %default-style)))))))
    (set-layout-node-measure-policy!
     host
     (lambda (_n c)
       (let ((kids (subcompose-slot! sc 0 'init self-init)))
         (when (pair? kids)
           (measure-layout-node! (car kids) c)
           (place-layout-node! (car kids) 0 0)))
       (pack-size 4 1)))
    (layout-node-attach-subtree! host fobs #f)
    (layout-tree-measure! host (tight-constraints 4 1))
    (test-assert "F-04B host stays needs-layout?=#t after mid-measure snapshot write"
                 (layout-tree-needs-layout? host))
    (layout-tree-measure! host (tight-constraints 4 1))
    (layout-tree-draw! host surf)
    (test-equal "F-04B Pass 2 rendered '1'" "1" (surface-cell-string surf 0 0))
    ;; Subsequent write MUST still wake host (zero edge-trigger wedging!)
    (call-with-mutable-snapshot (lambda () (state-set! st #\2)))
    (test-assert "F-04B subsequent snapshot write wakes host" (layout-tree-needs-layout? host))
    (layout-tree-measure! host (tight-constraints 4 1))
    (layout-tree-draw! host surf)
    (test-equal "F-04B Pass 3 rendered '2'" "2" (surface-cell-string surf 0 0))
    (layout-node-check-invariants! host)
    (layout-node-dispose-subtree! host)
    (frame-observer-stop! fobs))

  ;; F-04C: Direct composition-invalidate-all! / recompose-scope-invalidate! on sub-comp wakes clean root
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (runs 0)
         (sub-scope #f)
         (root (make-layout-node #:tag 'f04c-root #:measure-policy (make-box-measure-policy)))
         (host (make-layout-node #:tag 'f04c-host))
         (sc (layout-node-ensure-subcompose-state! host #:max-pool-per-type 2)))
    (define-composable (probe-slot)
      (set! runs (+ runs 1))
      (emit-node (lambda () (make-layout-node #:tag 'p))
                 ((set-layout-node-measure-policy! (lambda (_n _c) (pack-size 1 1))))))
    (set-layout-node-measure-policy!
     host
     (lambda (_n c)
       (let ((kids (subcompose-slot! sc 0 'probe probe-slot)))
         (when (pair? kids)
           (measure-layout-node! (car kids) c)
           (place-layout-node! (car kids) 0 0)))
       (pack-size 2 1)))
    (layout-node-insert-child! root 0 host)
    (layout-node-attach-subtree! root fobs #f)
    (layout-tree-measure! root (tight-constraints 2 1))
    (test-equal "F-04C initial runs=1" 1 runs)
    (test-assert "F-04C root clean" (not (layout-tree-needs-layout? root)))
    (let* ((sub-comp (let ((entry (car ((@@ (guixmacs ui layout) scs-active-entries) sc))))
                       ((@@ (guixmacs ui layout) sce-composition) entry)))
           (rc0 (assq-ref (composition-stats sub-comp) 'recompose-count)))
      (set! sub-scope (composition-root-scope sub-comp))
      (recompose-scope-invalidate! sub-scope)
      (test-assert "F-04C direct recompose-scope-invalidate! wakes clean root"
                   (layout-tree-needs-layout? root))
      (layout-tree-measure! root (tight-constraints 2 1))
      (test-equal "F-04C root-sc recomposed after direct scope invalidate"
                  (+ rc0 1) (assq-ref (composition-stats sub-comp) 'recompose-count))
      (test-assert "F-04C root clean again" (not (layout-tree-needs-layout? root)))
      (composition-invalidate-all! sub-comp)
      (test-assert "F-04C composition-invalidate-all! wakes clean root"
                   (layout-tree-needs-layout? root))
      (layout-tree-measure! root (tight-constraints 2 1))
      (test-equal "F-04C probe-slot re-executed after invalidate-all!" 2 runs))
    (layout-node-check-invariants! root)
    (layout-node-dispose-subtree! root)
    (frame-observer-stop! fobs)))

;;; ============================================================================
;;; Group 7: M2C-2 Adversarial High Batch 1 Regressions (F-05, F-06, F-09)
;;; ============================================================================

(test-group "m2c2-adversarial-high-batch-1-layout"
  ;; F-05: Extreme finite weights (1e308) do not overflow IEEE-754 float arithmetic
  (let* ((root (make-layout-node
                #:tag 'f05-row
                #:measure-policy (make-flex-measure-policy 'horizontal)))
         (c1 (make-fixed-leaf 'c1 0 1 #:mod (weight 1e308)))
         (c2 (make-fixed-leaf 'c2 0 1 #:mod (weight 1e308))))
    (layout-node-attach-subtree! root #f #f)
    (layout-node-insert-child! root 0 c1)
    (layout-node-insert-child! root 1 c2)
    (layout-tree-measure! root (tight-constraints 80 4))
    (test-equal "F-05 extreme weights split evenly (40,40)"
                '(40 40) (list (layout-node-width c1) (layout-node-width c2)))
    (layout-node-check-invariants! root)
    (layout-node-dispose-subtree! root))

  ;; F-05: make-split-pane-measure-policy validates ratio & mutual exclusion
  (let ((raises? (lambda (thunk)
                   (let ((hit #f))
                     (with-exception-handler
                       (lambda (ex) (set! hit (assertion-failure? ex)))
                       thunk
                       #:unwind? #t)
                     hit))))
    (test-assert "F-05 rejects ratio < 0.0"
                 (raises? (lambda () (make-split-pane-measure-policy 'horizontal #:ratio -0.1))))
    (test-assert "F-05 rejects ratio > 1.0"
                 (raises? (lambda () (make-split-pane-measure-policy 'horizontal #:ratio 1.5))))
    (test-assert "F-05 rejects both fixed-first and fixed-second"
                 (raises? (lambda () (make-split-pane-measure-policy 'horizontal
                                                                     #:fixed-first 5
                                                                     #:fixed-second 5)))))

  ;; F-06: Weighted non-stretch measures before weighted stretch (bounded & unbounded main)
  (let* ((row-b (make-layout-node
                 #:tag 'f06-bounded
                 #:measure-policy (make-flex-measure-policy 'horizontal)))
         (s0 (make-layout-node #:tag 's0
                               #:modifier (modifier (weight 1.0) (align 'stretch))
                               #:measure-policy (lambda (_n c)
                                                  (pack-size (constraints-min-w c)
                                                             (constraints-min-h c)))))
         (t1 (make-fixed-leaf 't1 4 4 #:mod (weight 1.0))))
    (layout-node-attach-subtree! row-b #f #f)
    (layout-node-insert-child! row-b 0 s0)
    (layout-node-insert-child! row-b 1 t1)
    (layout-tree-measure! row-b (make-constraints #:min-w 20 #:max-w 20 #:min-h 0 #:max-h 10))
    (test-equal "F-06 bounded weighted stretch matches sibling height 4 (not 10)"
                4 (layout-node-height s0))
    (layout-node-check-invariants! row-b)
    (layout-node-dispose-subtree! row-b))

  (let* ((row-u (make-layout-node
                 #:tag 'f06-unbounded
                 #:measure-policy (make-flex-measure-policy 'horizontal)))
         (s0 (make-layout-node #:tag 's0
                               #:modifier (modifier (weight 1.0) (align 'stretch))
                               #:measure-policy (lambda (_n c)
                                                  (pack-size 2 (constraints-min-h c)))))
         (t1 (make-fixed-leaf 't1 4 3 #:mod (weight 1.0))))
    (layout-node-attach-subtree! row-u #f #f)
    (layout-node-insert-child! row-u 0 s0)
    (layout-node-insert-child! row-u 1 t1)
    (layout-tree-measure! row-u (make-constraints #:min-w 0 #:max-w %constraint-infinity
                                                  #:min-h 0 #:max-h 10))
    (test-equal "F-06 unbounded weighted stretch matches sibling height 3 (not 10)"
                3 (layout-node-height s0))
    (layout-node-check-invariants! row-u)
    (layout-node-dispose-subtree! row-u))

  ;; F-09: Immediate disable coherence & #t -> #f -> #t toggle healing
  (let* ((root (make-layout-node #:tag 'f09-root #:measure-policy (make-box-measure-policy)))
         (a (make-fixed-leaf 'a 2 1 #:mod (focus-target #:id 'a #:enabled? #t)))
         (b (make-fixed-leaf 'b 2 1 #:mod (focus-target #:id 'b #:enabled? #t)))
         (fm (make-focus-manager root)))
    (layout-node-attach-subtree! root #f #f)
    (layout-node-insert-child! root 0 a)
    (layout-node-insert-child! root 1 b)
    (test-assert "F-09 request-focus! 'a" (request-focus! fm 'a))
    (test-equal "F-09 active id is 'a" 'a (focus-current-id fm))
    ;; Disable 'a -> immediate query must NOT report disabled node as focused!
    (set-layout-node-modifier! a (focus-target #:id 'a #:enabled? #f))
    (test-equal "F-09 focus-current-id immediately #f on disable" #f (focus-current-id fm))
    (test-equal "F-09 focus-current-node immediately #f on disable" #f (focus-current-node fm))
    ;; Re-enable 'a before repair -> focus-repair! must restore focused?=#t
    (set-layout-node-modifier! a (focus-target #:id 'a #:enabled? #t))
    (focus-repair! fm)
    (let ((mn-a (modifier-chain-head (layout-node-modifier-chain a))))
      (test-equal "F-09 repaired id is 'a after #t->#f->#t" 'a (focus-current-id fm))
      (test-assert "F-09 mn-a focused? restored to #t" (focus-node-focused? mn-a)))
    (layout-node-dispose-subtree! root))

  ;; F-09: Re-entrant request-focus! inside on-focus-change never leaves dual focus
  (let* ((root (make-layout-node #:tag 'f09-reent #:measure-policy (make-box-measure-policy)))
         (fm (make-focus-manager root))
         (a (make-fixed-leaf 'a 2 1
                             #:mod (focus-target #:id 'a #:enabled? #t
                                                 #:on-focus-change
                                                 (lambda (f?)
                                                   (unless f?
                                                     (request-focus! fm 'c))))))
         (b (make-fixed-leaf 'b 2 1 #:mod (focus-target #:id 'b #:enabled? #t)))
         (c (make-fixed-leaf 'c 2 1 #:mod (focus-target #:id 'c #:enabled? #t))))
    (layout-node-attach-subtree! root #f #f)
    (layout-node-insert-child! root 0 a)
    (layout-node-insert-child! root 1 b)
    (layout-node-insert-child! root 2 c)
    (request-focus! fm 'a)
    (request-focus! fm 'b)
    (let ((mn-a (modifier-chain-head (layout-node-modifier-chain a)))
          (mn-b (modifier-chain-head (layout-node-modifier-chain b)))
          (mn-c (modifier-chain-head (layout-node-modifier-chain c))))
      (test-equal "F-09 re-entrant target wins ('c)" 'c (focus-current-id fm))
      (test-assert "F-09 a unfocused" (not (focus-node-focused? mn-a)))
      (test-assert "F-09 b NOT double-focused" (not (focus-node-focused? mn-b)))
      (test-assert "F-09 c focused" (focus-node-focused? mn-c)))
    (layout-node-dispose-subtree! root))

  ;; F-09: Unplaced children skipped after measure, #f never matches anonymous target,
  ;;       and Phase-1 detach halts Phase-2 bubble on detached node
  (let* ((root-bubble? #f)
         (leaf-bubble? #f)
         (root (make-layout-node
                #:tag 'f09-skip-unplaced
                #:measure-policy (lambda (n c)
                                   ;; Measure & place ONLY first child!
                                   (let ((k0 (car (layout-node-children n))))
                                     (measure-layout-node! k0 c)
                                     (place-layout-node! k0 0 0))
                                   (pack-size 10 2))))
         (placed-ch (make-fixed-leaf 'p0 2 1 #:mod (focus-target #:id 'p0 #:enabled? #t)))
         (unplaced-ch (make-fixed-leaf 'p1 2 1 #:mod (focus-target #:id 'p1 #:enabled? #t)))
         (anon-ch (make-fixed-leaf 'anon 2 1 #:mod (focus-target #:enabled? #t)))
         (fm (make-focus-manager root)))
    (layout-node-attach-subtree! root #f #f)
    (layout-node-insert-child! root 0 placed-ch)
    (layout-node-insert-child! root 1 unplaced-ch)
    (layout-node-insert-child! root 2 anon-ch)
    (layout-tree-measure! root (tight-constraints 10 2))
    (test-assert "F-09 request-focus! #f returns #f even with anonymous target"
                 (not (request-focus! fm #f)))
    (focus-next! fm)
    (test-equal "F-09 focus-next! selects placed p0" 'p0 (focus-current-id fm))
    (focus-next! fm)
    (test-equal "F-09 focus-next! skips unplaced p1 & stays on p0" 'p0 (focus-current-id fm))
    (layout-node-dispose-subtree! root)

    ;; Phase-1 preview detaches target subtree -> Phase-2 must NOT fire on detached target
    (let* ((r2 (make-layout-node #:tag 'f09-det-root #:measure-policy (make-box-measure-policy)))
           (tgt #f)
           (fm2 (make-focus-manager r2)))
      (set! tgt (make-fixed-leaf 'tgt 2 1
                                 #:mod (modifier (focus-target #:id 'tgt #:enabled? #t)
                                                 (on-key-event (lambda (_ev)
                                                                 (set! leaf-bubble? #t)
                                                                 #t)))))
      (set-layout-node-modifier!
       r2 (modifier (on-preview-key-event (lambda (_ev)
                                            (layout-node-remove-range! r2 0 1)
                                            #f))
                    (on-key-event (lambda (_ev)
                                    (set! root-bubble? #t)
                                    #t))))
      (layout-node-attach-subtree! r2 #f #f)
      (layout-node-insert-child! r2 0 tgt)
      (request-focus! fm2 'tgt)
      (test-assert "F-09 dispatch returns #t from attached root bubble"
                   (dispatch-key-to-layout! r2 fm2 (make-key-event #\x)))
      (test-assert "F-09 detached target bubble skipped" (not leaf-bubble?))
      (test-assert "F-09 attached root bubble still ran" root-bubble?)
      (layout-node-dispose-subtree! tgt)
      (layout-node-dispose-subtree! r2))))

;;; ============================================================================
;;; Group 8: M2C-2 Adversarial High Batch 2 Regressions (F-12, F-13, F-14b/c/d)
;;; ============================================================================

(test-group "m2c2-adversarial-high-batch-2-layout"
  ;; F-12: 'space-around exact 2n-half-slot cumulative rounding
  (let ()
    (define (sa-positions widths total-w)
      (let* ((r (make-layout-node
                 #:tag 'f12-sa
                 #:measure-policy (make-flex-measure-policy 'horizontal #:arrangement 'space-around)))
             (kids (map (lambda (w) (make-fixed-leaf 'k w 1)) widths)))
        (let lp ((ks kids) (i 0))
          (unless (null? ks)
            (layout-node-insert-child! r i (car ks))
            (lp (cdr ks) (+ i 1))))
        (layout-tree-measure! r (tight-constraints total-w 1))
        (let ((xs (map layout-node-x kids)))
          (layout-node-dispose-subtree! r)
          xs)))
    (test-equal "F-12 space-around n=3 w=2 total=9 -> (1 4 7)" '(1 4 7) (sa-positions '(2 2 2) 9))
    (test-equal "F-12 space-around n=2 w=2 total=6 -> (1 4)"   '(1 4)   (sa-positions '(2 2) 6))
    (test-equal "F-12 space-around n=2 w=2 total=7 -> (1 4) symmetric" '(1 4) (sa-positions '(2 2) 7)))

  ;; F-13: SplitPane overflow child invariants + unplaced subtree recursive cleanup + zero-churn cache
  (let* ((sp (make-layout-node #:tag 'f13-sp
                               #:measure-policy (make-split-pane-measure-policy 'horizontal)))
         (k0 (make-fixed-leaf 'k0 2 1))
         (k1 (make-fixed-leaf 'k1 1 1))
         (k2 (make-fixed-leaf 'k2 2 1))
         (k3 (make-fixed-leaf 'k3 2 1)))
    (layout-node-attach-subtree! sp #f #f)
    (layout-node-insert-child! sp 0 k0)
    (layout-node-insert-child! sp 1 k1)
    (layout-node-insert-child! sp 2 k2)
    (layout-node-insert-child! sp 3 k3)
    (layout-tree-measure! sp (tight-constraints 20 5))
    (test-assert "F-13 SplitPane with 4 kids passes invariants" (layout-node-check-invariants! sp))
    (test-assert "F-13 SplitPane with 4 kids converges to clean layout"
                 (not (layout-tree-needs-layout? sp)))
    (test-assert "F-13 overflow k3 is unplaced" (not (layout-node-placed? k3)))
    (layout-node-dispose-subtree! sp))

  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (show-ch? (make-state #t))
         (drw-st (make-state 0))
         (surf (make-text-surface 2 8))
         (root (make-layout-node
                #:tag 'f13-root
                #:measure-policy
                (lambda (n c)
                  (when (state-ref show-ch?)
                    (let ((ch (car (layout-node-children n))))
                      (measure-layout-node! ch c)
                      (place-layout-node! ch 0 0)))
                  (pack-size 8 2))))
         (ch (make-layout-node #:tag 'f13-ch #:measure-policy (make-box-measure-policy)))
         (gc (make-fixed-leaf 'f13-gc 2 1
                              #:mod (draw-behind (lambda (_s _x _y _w _h) (state-ref drw-st))))))
    (layout-node-insert-child! ch 0 gc)
    (layout-node-insert-child! root 0 ch)
    (layout-node-attach-subtree! root fobs #f)
    ;; Unplaced draw before measure clears needs-draw? cleanly
    (layout-tree-draw! root surf #:clear? #t)
    (test-assert "F-13 unplaced root draw clears needs-draw?" (not (layout-tree-needs-draw? root)))
    ;; Frame 1: measure & draw with child + grandchild placed
    (layout-tree-measure! root (tight-constraints 8 2))
    (test-assert "F-13 measure+place root marks needs-draw?=#t" (layout-tree-needs-draw? root))
    (layout-tree-draw! root surf #:clear? #t)
    (test-assert "F-13 Frame 1 grandchild placed" (layout-node-placed? gc))
    (test-assert "F-13 Frame 1 clean draw" (not (layout-tree-needs-draw? root)))
    ;; Frame 2: hide ch -> recursively unplaces gc, marks root draw-dirty once, clears gc draw scope
    (call-with-mutable-snapshot (lambda () (state-set! show-ch? #f)))
    (layout-tree-measure! root (tight-constraints 8 2))
    (test-assert "F-13 Frame 2 ch unplaced" (not (layout-node-placed? ch)))
    (test-assert "F-13 Frame 2 grandchild recursively unplaced" (not (layout-node-placed? gc)))
    (test-assert "F-13 Frame 2 root marked draw-dirty to erase hidden ch"
                 (layout-tree-needs-draw? root))
    (layout-tree-draw! root surf #:clear? #t)
    (test-assert "F-13 Frame 2 clean after redraw" (not (layout-tree-needs-draw? root)))
    ;; Mutating drw-st on hidden gc must trigger ZERO redraws!
    (call-with-mutable-snapshot (lambda () (state-set! drw-st 1)))
    (test-assert "F-13 hidden grandchild draw-st write leaves root needs-draw?=#f"
                 (not (layout-tree-needs-draw? root)))
    (layout-node-check-invariants! root)
    (layout-node-dispose-subtree! root)
    (frame-observer-stop! fobs))

  ;; F-13d: Measure-Cached sibling re-placed at identical (x, y) is NOT spuriously marked draw-dirty!
  (let* ((surf (make-text-surface 2 10))
         (row (make-layout-node #:tag 'f13-row
                                #:measure-policy (make-flex-measure-policy 'horizontal)))
         (c1 (make-fixed-leaf 'c1 4 1))
         (c2 (make-fixed-leaf 'c2 4 1)))
    (layout-node-attach-subtree! row #f #f)
    (layout-node-insert-child! row 0 c1)
    (layout-node-insert-child! row 1 c2)
    (layout-tree-measure! row (tight-constraints 10 2))
    (layout-tree-draw! row surf #:clear? #t)
    (test-assert "F-13d clean before c1 dirty" (not (layout-node-draw-dirty? c2)))
    ;; Dirty only c1 with same 4x1 size -> row re-measures, c2 hits Measure Cache at same (4, 0)
    (layout-node-mark-layout-dirty! c1)
    (layout-tree-measure! row (tight-constraints 10 2))
    (test-assert "F-13d Measure-Cached c2 at same (x,y) stayed draw-dirty?=#f"
                 (not (layout-node-draw-dirty? c2)))
    (layout-node-dispose-subtree! row))

  ;; F-14b: subcompose-deactivate-all! refreshes subtree-cap-mask on host
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (host (make-layout-node #:tag 'f14b-host))
         (sc (layout-node-ensure-subcompose-state! host #:max-pool-per-type 2)))
    (define-composable (cap-slot)
      (emit-node (lambda () (make-layout-node #:tag 'k))
                 ((set-layout-node-modifier! (height 1))
                  (set-layout-node-measure-policy! (lambda (_n _c) (pack-size 2 1))))))
    (set-layout-node-measure-policy!
     host
     (lambda (_n c)
       (let ((kids (subcompose-slot! sc 0 'cap cap-slot)))
         (when (pair? kids)
           (measure-layout-node! (car kids) c)
           (place-layout-node! (car kids) 0 0)))
       (pack-size 4 1)))
    (layout-node-attach-subtree! host fobs #f)
    (layout-tree-measure! host (tight-constraints 4 1))
    (layout-node-detach-subtree! host)
    (test-assert "F-14b detached SubcomposeLayout passes subtree-cap-mask invariants"
                 (layout-node-check-invariants! host))
    (test-assert "F-14b detached SubcomposeLayout cleared measured?=#f"
                 (not (layout-node-measured? host)))
    (layout-node-dispose-subtree! host)
    (frame-observer-stop! fobs))

  ;; F-14c: Mid-pass subcompose throw preserves invariants & leaks 0 active entries
  (let* ((fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! fobs))
         (boom? #f)
         (host (make-layout-node #:tag 'f14c-host))
         (sc (layout-node-ensure-subcompose-state! host #:max-pool-per-type 2)))
    (define-composable (ok-slot)
      (emit-node (lambda () (make-layout-node #:tag 'ok))
                 ((set-layout-node-measure-policy! (lambda (_n _c) (pack-size 2 1))))))
    (define-composable (bad-slot)
      (error "bad slot boom"))
    (set-layout-node-measure-policy!
     host
     (lambda (_n c)
       (let ((k0 (subcompose-slot! sc 0 'ok ok-slot)))
         (when (pair? k0)
           (measure-layout-node! (car k0) c)
           (place-layout-node! (car k0) 0 0)))
       (when boom?
         (subcompose-slot! sc 1 'bad bad-slot))
       (pack-size 4 1)))
    (layout-node-attach-subtree! host fobs #f)
    (layout-tree-measure! host (tight-constraints 4 1))
    (test-equal "F-14c initial active=1" 1 (subcompose-active-count sc))
    (set! boom? #t)
    (layout-node-mark-layout-dirty! host)
    (let ((threw? #f))
      (with-exception-handler
        (lambda (_ex) (set! threw? #t))
        (lambda () (layout-tree-measure! host (tight-constraints 4 1)))
        #:unwind? #t)
      (test-assert "F-14c bad-slot exception propagated" threw?))
    (test-equal "F-14c failed fresh slot not leaked in active entries" 1 (subcompose-active-count sc))
    (test-assert "F-14c host invariants intact after mid-pass throw"
                 (layout-node-check-invariants! host))
    (layout-node-dispose-subtree! host)
    (frame-observer-stop! fobs))

  ;; F-14d: Cross-observer read isolation between root-fobs (host) and sub-fobs (sub-comp)
  (let* ((root-fobs (make-frame-snapshot-observer))
         (_ (frame-observer-start! root-fobs))
         (rec-st (make-state 'r0))
         (lay-st (make-state 0))
         (drw-st (make-state 0))
         (show-slot? (make-state #t))
         (surf (make-text-surface 2 8))
         (root (make-layout-node #:tag 'f14d-root #:measure-policy (make-box-measure-policy)))
         (host (make-layout-node #:tag 'f14d-host))
         (sc (layout-node-ensure-subcompose-state! host #:max-pool-per-type 2)))
    (define-composable (reactive-slot)
      (let ((_r (state-ref rec-st)))
        (emit-node (lambda () (make-layout-node #:tag 'rs))
                   ((set-layout-node-modifier!
                     (modifier (offset (lambda () (cons (state-ref lay-st) 0)))
                               (draw-behind (lambda (_s _x _y _w _h) (state-ref drw-st)))))
                    (set-layout-node-measure-policy! (lambda (_n _c) (pack-size 2 1)))))))
    (set-layout-node-measure-policy!
     host
     (lambda (_n c)
       (when (state-ref show-slot?)
         (let ((kids (subcompose-slot! sc 0 'r reactive-slot)))
           (when (pair? kids)
             (measure-layout-node! (car kids) c)
             (place-layout-node! (car kids) 0 0))))
       (pack-size 8 2)))
    (layout-node-insert-child! root 0 host)
    (layout-node-attach-subtree! root root-fobs #f)
    (layout-tree-measure! root (tight-constraints 8 2))
    (layout-tree-draw! root surf #:clear? #t)
    ;; Drop slot 0 into pool
    (call-with-mutable-snapshot (lambda () (state-set! show-slot? #f)))
    (layout-tree-measure! root (tight-constraints 8 2))
    (layout-tree-draw! root surf #:clear? #t)
    (test-equal "F-14d slot 0 pooled" '(0 1)
                (list (subcompose-active-count sc) (subcompose-pool-count sc)))
    ;; Mutate all 3 sub-comp states: root-fobs MUST NOT have leaked subscriptions on host!
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! rec-st 'r1)
       (state-set! lay-st 1)
       (state-set! drw-st 1)))
    (test-equal "F-14d root-fobs has 0 dirty phases after pooled slot state writes"
                '() (frame-observer-dirty-phases root-fobs))
    (test-assert "F-14d root needs-layout?=#f" (not (layout-tree-needs-layout? root)))
    (test-assert "F-14d root needs-draw?=#f" (not (layout-tree-needs-draw? root)))
    (layout-node-check-invariants! root)
    (layout-node-dispose-subtree! root)
    (frame-observer-stop! root-fobs)))

(finish-test-suite! "guixmacs-ui-layout")
