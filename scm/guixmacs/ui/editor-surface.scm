;;; guixmacs --- Phase-Split <editor-view-state> & Two-Tier Hybrid EditorSurface (M2D Step 2)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Bridges M1 <buffer> / <display-map> / <anchor> / ts-query-captures-packed
;;; into M2A Snapshot MVCC, M2B Compose, and M2C-2 LayoutNode / SubcomposeLayout:
;;;   - Strict 3-phase isolation:
;;;       * Draw-only state (point, mark, cursor shape/blink, focus, syntax epoch)
;;;         -> +0 recompose, +0 layout, +1 draw
;;;       * Layout state (display-snapshot SumTree, scroll, gutter/wrap/blocks)
;;;         -> +0 recompose, +1 layout, +1 draw
;;;       * Theme switch (%local-theme)
;;;         -> +1 recompose, +0 layout (when 0 composable blocks active), +1 draw
;;;   - Two-Tier Hybrid rendering:
;;;       * Tier 1: Direct O(K) <text-surface> paint over visible <display-row>s
;;;         with batched C11 ts-query-captures-packed & pointer-free u64vector styles
;;;       * Tier 2: SubcomposeLayout reuse pool (INV-LAY3) ONLY for visible
;;;         composable Stage-5 'block-line widgets (0 child nodes when none visible)
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers (uses call-with-eval-cleanup)
;;;   - INV-TTY2: Never tear wide CJK/emoji clusters across clips or horizontal scroll
;;;   - INV-LAY2/3: Single-pass measure/place & bounded SubcomposeLayout block pooling
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs ui editor-surface)
  #:use-module ((srfi srfi-4)
                #:select (u32vector-ref
                          u32vector-length
                          make-u64vector
                          u64vector-ref
                          u64vector-set!
                          u64vector-length))
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module ((guixmacs kernel raw) #:select (gm-unicode-char-width))
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:use-module (guixmacs rope)
  #:use-module (guixmacs treesitter)
  #:use-module (guixmacs buffer)
  #:use-module (guixmacs display-map)
  #:use-module (guixmacs compose snapshot)
  #:use-module (guixmacs compose runtime)
  #:use-module (guixmacs compose macros)
  #:use-module (guixmacs ui design)
  #:use-module (guixmacs tty surface)
  #:use-module ((guixmacs ui modifier)
                #:select (%empty-modifier
                          modifier?
                          modifier-element?
                          modifier-empty?
                          modifier-then
                          clip-to-bounds
                          focus-target
                          on-key-event))
  #:use-module (guixmacs ui layout)
  #:export (;; Built-in Tree-sitter highlight queries
            %default-scheme-highlight-query-source
            %default-c-highlight-query-source
            register-default-highlight-query!
            default-highlight-query-for-language
            ;; Phase-split <editor-view-state>
            <editor-view-state>
            editor-view-state?
            make-editor-view-state
            editor-view-buffer
            editor-view-display-map
            editor-view-display-snapshot
            editor-view-highlight-query
            editor-view-set-highlight-query!
            editor-view-sync!
            editor-view-notify-syntax!
            editor-view-reparse-syntax!
            ;; Point, mark, selection & cursor controls
            editor-view-point-anchor
            editor-view-mark-anchor
            editor-view-point-offset
            editor-view-point-display-point
            editor-view-set-point!
            editor-view-mark-offset
            editor-view-selection-range
            editor-view-set-mark!
            editor-view-clear-mark!
            editor-view-move-char!
            editor-view-move-line!
            editor-view-move-line-start!
            editor-view-move-line-end!
            editor-view-move-buffer-start!
            editor-view-move-buffer-end!
            editor-view-page-move!
            editor-view-cursor-visible?
            editor-view-set-cursor-visible!
            editor-view-cursor-shape
            editor-view-set-cursor-shape!
            editor-view-highlight-cursor-line?
            editor-view-set-highlight-cursor-line?!
            ;; Viewport, scroll, gutter & wrap controls
            editor-view-scroll-row
            editor-view-scroll-col
            editor-view-set-scroll!
            editor-view-scroll-by!
            editor-view-ensure-cursor-visible!
            editor-view-gutter-mode
            editor-view-set-gutter-mode!
            editor-view-wrap-lines?
            editor-view-set-wrap-lines?!
            editor-view-viewport-rows
            editor-view-text-cols
            editor-view-gutter-cols
            ;; Transactional edit commands
            editor-view-insert!
            editor-view-newline!
            editor-view-delete-forward!
            editor-view-backspace!
            editor-view-delete-selection!
            editor-view-undo!
            editor-view-redo!
            ;; Tier-2 composable virtual blocks (INV-LAY3)
            editor-view-add-composable-block!
            editor-view-remove-composable-block!
            editor-view-clear-composable-blocks!
            editor-view-composable-block-count
            ;; Composable widget
            EditorSurface))

;;; ============================================================================
;;; 1. Built-In Pure-Structural Tree-Sitter Highlight Queries & Cache
;;; ============================================================================

;; Note: C11 gm-ts-query-captures-in-range executes ts_query_cursor_next_capture
;; directly without evaluating client-side #match? predicates. Scheme special
;; forms are distinguished in O(1) via %scheme-special-forms-ht on @scheme.head.
(define %default-scheme-highlight-query-source
  "(comment) @comment
(block_comment) @comment
(string) @string
(number) @number
(boolean) @constant.builtin
(character) @string.special
(keyword) @property
[\"(\" \")\" \"[\" \"]\"] @punctuation.bracket
(list . (symbol) @scheme.head)")

(define %default-c-highlight-query-source
  "(comment) @comment
(string_literal) @string
(char_literal) @string.special
(number_literal) @number
(primitive_type) @type
(type_identifier) @type
(field_identifier) @property
(call_expression function: (identifier) @function)
(function_declarator declarator: (identifier) @function)
[\"return\" \"if\" \"else\" \"for\" \"while\" \"do\" \"switch\" \"case\" \"break\" \"continue\" \"struct\" \"typedef\" \"enum\" \"union\" \"const\" \"static\" \"extern\" \"sizeof\"] @keyword")

(define-once %scheme-special-forms-ht
  (let ((ht (make-hash-table 64)))
    (for-each
     (lambda (s) (hash-set! ht s #t))
     '("define" "define*" "define-module" "define-syntax" "define-syntax-rule"
       "define-record-type" "define-hot-record-type" "define-composable"
       "define-contract" "define-implementation" "define-inlinable" "define-once"
       "define-public" "use-modules" "lambda" "lambda*" "case-lambda"
       "let" "let*" "let-values" "let*-values" "letrec" "letrec*"
       "if" "cond" "case" "when" "unless" "begin" "and" "or" "set!"
       "quote" "quasiquote" "unquote" "unquote-splicing" "do"
       "parameterize" "with-composition-locals" "emit-node" "remember"
       "call-with-values" "with-exception-handler" "syntax-rules" "syntax-case"))
    ht))

(define-once %highlight-query-sources-box
  (make-atomic-box
   (list (cons 'scheme %default-scheme-highlight-query-source)
         (cons 'c      %default-c-highlight-query-source))))

(define-once %compiled-highlight-queries-box
  (make-atomic-box '()))

(define (register-default-highlight-query! lang-name query-source)
  (unless (symbol? lang-name)
    (raise-assertion-error 'register-default-highlight-query!
                           (format #f "expected symbol lang-name, got ~s" lang-name)))
  (unless (string? query-source)
    (raise-assertion-error 'register-default-highlight-query!
                           (format #f "expected string query-source, got ~s" query-source)))
  (let loop ()
    (let* ((cur (atomic-box-ref %highlight-query-sources-box))
           (next (cons (cons lang-name query-source)
                       (let rm ((xs cur) (acc '()))
                         (cond
                          ((null? xs) (reverse acc))
                          ((eq? (caar xs) lang-name) (rm (cdr xs) acc))
                          (else (rm (cdr xs) (cons (car xs) acc))))))))
      (unless (eq? (atomic-box-compare-and-swap! %highlight-query-sources-box cur next) cur)
        (loop))))
  ;; Drop any previously cached compiled query for LANG-NAME so next lookup recompiles.
  (let cloop ()
    (let* ((cur (atomic-box-ref %compiled-highlight-queries-box))
           (next (let rm ((xs cur) (acc '()))
                   (cond
                    ((null? xs) (reverse acc))
                    ((and (ts-query? (cdar xs))
                          (eq? (ts-language-name (ts-query-language (cdar xs))) lang-name))
                     (rm (cdr xs) acc))
                    (else (rm (cdr xs) (cons (car xs) acc)))))))
      (unless (eq? (atomic-box-compare-and-swap! %compiled-highlight-queries-box cur next) cur)
        (cloop))))
  #t)

(define (default-highlight-query-for-language lang)
  (if (not (ts-language? lang))
      #f
      (let* ((lid (ts-language-id lang))
             (cached (assv lid (atomic-box-ref %compiled-highlight-queries-box))))
        (if (and cached (ts-query? (cdr cached)) (ts-query-alive? (cdr cached)))
            (cdr cached)
            (let* ((lname (ts-language-name lang))
                   (entry (assq lname (atomic-box-ref %highlight-query-sources-box))))
              (if (not entry)
                  #f
                  (let ((res (ts-query-compile lang (cdr entry))))
                    (if (not (ok? res))
                        #f
                        (let ((q (ok-value res)))
                          (let ins-loop ()
                            (let* ((cur (atomic-box-ref %compiled-highlight-queries-box))
                                   (hit (assv lid cur)))
                              (if (and hit (ts-query? (cdr hit)) (ts-query-alive? (cdr hit)))
                                  (begin
                                    (ts-query-free! q)
                                    (cdr hit))
                                  (let ((next (cons (cons lid q)
                                                    (let rm ((xs cur) (acc '()))
                                                      (cond
                                                       ((null? xs) (reverse acc))
                                                       ((eqv? (caar xs) lid) (rm (cdr xs) acc))
                                                       (else (rm (cdr xs) (cons (car xs) acc))))))))
                                    (if (eq? (atomic-box-compare-and-swap!
                                              %compiled-highlight-queries-box cur next)
                                             cur)
                                        q
                                        (ins-loop)))))))))))))))

;;; ============================================================================
;;; 2. Validation & Low-Level Helpers
;;; ============================================================================

(define %max-byte-styles-span 131072)
(define %initial-byte-styles-cap 8192)
(define %valid-gutter-modes '(none absolute relative))
(define %valid-cursor-shapes '(block bar underline))

(define (assert-nonneg-int who name val)
  (unless (and (integer? val) (exact? val) (>= val 0))
    (raise-assertion-error who
                           (format #f "~a must be a non-negative exact integer, got ~s" name val))))

(define (assert-exact-int who name val)
  (unless (and (integer? val) (exact? val))
    (raise-assertion-error who (format #f "~a must be an exact integer, got ~s" name val))))

(define (assert-gutter-mode who mode)
  (unless (memq mode %valid-gutter-modes)
    (raise-assertion-error who
                           (format #f "gutter-mode must be one of ~s, got ~s"
                                   %valid-gutter-modes mode))))

(define (assert-cursor-shape who shape)
  (unless (memq shape %valid-cursor-shapes)
    (raise-assertion-error who
                           (format #f "cursor-shape must be one of ~s, got ~s"
                                   %valid-cursor-shapes shape))))

(define (assert-highlight-query-arg who q)
  (unless (or (eq? q 'auto) (not q) (ts-query? q))
    (raise-assertion-error who
                           (format #f "highlight-query must be 'auto, #f, or <ts-query>, got ~s" q))))

(define (assert-modifier-arg who mod)
  (unless (or (not mod) (modifier? mod) (modifier-element? mod))
    (raise-assertion-error who
                           (format #f "expected <modifier> or <modifier-element>, got ~s" mod))))

(define-inlinable (decimal-digits n)
  (let lp ((v (max 1 n)) (d 1))
    (if (< v 10) d (lp (quotient v 10) (+ d 1)))))

(define-inlinable (inherit-bg st default-bg)
  (if (color-default? (style-bg st))
      (style-with-bg st default-bg)
      st))

(define-inlinable (utf8-scalar-byte-len cp)
  (cond
   ((<= cp #x7f) 1)
   ((<= cp #x7ff) 2)
   ((<= cp #xffff) 3)
   (else 4)))

(define (text-byte-length text)
  (cond
   ((string? text) (bytevector-length (string->utf8 text)))
   ((bytevector? text) (bytevector-length text))
   ((rope? text) (rope-byte-length text))
   (else
    (raise-assertion-error 'editor-view-insert!
                           (format #f "expected string, bytevector, or <rope>, got ~s" text)))))

;;; ============================================================================
;;; 3. Phase-Split <editor-view-state>
;;; ============================================================================

(define-hot-record-type <editor-view-state>
  (%make-editor-view-state buffer
                           display-map
                           highlight-query-mode
                           scroll-margin
                           ;; Layout-phase states (read ONLY in Phase 2 Measure)
                           layout-dsnap-state
                           scroll-row-state
                           scroll-col-state
                           layout-cfg-state
                           ;; Draw-phase states (read ONLY in Phase 3 Draw)
                           point-state
                           mark-state
                           cursor-vis-state
                           cursor-shape-state
                           hl-line-state
                           syntax-epoch-state
                           ;; Non-reactive sync tracking, geometry & scratch buffers
                           last-synced-bsnap-ver
                           last-synced-syntax-ver
                           last-synced-dsnap
                           goal-col
                           vp-rows
                           text-cols
                           gutter-cols
                           blocks-ht
                           byte-styles-buf
                           cached-ts-query
                           cached-ts-theme
                           cached-capture-styles
                           cached-scheme-head-idx)
  editor-view-state?
  (buffer                 editor-view-buffer)
  (display-map            editor-view-display-map)
  (highlight-query-mode   evs-hq-mode              set-evs-hq-mode!)
  (scroll-margin          evs-scroll-margin)
  (layout-dsnap-state     evs-layout-dsnap-state)
  (scroll-row-state       evs-scroll-row-state)
  (scroll-col-state       evs-scroll-col-state)
  (layout-cfg-state       evs-layout-cfg-state)
  (point-state            evs-point-state)
  (mark-state             evs-mark-state)
  (cursor-vis-state       evs-cursor-vis-state)
  (cursor-shape-state     evs-cursor-shape-state)
  (hl-line-state          evs-hl-line-state)
  (syntax-epoch-state     evs-syntax-epoch-state)
  (last-synced-bsnap-ver  evs-last-bver            set-evs-last-bver!)
  (last-synced-syntax-ver evs-last-sver            set-evs-last-sver!)
  (last-synced-dsnap      evs-last-dsnap           set-evs-last-dsnap!)
  (goal-col               evs-goal-col             set-evs-goal-col!)
  (vp-rows                editor-view-viewport-rows set-evs-vp-rows!)
  (text-cols              editor-view-text-cols    set-evs-text-cols!)
  (gutter-cols            editor-view-gutter-cols  set-evs-gutter-cols!)
  (blocks-ht              evs-blocks-ht)
  (byte-styles-buf        evs-byte-styles-buf      set-evs-byte-styles-buf!)
  (cached-ts-query        evs-cached-ts-query      set-evs-cached-ts-query!)
  (cached-ts-theme        evs-cached-ts-theme      set-evs-cached-ts-theme!)
  (cached-capture-styles  evs-cached-cap-styles    set-evs-cached-cap-styles!)
  (cached-scheme-head-idx evs-cached-head-idx      set-evs-cached-head-idx!))

(define (assert-evs who evs)
  (unless (editor-view-state? evs)
    (raise-assertion-error who (format #f "expected <editor-view-state>, got ~s" evs))))

(define* (make-editor-view-state buffer
                                 #:key
                                 (display-map #f)
                                 (point-offset 0)
                                 (tab-width 8)
                                 (wrap-lines? #f)
                                 (gutter-mode 'absolute)
                                 (cursor-shape 'block)
                                 (highlight-cursor-line? #t)
                                 (highlight-query 'auto)
                                 (scroll-margin 2))
  (unless (buffer? buffer)
    (raise-assertion-error 'make-editor-view-state
                           (format #f "expected <buffer>, got ~s" buffer)))
  (when display-map
    (unless (display-map? display-map)
      (raise-assertion-error 'make-editor-view-state
                             (format #f "expected #f or <display-map>, got ~s" display-map)))
    (unless (eq? (display-map-buffer display-map) buffer)
      (raise-assertion-error 'make-editor-view-state
                             "display-map is bound to a different <buffer>")))
  (assert-nonneg-int 'make-editor-view-state "point-offset" point-offset)
  (unless (boolean? wrap-lines?)
    (raise-assertion-error 'make-editor-view-state "wrap-lines? must be boolean"))
  (assert-gutter-mode 'make-editor-view-state gutter-mode)
  (assert-cursor-shape 'make-editor-view-state cursor-shape)
  (unless (boolean? highlight-cursor-line?)
    (raise-assertion-error 'make-editor-view-state "highlight-cursor-line? must be boolean"))
  (assert-highlight-query-arg 'make-editor-view-state highlight-query)
  (assert-nonneg-int 'make-editor-view-state "scroll-margin" scroll-margin)
  (let* ((dmap (or display-map
                   (make-display-map buffer
                                     #:tab-width tab-width
                                     #:wrap-width #f)))
         (dsnap (display-map-snapshot dmap))
         (bsnap (display-snapshot-buffer-snapshot dsnap))
         (rope (buffer-snapshot-rope bsnap))
         (clamped-pt (buffer-clip-offset buffer (min point-offset (rope-byte-length rope))))
         (pt-anc (buffer-anchor-at buffer clamped-pt 'right)))
    (%make-editor-view-state
     buffer
     dmap
     highlight-query
     scroll-margin
     (make-state dsnap #:policy %referential-equality-policy)
     (make-state 0)
     (make-state 0)
     (make-state (vector gutter-mode wrap-lines? 0))
     (make-state pt-anc #:policy %referential-equality-policy)
     (make-state #f #:policy %referential-equality-policy)
     (make-state #t)
     (make-state cursor-shape)
     (make-state highlight-cursor-line?)
     (make-state 0)
     (buffer-snapshot-version bsnap)
     (buffer-snapshot-syntax-version bsnap)
     dsnap
     #f
     24
     76
     (if (eq? gutter-mode 'none) 0 4)
     (make-hash-table 16)
     (make-u64vector %initial-byte-styles-cap 0)
     #f
     #f
     #f
     #f)))

(define (evs-resolve-active-query evs bsnap)
  (let ((mode (evs-hq-mode evs)))
    (cond
     ((not mode) #f)
     ((ts-query? mode)
      (and (ts-query-alive? mode) mode))
     ((eq? mode 'auto)
      (let ((lang (buffer-snapshot-language bsnap)))
        (and lang (default-highlight-query-for-language lang))))
     (else #f))))

(define (editor-view-highlight-query evs)
  (assert-evs 'editor-view-highlight-query evs)
  (without-read-observation
   (lambda ()
     (evs-resolve-active-query evs (buffer-snapshot (editor-view-buffer evs))))))

(define (editor-view-set-highlight-query! evs query-or-mode)
  (assert-evs 'editor-view-set-highlight-query! evs)
  (assert-highlight-query-arg 'editor-view-set-highlight-query! query-or-mode)
  (set-evs-hq-mode! evs query-or-mode)
  (set-evs-cached-ts-query! evs #f)
  (call-with-mutable-snapshot
   (lambda ()
     (state-set! (evs-syntax-epoch-state evs)
                 (+ (state-peek (evs-syntax-epoch-state evs)) 1))))
  #t)

(define (editor-view-display-snapshot evs)
  (assert-evs 'editor-view-display-snapshot evs)
  (without-read-observation
   (lambda () (state-peek (evs-layout-dsnap-state evs)))))

(define (editor-view-sync! evs)
  "Synchronize <editor-view-state> against its <buffer> and <display-map>.
Updates Layout-phase state ONLY when text/decorations/wrap geometry changed,
and bumps Draw-only syntax-epoch when ONLY syntax-tree/syntax-version changed."
  (assert-evs 'editor-view-sync! evs)
  (without-read-observation
   (lambda ()
     (let* ((dmap (editor-view-display-map evs))
            (dsnap (display-map-snapshot dmap))
            (bsnap (display-snapshot-buffer-snapshot dsnap))
            (bver (buffer-snapshot-version bsnap))
            (sver (buffer-snapshot-syntax-version bsnap))
            (prev-dsnap (evs-last-dsnap evs))
            (prev-bver (evs-last-bver evs))
            (prev-sver (evs-last-sver evs))
            (same-tree? (and prev-dsnap
                             (= bver prev-bver)
                             (eq? (display-snapshot-rows-sumtree dsnap)
                                  (display-snapshot-rows-sumtree prev-dsnap)))))
       (set-evs-last-dsnap! evs dsnap)
       (set-evs-last-bver! evs bver)
       (set-evs-last-sver! evs sver)
       (cond
        ((not same-tree?)
         (call-with-mutable-snapshot
          (lambda ()
            (state-set! (evs-layout-dsnap-state evs) dsnap)))
         'layout)
        ((not (= sver prev-sver))
         (call-with-mutable-snapshot
          (lambda ()
            (state-set! (evs-syntax-epoch-state evs)
                        (+ (state-peek (evs-syntax-epoch-state evs)) 1))))
         'draw)
        (else 'clean))))))

(define (editor-view-notify-syntax! evs)
  "Notify <editor-view-state> of an async syntax reparse (Draw-only invalidation)."
  (assert-evs 'editor-view-notify-syntax! evs)
  (let ((kind (editor-view-sync! evs)))
    (when (eq? kind 'clean)
      (call-with-mutable-snapshot
       (lambda ()
         (state-set! (evs-syntax-epoch-state evs)
                     (+ (state-peek (evs-syntax-epoch-state evs)) 1)))))
    #t))

(define (editor-view-reparse-syntax! evs)
  "Synchronously reparse buffer syntax and trigger Draw-only highlight refresh."
  (assert-evs 'editor-view-reparse-syntax! evs)
  (let ((res (buffer-reparse-now! (editor-view-buffer evs))))
    (editor-view-sync! evs)
    res))

;;; ============================================================================
;;; 4. Point, Mark, Selection, Scrolling & Navigation
;;; ============================================================================

(define (editor-view-point-anchor evs)
  (assert-evs 'editor-view-point-anchor evs)
  (without-read-observation (lambda () (state-peek (evs-point-state evs)))))

(define (editor-view-mark-anchor evs)
  (assert-evs 'editor-view-mark-anchor evs)
  (without-read-observation (lambda () (state-peek (evs-mark-state evs)))))

(define (editor-view-point-offset evs)
  (assert-evs 'editor-view-point-offset evs)
  (without-read-observation
   (lambda ()
     (let* ((bsnap (buffer-snapshot (editor-view-buffer evs)))
            (anc (state-peek (evs-point-state evs))))
       (snapshot-resolve-anchor bsnap anc)))))

(define (editor-view-point-display-point evs)
  (assert-evs 'editor-view-point-display-point evs)
  (without-read-observation
   (lambda ()
     (let* ((dsnap (display-map-snapshot (editor-view-display-map evs)))
            (bsnap (display-snapshot-buffer-snapshot dsnap))
            (pt (snapshot-resolve-anchor bsnap (state-peek (evs-point-state evs)))))
       (buffer-byte->display-point dsnap pt)))))

(define (editor-view-mark-offset evs)
  (assert-evs 'editor-view-mark-offset evs)
  (without-read-observation
   (lambda ()
     (let ((m (state-peek (evs-mark-state evs))))
       (and m (snapshot-resolve-anchor (buffer-snapshot (editor-view-buffer evs)) m))))))

(define (editor-view-selection-range evs)
  (assert-evs 'editor-view-selection-range evs)
  (without-read-observation
   (lambda ()
     (let ((m (state-peek (evs-mark-state evs))))
       (if (not m)
           #f
           (let* ((bsnap (buffer-snapshot (editor-view-buffer evs)))
                  (p (snapshot-resolve-anchor bsnap (state-peek (evs-point-state evs))))
                  (mo (snapshot-resolve-anchor bsnap m)))
             (if (= p mo)
                 #f
                 (if (< p mo) (cons p mo) (cons mo p)))))))))

(define (editor-view-scroll-row evs)
  (assert-evs 'editor-view-scroll-row evs)
  (without-read-observation (lambda () (state-peek (evs-scroll-row-state evs)))))

(define (editor-view-scroll-col evs)
  (assert-evs 'editor-view-scroll-col evs)
  (without-read-observation (lambda () (state-peek (evs-scroll-col-state evs)))))

(define (editor-view-gutter-mode evs)
  (assert-evs 'editor-view-gutter-mode evs)
  (without-read-observation
   (lambda () (vector-ref (state-peek (evs-layout-cfg-state evs)) 0))))

(define (editor-view-wrap-lines? evs)
  (assert-evs 'editor-view-wrap-lines? evs)
  (without-read-observation
   (lambda () (vector-ref (state-peek (evs-layout-cfg-state evs)) 1))))

(define (editor-view-cursor-visible? evs)
  (assert-evs 'editor-view-cursor-visible? evs)
  (without-read-observation (lambda () (state-peek (evs-cursor-vis-state evs)))))

(define (editor-view-set-cursor-visible! evs visible?)
  (assert-evs 'editor-view-set-cursor-visible! evs)
  (unless (boolean? visible?)
    (raise-assertion-error 'editor-view-set-cursor-visible! "visible? must be boolean"))
  (unless (eq? visible? (editor-view-cursor-visible? evs))
    (call-with-mutable-snapshot
     (lambda () (state-set! (evs-cursor-vis-state evs) visible?))))
  #t)

(define (editor-view-cursor-shape evs)
  (assert-evs 'editor-view-cursor-shape evs)
  (without-read-observation (lambda () (state-peek (evs-cursor-shape-state evs)))))

(define (editor-view-set-cursor-shape! evs shape)
  (assert-evs 'editor-view-set-cursor-shape! evs)
  (assert-cursor-shape 'editor-view-set-cursor-shape! shape)
  (unless (eq? shape (editor-view-cursor-shape evs))
    (call-with-mutable-snapshot
     (lambda () (state-set! (evs-cursor-shape-state evs) shape))))
  #t)

(define (editor-view-highlight-cursor-line? evs)
  (assert-evs 'editor-view-highlight-cursor-line? evs)
  (without-read-observation (lambda () (state-peek (evs-hl-line-state evs)))))

(define (editor-view-set-highlight-cursor-line?! evs enabled?)
  (assert-evs 'editor-view-set-highlight-cursor-line?! evs)
  (unless (boolean? enabled?)
    (raise-assertion-error 'editor-view-set-highlight-cursor-line?! "enabled? must be boolean"))
  (unless (eq? enabled? (editor-view-highlight-cursor-line? evs))
    (call-with-mutable-snapshot
     (lambda () (state-set! (evs-hl-line-state evs) enabled?))))
  #t)

(define (editor-view-set-gutter-mode! evs mode)
  (assert-evs 'editor-view-set-gutter-mode! evs)
  (assert-gutter-mode 'editor-view-set-gutter-mode! mode)
  (let* ((cfg (without-read-observation (lambda () (state-peek (evs-layout-cfg-state evs)))))
         (old-mode (vector-ref cfg 0)))
    (unless (eq? old-mode mode)
      (call-with-mutable-snapshot
       (lambda ()
         (state-set! (evs-layout-cfg-state evs)
                     (vector mode (vector-ref cfg 1) (vector-ref cfg 2)))))))
  #t)

(define (editor-view-set-wrap-lines?! evs wrap?)
  (assert-evs 'editor-view-set-wrap-lines?! evs)
  (unless (boolean? wrap?)
    (raise-assertion-error 'editor-view-set-wrap-lines?! "wrap? must be boolean"))
  (let* ((cfg (without-read-observation (lambda () (state-peek (evs-layout-cfg-state evs)))))
         (old-wrap? (vector-ref cfg 1)))
    (unless (eq? old-wrap? wrap?)
      (unless wrap?
        (display-map-set-wrap-width! (editor-view-display-map evs) #f))
      (call-with-mutable-snapshot
       (lambda ()
         (state-set! (evs-layout-cfg-state evs)
                     (vector (vector-ref cfg 0) wrap? (vector-ref cfg 2)))
         (when wrap?
           (state-set! (evs-scroll-col-state evs) 0))))
      (editor-view-sync! evs)))
  #t)

(define* (editor-view-set-scroll! evs row #:optional (col #f))
  (assert-evs 'editor-view-set-scroll! evs)
  (assert-exact-int 'editor-view-set-scroll! "row" row)
  (when col (assert-exact-int 'editor-view-set-scroll! "col" col))
  (without-read-observation
   (lambda ()
     (let* ((dsnap (display-map-snapshot (editor-view-display-map evs)))
            (total (max 1 (display-snapshot-row-count dsnap)))
            (max-row (max 0 (- total 1)))
            (new-row (max 0 (min max-row row)))
            (cur-row (state-peek (evs-scroll-row-state evs)))
            (wrap? (editor-view-wrap-lines? evs))
            (cur-col (state-peek (evs-scroll-col-state evs)))
            (new-col (cond
                      (wrap? 0)
                      (col (max 0 col))
                      (else cur-col))))
       (when (or (not (= new-row cur-row)) (not (= new-col cur-col)))
         (call-with-mutable-snapshot
          (lambda ()
            (when (not (= new-row cur-row))
              (state-set! (evs-scroll-row-state evs) new-row))
            (when (not (= new-col cur-col))
              (state-set! (evs-scroll-col-state evs) new-col))))
         (display-map-set-viewport! (editor-view-display-map evs)
                                    new-row (max 1 (editor-view-viewport-rows evs)))))))
  #t)

(define* (editor-view-scroll-by! evs drow #:optional (dcol 0))
  (assert-evs 'editor-view-scroll-by! evs)
  (assert-exact-int 'editor-view-scroll-by! "drow" drow)
  (assert-exact-int 'editor-view-scroll-by! "dcol" dcol)
  (editor-view-set-scroll! evs
                           (+ (editor-view-scroll-row evs) drow)
                           (+ (editor-view-scroll-col evs) dcol)))

(define (editor-view-ensure-cursor-visible! evs)
  (assert-evs 'editor-view-ensure-cursor-visible! evs)
  (without-read-observation
   (lambda ()
     (let* ((dmap (editor-view-display-map evs))
            (dsnap (display-map-snapshot dmap))
            (bsnap (display-snapshot-buffer-snapshot dsnap))
            (pt (snapshot-resolve-anchor bsnap (state-peek (evs-point-state evs))))
            (dpt (buffer-byte->display-point dsnap pt))
            (drow (display-point-row dpt))
            (dcol (display-point-col dpt))
            (total (max 1 (display-snapshot-row-count dsnap)))
            (vp-h (max 1 (editor-view-viewport-rows evs)))
            (txt-w (max 1 (editor-view-text-cols evs)))
            (margin (min (evs-scroll-margin evs) (quotient (max 0 (- vp-h 1)) 2)))
            (cur-top (state-peek (evs-scroll-row-state evs)))
            (max-top (max 0 (- total vp-h)))
            (new-top (cond
                      ((< drow (+ cur-top margin))
                       (max 0 (- drow margin)))
                      ((>= drow (- (+ cur-top vp-h) margin))
                       (min max-top (+ (- drow vp-h -1) margin)))
                      (else
                       (min max-top cur-top))))
            (wrap? (editor-view-wrap-lines? evs))
            (cur-left (state-peek (evs-scroll-col-state evs)))
            (new-left (cond
                       (wrap? 0)
                       ((< dcol cur-left) dcol)
                       ((>= dcol (+ cur-left txt-w)) (+ (- dcol txt-w) 1))
                       (else cur-left))))
       (when (or (not (= new-top cur-top)) (not (= new-left cur-left)))
         (call-with-mutable-snapshot
          (lambda ()
            (when (not (= new-top cur-top))
              (state-set! (evs-scroll-row-state evs) new-top))
            (when (not (= new-left cur-left))
              (state-set! (evs-scroll-col-state evs) new-left))))
         (display-map-set-viewport! dmap new-top vp-h)))))
  #t)

(define* (editor-view-set-point! evs byte-off
                                 #:key
                                 (ensure-visible? #t)
                                 (preserve-goal-col? #f))
  (assert-evs 'editor-view-set-point! evs)
  (assert-exact-int 'editor-view-set-point! "byte-off" byte-off)
  (let* ((buf (editor-view-buffer evs))
         (bsnap (buffer-snapshot buf))
         (len (rope-byte-length (buffer-snapshot-rope bsnap)))
         (clamped (buffer-clip-offset buf (max 0 (min len byte-off))))
         (cur-pt (editor-view-point-offset evs)))
    (unless preserve-goal-col?
      (set-evs-goal-col! evs #f))
    (unless (= clamped cur-pt)
      (let ((anc (buffer-anchor-at buf clamped 'right)))
        (call-with-mutable-snapshot
         (lambda () (state-set! (evs-point-state evs) anc)))))
    (when ensure-visible?
      (editor-view-ensure-cursor-visible! evs))
    clamped))

(define* (editor-view-set-mark! evs #:optional (byte-off #f))
  (assert-evs 'editor-view-set-mark! evs)
  (let* ((buf (editor-view-buffer evs))
         (bsnap (buffer-snapshot buf))
         (len (rope-byte-length (buffer-snapshot-rope bsnap)))
         (target (if byte-off
                     (begin
                       (assert-exact-int 'editor-view-set-mark! "byte-off" byte-off)
                       (buffer-clip-offset buf (max 0 (min len byte-off))))
                     (editor-view-point-offset evs)))
         (anc (buffer-anchor-at buf target 'left)))
    (call-with-mutable-snapshot
     (lambda () (state-set! (evs-mark-state evs) anc)))
    target))

(define (editor-view-clear-mark! evs)
  (assert-evs 'editor-view-clear-mark! evs)
  (when (editor-view-mark-anchor evs)
    (call-with-mutable-snapshot
     (lambda () (state-set! (evs-mark-state evs) #f))))
  #t)

(define (step-forward-grapheme-byte rope byte-off)
  (let ((total (rope-byte-length rope)))
    (if (>= byte-off total)
        total
        (let* ((c0 (rope-byte->char rope byte-off))
               (total-c (rope-char-length rope))
               (c1 (min total-c (+ c0 1))))
          ;; Advance past trailing zero-width combining marks and ZWJ sequences.
          (let lp ((ci c1))
            (if (>= ci total-c)
                (rope-char->byte rope ci)
                (let* ((b (rope-char->byte rope ci))
                       (ch (rope-char-after rope b)))
                  (cond
                   ((not ch) b)
                   ((= (char->integer ch) #x200d)
                    (lp (min total-c (+ ci 2))))
                   ((= (gm-unicode-char-width ch) 0)
                    (lp (+ ci 1)))
                   (else b)))))))))

(define (step-backward-grapheme-byte rope byte-off)
  (if (<= byte-off 0)
      0
      (let* ((c0 (rope-byte->char rope byte-off))
             (c1 (max 0 (- c0 1))))
        ;; Step backward across zero-width combining marks to cluster lead scalar.
        (let lp ((ci c1))
          (if (<= ci 0)
              0
              (let* ((b (rope-char->byte rope ci))
                     (ch (rope-char-after rope b)))
                (cond
                 ((and ch (= (gm-unicode-char-width ch) 0))
                  (lp (- ci 1)))
                 ((and (> ci 0)
                       (let ((pch (rope-char-before rope b)))
                         (and pch (= (char->integer pch) #x200d))))
                  (lp (max 0 (- ci 2))))
                 (else b))))))))

(define (editor-view-move-char! evs delta)
  (assert-evs 'editor-view-move-char! evs)
  (assert-exact-int 'editor-view-move-char! "delta" delta)
  (let* ((rope (buffer-snapshot-rope (buffer-snapshot (editor-view-buffer evs))))
         (start (editor-view-point-offset evs)))
    (let lp ((rem delta) (pos start))
      (cond
       ((= rem 0)
        (editor-view-set-point! evs pos))
       ((> rem 0)
        (let ((nxt (step-forward-grapheme-byte rope pos)))
          (if (= nxt pos)
              (editor-view-set-point! evs pos)
              (lp (- rem 1) nxt))))
       (else
        (let ((prv (step-backward-grapheme-byte rope pos)))
          (if (= prv pos)
              (editor-view-set-point! evs pos)
              (lp (+ rem 1) prv))))))))

(define (find-non-block-row dsnap start-row dir fallback-row)
  (let ((total (display-snapshot-row-count dsnap)))
    (let lp ((r start-row))
      (cond
       ((or (< r 0) (>= r total)) fallback-row)
       ((not (eq? (display-row-kind (display-snapshot-row-at dsnap r)) 'block-line)) r)
       (else (lp (+ r dir)))))))

(define (editor-view-move-line! evs delta)
  (assert-evs 'editor-view-move-line! evs)
  (assert-exact-int 'editor-view-move-line! "delta" delta)
  (if (= delta 0)
      (editor-view-point-offset evs)
      (without-read-observation
       (lambda ()
         (let* ((dsnap (display-map-snapshot (editor-view-display-map evs)))
                (bsnap (display-snapshot-buffer-snapshot dsnap))
                (total (display-snapshot-row-count dsnap))
                (pt (snapshot-resolve-anchor bsnap (state-peek (evs-point-state evs))))
                (dpt (buffer-byte->display-point dsnap pt))
                (cur-row (display-point-row dpt))
                (target-col (or (evs-goal-col evs) (display-point-col dpt)))
                (dir (if (< delta 0) -1 1))
                (clamped (max 0 (min (- total 1) (+ cur-row delta))))
                (eff-row (find-non-block-row dsnap clamped dir cur-row))
                (next-byte (display-point->buffer-byte
                            dsnap (make-display-point eff-row target-col))))
           (set-evs-goal-col! evs target-col)
           (editor-view-set-point! evs next-byte #:preserve-goal-col? #t))))))

(define (editor-view-move-line-start! evs)
  (assert-evs 'editor-view-move-line-start! evs)
  (let* ((dsnap (display-map-snapshot (editor-view-display-map evs)))
         (dpt (editor-view-point-display-point evs))
         (row (display-snapshot-row-at dsnap (display-point-row dpt))))
    (editor-view-set-point! evs (display-row-buffer-start-byte row))))

(define (editor-view-move-line-end! evs)
  (assert-evs 'editor-view-move-line-end! evs)
  (let* ((dsnap (display-map-snapshot (editor-view-display-map evs)))
         (dpt (editor-view-point-display-point evs))
         (row (display-snapshot-row-at dsnap (display-point-row dpt))))
    (editor-view-set-point! evs (display-row-buffer-end-byte row))))

(define (editor-view-move-buffer-start! evs)
  (assert-evs 'editor-view-move-buffer-start! evs)
  (editor-view-set-point! evs 0))

(define (editor-view-move-buffer-end! evs)
  (assert-evs 'editor-view-move-buffer-end! evs)
  (editor-view-set-point! evs (buffer-byte-length (editor-view-buffer evs))))

(define (editor-view-page-move! evs pages)
  (assert-evs 'editor-view-page-move! evs)
  (assert-exact-int 'editor-view-page-move! "pages" pages)
  (let ((step (max 1 (- (editor-view-viewport-rows evs) 2))))
    (editor-view-move-line! evs (* pages step))))

;;; ============================================================================
;;; 5. Transactional Buffer Edit Commands & Tier-2 Composable Virtual Blocks
;;; ============================================================================

(define (editor-view-insert! evs text)
  (assert-evs 'editor-view-insert! evs)
  (let* ((buf (editor-view-buffer evs))
         (pt (editor-view-point-offset evs))
         (blen (text-byte-length text)))
    (buffer-insert! buf pt text)
    (let* ((new-pt (+ pt blen))
           (new-anc (buffer-anchor-at buf new-pt 'right)))
      (set-evs-goal-col! evs #f)
      (call-with-mutable-snapshot
       (lambda () (state-set! (evs-point-state evs) new-anc)))
      (editor-view-sync! evs)
      (editor-view-ensure-cursor-visible! evs)
      new-pt)))

(define (editor-view-newline! evs)
  (editor-view-insert! evs "\n"))

(define (editor-view-delete-forward! evs)
  (assert-evs 'editor-view-delete-forward! evs)
  (let* ((buf (editor-view-buffer evs))
         (rope (buffer-snapshot-rope (buffer-snapshot buf)))
         (pt (editor-view-point-offset evs))
         (len (rope-byte-length rope)))
    (if (>= pt len)
        #f
        (let ((end-b (step-forward-grapheme-byte rope pt)))
          (buffer-delete! buf pt end-b)
          (set-evs-goal-col! evs #f)
          (call-with-mutable-snapshot
           (lambda () (state-set! (evs-point-state evs) (buffer-anchor-at buf pt 'right))))
          (editor-view-sync! evs)
          (editor-view-ensure-cursor-visible! evs)
          #t))))

(define (editor-view-backspace! evs)
  (assert-evs 'editor-view-backspace! evs)
  (let* ((buf (editor-view-buffer evs))
         (rope (buffer-snapshot-rope (buffer-snapshot buf)))
         (pt (editor-view-point-offset evs)))
    (if (<= pt 0)
        #f
        (let ((start-b (step-backward-grapheme-byte rope pt)))
          (buffer-delete! buf start-b pt)
          (set-evs-goal-col! evs #f)
          (call-with-mutable-snapshot
           (lambda () (state-set! (evs-point-state evs) (buffer-anchor-at buf start-b 'right))))
          (editor-view-sync! evs)
          (editor-view-ensure-cursor-visible! evs)
          #t))))

(define (editor-view-delete-selection! evs)
  (assert-evs 'editor-view-delete-selection! evs)
  (let ((sel (editor-view-selection-range evs)))
    (if (not sel)
        #f
        (let ((buf (editor-view-buffer evs))
              (s (car sel))
              (e (cdr sel)))
          (buffer-delete! buf s e)
          (set-evs-goal-col! evs #f)
          (call-with-mutable-snapshot
           (lambda ()
             (state-set! (evs-mark-state evs) #f)
             (state-set! (evs-point-state evs) (buffer-anchor-at buf s 'right))))
          (editor-view-sync! evs)
          (editor-view-ensure-cursor-visible! evs)
          #t))))

(define (editor-view-undo! evs)
  (assert-evs 'editor-view-undo! evs)
  (let* ((buf (editor-view-buffer evs))
         (ok? (buffer-undo! buf)))
    (when ok?
      (set-evs-goal-col! evs #f)
      (let* ((pt (editor-view-point-offset evs))
             (anc (buffer-anchor-at buf pt 'right)))
        (call-with-mutable-snapshot
         (lambda () (state-set! (evs-point-state evs) anc))))
      (editor-view-sync! evs)
      (editor-view-ensure-cursor-visible! evs))
    ok?))

(define (editor-view-redo! evs)
  (assert-evs 'editor-view-redo! evs)
  (let* ((buf (editor-view-buffer evs))
         (ok? (buffer-redo! buf)))
    (when ok?
      (set-evs-goal-col! evs #f)
      (let* ((pt (editor-view-point-offset evs))
             (anc (buffer-anchor-at buf pt 'right)))
        (call-with-mutable-snapshot
         (lambda () (state-set! (evs-point-state evs) anc))))
      (editor-view-sync! evs)
      (editor-view-ensure-cursor-visible! evs))
    ok?))

(define (bump-blocks-epoch! evs)
  (let ((cfg (without-read-observation (lambda () (state-peek (evs-layout-cfg-state evs))))))
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! (evs-layout-cfg-state evs)
                   (vector (vector-ref cfg 0)
                           (vector-ref cfg 1)
                           (+ (vector-ref cfg 2) 1)))))))

(define* (editor-view-add-composable-block! evs anchor composable-fn
                                            #:key (placement 'below) (height 1))
  (assert-evs 'editor-view-add-composable-block! evs)
  (unless (anchor? anchor)
    (raise-assertion-error 'editor-view-add-composable-block!
                           (format #f "expected <anchor>, got ~s" anchor)))
  (unless (procedure? composable-fn)
    (raise-assertion-error 'editor-view-add-composable-block!
                           (format #f "expected procedure composable-fn, got ~s" composable-fn)))
  (unless (memq placement '(above below))
    (raise-assertion-error 'editor-view-add-composable-block!
                           (format #f "placement must be 'above or 'below, got ~s" placement)))
  (unless (and (integer? height) (exact? height) (>= height 1) (<= height 256))
    (raise-assertion-error 'editor-view-add-composable-block!
                           (format #f "height must be an exact integer in [1, 256], got ~s" height)))
  (let* ((placeholder-lines (make-list height ""))
         (bid (display-map-add-block! (editor-view-display-map evs)
                                      anchor placement placeholder-lines)))
    (hashv-set! (evs-blocks-ht evs) bid (vector height composable-fn))
    (bump-blocks-epoch! evs)
    (editor-view-sync! evs)
    bid))

(define (editor-view-remove-composable-block! evs block-id)
  (assert-evs 'editor-view-remove-composable-block! evs)
  (hashv-remove! (evs-blocks-ht evs) block-id)
  (let ((removed? (display-map-remove-block! (editor-view-display-map evs) block-id)))
    (when removed?
      (bump-blocks-epoch! evs)
      (editor-view-sync! evs))
    removed?))

(define (editor-view-clear-composable-blocks! evs)
  (assert-evs 'editor-view-clear-composable-blocks! evs)
  (let ((ids (hash-map->list (lambda (k _v) k) (evs-blocks-ht evs))))
    (hash-clear! (evs-blocks-ht evs))
    (for-each (lambda (bid)
                (display-map-remove-block! (editor-view-display-map evs) bid))
              ids)
    (when (pair? ids)
      (bump-blocks-epoch! evs)
      (editor-view-sync! evs)))
  #t)

(define (editor-view-composable-block-count evs)
  (assert-evs 'editor-view-composable-block-count evs)
  (hash-count (const #t) (evs-blocks-ht evs)))

;;; ============================================================================
;;; 6. Batched Tree-Sitter Viewport Highlighting & Tier-1 Surface Renderer
;;; ============================================================================

(define (ensure-capture-styles! evs query theme default-bg)
  (if (and (eq? query (evs-cached-ts-query evs))
           (eq? theme (evs-cached-ts-theme evs))
           (evs-cached-cap-styles evs))
      (values (evs-cached-cap-styles evs) (evs-cached-head-idx evs))
      (let* ((names (ts-query-capture-names query))
             (n (vector-length names))
             (styles (make-vector n (theme-face theme 'default)))
             (def-face (theme-face theme 'default))
             (head-idx #f))
        (do ((i 0 (+ i 1))) ((>= i n))
          (let* ((raw-name (vector-ref names i))
                 (s (if (symbol? raw-name) (symbol->string raw-name) raw-name)))
            (if (string=? s "scheme.head")
                (begin
                  (set! head-idx i)
                  (vector-set! styles i
                               (inherit-bg (theme-capture-style theme "function" def-face)
                                           default-bg)))
                (vector-set! styles i
                             (inherit-bg (theme-capture-style theme s def-face)
                                         default-bg)))))
        (set-evs-cached-ts-query! evs query)
        (set-evs-cached-ts-theme! evs theme)
        (set-evs-cached-cap-styles! evs styles)
        (set-evs-cached-head-idx! evs head-idx)
        (values styles head-idx))))

(define (ensure-node-hl-buf! ns span)
  (let* ((buf (ens-hl-buf ns))
         (cap (u64vector-length buf)))
    (if (>= cap span)
        buf
        (let* ((target (min %max-byte-styles-span
                            (let lp ((c (* cap 2))) (if (>= c span) c (lp (* c 2))))))
               (nbuf (make-u64vector target 0)))
          (set-ens-hl-buf! ns nbuf)
          nbuf))))

(define (compute-viewport-byte-bounds vis-rows)
  (let lp ((rows vis-rows) (mn #f) (mx 0))
    (if (null? rows)
        (if mn (values mn mx) (values 0 0))
        (let ((r (car rows)))
          (if (eq? (display-row-kind r) 'block-line)
              (lp (cdr rows) mn mx)
              (let ((b0 (display-row-buffer-start-byte r))
                    (b1 (display-row-buffer-end-byte r)))
                (lp (cdr rows)
                    (if mn (min mn b0) b0)
                    (max mx b1))))))))

(define (clear-shifted-tree! ns)
  (let ((st (ens-shifted-tree ns)))
    (when st
      (when (ts-tree-alive? st)
        (ts-tree-free! st))
      (set-ens-shifted-tree! ns #f)
      (set-ens-shifted-base-tree! ns #f)
      (set-ens-shifted-ver! ns -1))))

(define (resolve-viewport-syntax-tree! ns evs bsnap)
  ;; Instant O(depth) ts_tree_edit offset synchronization so edits ahead of background
  ;; syntax reparsing preserve exact downstream token highlights & minimal ANSI diffs.
  (let ((raw-tree (buffer-snapshot-syntax-tree bsnap))
        (bver (buffer-snapshot-version bsnap))
        (sver (buffer-snapshot-syntax-version bsnap)))
    (cond
     ((not (and raw-tree (ts-tree-alive? raw-tree)))
      (clear-shifted-tree! ns)
      #f)
     ((= sver bver)
      (clear-shifted-tree! ns)
      raw-tree)
     ((< sver bver)
      (let ((buf (editor-view-buffer evs))
            (st (ens-shifted-tree ns)))
        (if (and st
                 (ts-tree-alive? st)
                 (eq? (ens-shifted-base-tree ns) raw-tree)
                 (<= (ens-shifted-ver ns) bver))
            (if (= (ens-shifted-ver ns) bver)
                st
                (let ((deltas (buffer-deltas-since buf (ens-shifted-ver ns) bver)))
                  (if deltas
                      (begin
                        (for-each (lambda (d) (ts-tree-apply-delta! st d)) deltas)
                        (set-ens-shifted-ver! ns bver)
                        st)
                      (begin
                        (clear-shifted-tree! ns)
                        raw-tree))))
            (begin
              (clear-shifted-tree! ns)
              (let ((deltas (buffer-deltas-since buf sver bver)))
                (if deltas
                    (let ((cp (ts-tree-copy raw-tree)))
                      (for-each (lambda (d) (ts-tree-apply-delta! cp d)) deltas)
                      (set-ens-shifted-base-tree! ns raw-tree)
                      (set-ens-shifted-ver! ns bver)
                      (set-ens-shifted-tree! ns cp)
                      cp)
                    raw-tree))))))
     (else
      (clear-shifted-tree! ns)
      raw-tree))))

(define (prepare-viewport-highlights! ns evs bsnap theme default-face vis-rows)
  ;; Returns (values styles-u64-or-#f vp-min-byte vp-span).
  ;; Caches per-<editor-node-state> so unedited sibling split panes & cursor-move frames
  ;; reuse viewport syntax styles in O(1) (0 us, 0 B) without re-running Tree-sitter queries.
  (let* ((tree (resolve-viewport-syntax-tree! ns evs bsnap))
         (query (evs-resolve-active-query evs bsnap)))
    (if (not (and tree query
                  (ts-tree-alive? tree)
                  (ts-query-alive? query)
                  (= (ts-language-id (ts-query-language query))
                     (ts-language-id (ts-tree-language tree)))))
        (values #f 0 0)
        (call-with-values
          (lambda () (compute-viewport-byte-bounds vis-rows))
          (lambda (vp-min vp-max)
            (let ((span (min %max-byte-styles-span (max 0 (- vp-max vp-min)))))
              (cond
               ((= span 0)
                (values #f 0 0))
               ((and (eq? bsnap (ens-hl-bsnap ns))
                     (eq? query (ens-hl-query ns))
                     (eq? theme (ens-hl-theme ns))
                     (= vp-min (ens-hl-vp-min ns))
                     (= span (ens-hl-vp-span ns)))
                (values (ens-hl-buf ns) vp-min span))
               (else
                (let* ((vp-end (+ vp-min span))
                       (buf (ensure-node-hl-buf! ns span))
                       (default-bg (style-bg default-face))
                       (kw-style (inherit-bg (theme-capture-style theme "keyword" default-face)
                                             default-bg))
                       (rope (buffer-snapshot-rope bsnap))
                       (packed (ts-query-captures-packed query tree vp-min vp-end
                                                         #:max-captures 8192))
                       (plen (u32vector-length packed)))
                  (do ((i 0 (+ i 1))) ((>= i span))
                    (u64vector-set! buf i default-face))
                  (call-with-values
                    (lambda () (ensure-capture-styles! evs query theme default-bg))
                    (lambda (cap-styles head-idx)
                      (let ((clen (vector-length cap-styles)))
                        (do ((off 0 (+ off 8))) ((>= off plen))
                          (let* ((cidx (u32vector-ref packed (+ off 1)))
                                 (sb   (u32vector-ref packed (+ off 2)))
                                 (eb   (u32vector-ref packed (+ off 3))))
                            (when (and (< cidx clen) (< sb eb))
                              (let* ((cs (max vp-min sb))
                                     (ce (min vp-end eb))
                                     (st (if (and head-idx
                                                  (= cidx head-idx)
                                                  (<= (- eb sb) 32)
                                                  (hash-ref %scheme-special-forms-ht
                                                            (rope-slice->string rope sb eb #:lossy? #t)))
                                             kw-style
                                             (vector-ref cap-styles cidx))))
                                (do ((b cs (+ b 1))) ((>= b ce))
                                  (u64vector-set! buf (- b vp-min) st)))))))))
                  (set-ens-hl-bsnap! ns bsnap)
                  (set-ens-hl-query! ns query)
                  (set-ens-hl-theme! ns theme)
                  (set-ens-hl-vp-min! ns vp-min)
                  (set-ens-hl-vp-span! ns span)
                  (values buf vp-min span))))))))))

(define-inlinable (apply-bg-overlay base-st byte-off sel-start sel-end
                                    on-cursor-line? default-bg cursor-line-bg region-bg)
  (cond
   ((and sel-start sel-end (>= byte-off sel-start) (< byte-off sel-end))
    (style-with-bg base-st region-bg))
   ((and on-cursor-line? (= (style-bg base-st) default-bg))
    (style-with-bg base-st cursor-line-bg))
   (else base-st)))

(define (valid-utf8-fffd-at? bv rel-b len)
  (and (<= (+ rel-b 3) len)
       (= (bytevector-u8-ref bv rel-b) #xef)
       (= (bytevector-u8-ref bv (+ rel-b 1)) #xbf)
       (= (bytevector-u8-ref bv (+ rel-b 2)) #xbd)))

(define (draw-buffer-segment! surf row-y start-x seg rope has-raw?
                              hl-buf vp-min vp-span
                              default-face raw-badge-face
                              sel-start sel-end on-cursor-line?
                              default-bg cursor-line-bg region-bg)
  (let* ((text (display-segment-text seg))
         (slen (string-length text))
         (b0 (display-segment-buffer-start-byte seg))
         (b1 (display-segment-buffer-end-byte seg)))
    (when (> slen 0)
      (let* ((seg-bv (and has-raw? (> b1 b0) (rope-slice->bytevector rope b0 b1)))
             (bv-len (if seg-bv (bytevector-length seg-bv) 0)))
        (define (char-byte-step ch rel-b)
          (let ((cp (char->integer ch)))
            (if (and seg-bv (= cp #xfffd) (not (valid-utf8-fffd-at? seg-bv rel-b bv-len)))
                (values 1 #t)
                (values (utf8-scalar-byte-len cp) #f))))
        (define (style-at-byte abs-b raw-bad?)
          (let ((base (cond
                       (raw-bad? raw-badge-face)
                       ((and hl-buf (>= abs-b vp-min) (< (- abs-b vp-min) vp-span))
                        (u64vector-ref hl-buf (- abs-b vp-min)))
                       (else default-face))))
            (apply-bg-overlay base abs-b sel-start sel-end
                              on-cursor-line? default-bg cursor-line-bg region-bg)))
        ;; Group consecutive characters with identical final 60-bit style without splitting
        ;; inside a multi-scalar grapheme cluster (combining marks / ZWJ sequences).
        (let loop ((i 0) (rel-b 0) (col-x start-x))
          (when (< i slen)
            (let* ((ch0 (string-ref text i)))
              (call-with-values
                (lambda () (char-byte-step ch0 rel-b))
                (lambda (step0 bad0?)
                  (let ((run-st (style-at-byte (+ b0 rel-b) bad0?)))
                    (let scan ((j (+ i 1))
                               (rb (+ rel-b step0))
                               (prev-zwj? (= (char->integer ch0) #x200d)))
                      (if (>= j slen)
                          (surface-draw-string! surf col-x row-y text run-st #:start i #:end j)
                          (let* ((chj (string-ref text j))
                                 (cpj (char->integer chj)))
                            (call-with-values
                              (lambda () (char-byte-step chj rb))
                              (lambda (stepj badj?)
                                (let* ((must-join? (or prev-zwj?
                                                       (= cpj #x200d)
                                                       (and (>= cpj #x80)
                                                            (= (gm-unicode-char-width cpj) 0))))
                                       (stj (if must-join?
                                                run-st
                                                (style-at-byte (+ b0 rb) badj?))))
                                  (if (= stj run-st)
                                      (scan (+ j 1) (+ rb stepj) (= cpj #x200d))
                                      (let ((drawn (surface-draw-string!
                                                    surf col-x row-y text run-st
                                                    #:start i #:end j)))
                                        (loop j rb (+ col-x drawn))))))))))))))))))))

(define (resolve-inlay-face theme default-face default-bg seg)
  (let* ((inl (display-segment-meta seg))
         (ik (and (inlay? inl) (inlay-kind inl)))
         (raw (case ik
                ((error)   (theme-face theme 'error default-face))
                ((warning diagnostic) (theme-face theme 'warning default-face))
                ((info)    (theme-face theme 'info default-face))
                (else      (theme-capture-style theme "comment" default-face)))))
    (inherit-bg raw default-bg)))

(define (draw-editor-gutter! surf cx row-y gutter-w gutter-mode drow
                             cursor-buf-row line-num-face active-num-face)
  (when (> gutter-w 0)
    (let* ((rkind (display-row-kind drow))
           (buf-row (display-row-buffer-row drow))
           (active? (and (eq? rkind 'buffer-line) (= buf-row cursor-buf-row)))
           (st (if active? active-num-face line-num-face)))
      (surface-fill-rect! surf cx row-y gutter-w 1 32 st)
      (when (eq? rkind 'buffer-line)
        (let* ((num (if (and (eq? gutter-mode 'relative) (not active?))
                        (abs (- buf-row cursor-buf-row))
                        (+ buf-row 1)))
               (s (number->string num))
               (slen (string-length s))
               (num-w (max 1 (- gutter-w 1)))
               (pad (max 0 (- num-w slen))))
          (when (< pad gutter-w)
            (surface-draw-string! surf (+ cx pad) row-y s st #:max-cols (- gutter-w pad))))))))

(define (draw-display-row! surf text-x row-y text-w left-col drow
                           rope has-raw? theme default-face raw-badge-face
                           wrap-prefix-face fold-face block-face
                           hl-buf vp-min vp-span
                           sel-start sel-end on-cursor-line?
                           default-bg cursor-line-bg region-bg)
  ;; Fill full row background with cursor-line highlight when applicable.
  (when on-cursor-line?
    (surface-fill-rect! surf text-x row-y text-w 1 32 (style-with-bg default-face cursor-line-bg)))
  (let sloop ((segs (display-row-segments drow)))
    (unless (null? segs)
      (let* ((seg (car segs))
             (kind (display-segment-kind seg))
             (c0 (display-segment-display-start-col seg))
             (c1 (display-segment-display-end-col seg))
             (seg-x (+ text-x (- c0 left-col))))
        (when (and (> c1 left-col) (< (- c0 left-col) text-w))
          (cond
           ((eq? kind 'buffer)
            (draw-buffer-segment! surf row-y seg-x seg rope has-raw?
                                  hl-buf vp-min vp-span
                                  default-face raw-badge-face
                                  sel-start sel-end on-cursor-line?
                                  default-bg cursor-line-bg region-bg))
           ((eq? kind 'tab-spaces)
            (let* ((b0 (display-segment-buffer-start-byte seg))
                   (st (apply-bg-overlay default-face b0 sel-start sel-end
                                         on-cursor-line? default-bg cursor-line-bg region-bg)))
              (surface-draw-string! surf seg-x row-y (display-segment-text seg) st)))
           ((eq? kind 'wrap-prefix)
            (let ((st (if on-cursor-line?
                          (style-with-bg wrap-prefix-face cursor-line-bg)
                          wrap-prefix-face)))
              (surface-draw-string! surf seg-x row-y (display-segment-text seg) st)))
           ((eq? kind 'inlay)
            (let* ((base (resolve-inlay-face theme default-face default-bg seg))
                   (st (if on-cursor-line? (style-with-bg base cursor-line-bg) base)))
              (surface-draw-string! surf seg-x row-y (display-segment-text seg) st)))
           ((eq? kind 'fold-placeholder)
            (let* ((b0 (display-segment-buffer-start-byte seg))
                   (st (apply-bg-overlay fold-face b0 sel-start sel-end
                                         on-cursor-line? default-bg cursor-line-bg region-bg)))
              (surface-draw-string! surf seg-x row-y (display-segment-text seg) st)))
           ((eq? kind 'block)
            (surface-draw-string! surf seg-x row-y (display-segment-text seg) block-face))
           (else
            (surface-draw-string! surf seg-x row-y (display-segment-text seg) default-face)))))
      (sloop (cdr segs)))))

;;; ============================================================================
;;; 7. Per-Node State & Two-Tier Hybrid EditorSurface Composable Widget
;;; ============================================================================

(define-hot-record-type <editor-node-state>
  (%make-editor-node-state evs theme rev applied-rev focused-state
                           cached-dsnap cached-top-row cached-left-col
                           cached-gutter-w cached-text-w cached-gutter-mode
                           cached-vis-rows cached-comp-rows-ht
                           hl-buf hl-bsnap hl-query hl-theme hl-vp-min hl-vp-span
                           shifted-base-tree shifted-ver shifted-tree
                           drawn-surf drawn-epoch drawn-geom
                           drawn-theme drawn-dsnap drawn-bsnap drawn-pt-byte drawn-sel
                           measure-policy draw-fn)
  editor-node-state?
  (evs                 ens-evs)
  (theme               ens-theme               set-ens-theme!)
  (rev                 ens-rev                 set-ens-rev!)
  (applied-rev         ens-applied-rev         set-ens-applied-rev!)
  (focused-state       ens-focused-state)
  (cached-dsnap        ens-cached-dsnap        set-ens-cached-dsnap!)
  (cached-top-row      ens-cached-top-row      set-ens-cached-top-row!)
  (cached-left-col     ens-cached-left-col     set-ens-cached-left-col!)
  (cached-gutter-w     ens-cached-gutter-w     set-ens-cached-gutter-w!)
  (cached-text-w       ens-cached-text-w       set-ens-cached-text-w!)
  (cached-gutter-mode  ens-cached-gutter-mode  set-ens-cached-gutter-mode!)
  (cached-vis-rows     ens-cached-vis-rows     set-ens-cached-vis-rows!)
  (cached-comp-rows-ht ens-cached-comp-rows-ht)
  (hl-buf              ens-hl-buf              set-ens-hl-buf!)
  (hl-bsnap            ens-hl-bsnap            set-ens-hl-bsnap!)
  (hl-query            ens-hl-query            set-ens-hl-query!)
  (hl-theme            ens-hl-theme            set-ens-hl-theme!)
  (hl-vp-min           ens-hl-vp-min           set-ens-hl-vp-min!)
  (hl-vp-span          ens-hl-vp-span          set-ens-hl-vp-span!)
  (shifted-base-tree   ens-shifted-base-tree   set-ens-shifted-base-tree!)
  (shifted-ver         ens-shifted-ver         set-ens-shifted-ver!)
  (shifted-tree        ens-shifted-tree        set-ens-shifted-tree!)
  (drawn-surf          ens-drawn-surf          set-ens-drawn-surf!)
  (drawn-epoch         ens-drawn-epoch         set-ens-drawn-epoch!)
  (drawn-geom          ens-drawn-geom)
  (drawn-theme         ens-drawn-theme         set-ens-drawn-theme!)
  (drawn-dsnap         ens-drawn-dsnap         set-ens-drawn-dsnap!)
  (drawn-bsnap         ens-drawn-bsnap         set-ens-drawn-bsnap!)
  (drawn-pt-byte       ens-drawn-pt-byte       set-ens-drawn-pt-byte!)
  (drawn-sel           ens-drawn-sel           set-ens-drawn-sel!)
  (measure-policy      ens-measure-policy      set-ens-measure-policy!)
  (draw-fn             ens-draw-fn             set-ens-draw-fn!))

(define (ens-next-rev! ns)
  (let ((n (+ (ens-rev ns) 1)))
    (set-ens-rev! ns n)
    n))

(define (compute-gutter-width gutter-mode rope inner-w)
  (if (or (eq? gutter-mode 'none) (<= inner-w 1))
      0
      (let* ((lines (max 1 (rope-line-count rope)))
             (digits (max 2 (decimal-digits lines)))
             (want (+ digits 2)))
        (min (max 0 (- inner-w 1)) want))))

(define (row-composable-block evs drow)
  (and (eq? (display-row-kind drow) 'block-line)
       (let ((segs (display-row-segments drow)))
         (and (pair? segs)
              (let ((blk (display-segment-meta (car segs))))
                (and (block-decoration? blk)
                     (let ((entry (hashv-ref (evs-blocks-ht evs) (block-decoration-id blk))))
                       (and entry (cons blk (vector-ref entry 1))))))))))

(define (subcompose-visible-blocks! sc evs vis-rows comp-rows-ht gutter-w text-w)
  (hash-clear! comp-rows-ht)
  (when (and sc (> (hash-count (const #t) (evs-blocks-ht evs)) 0))
    (let lp ((rows vis-rows) (vy 0))
      (unless (null? rows)
        (let ((hit (row-composable-block evs (car rows))))
          (if (not hit)
              (lp (cdr rows) (+ vy 1))
              (let* ((blk (car hit))
                     (bid (block-decoration-id blk))
                     (comp-fn (cdr hit)))
                ;; Group consecutive visible 'block-line rows belonging to the same block-id.
                (let glp ((rest (cdr rows)) (span 1))
                  (let ((next-hit (and (pair? rest) (row-composable-block evs (car rest)))))
                    (if (and next-hit (= (block-decoration-id (car next-hit)) bid))
                        (glp (cdr rest) (+ span 1))
                        (begin
                          (do ((k 0 (+ k 1))) ((>= k span))
                            (hashv-set! comp-rows-ht (+ vy k) #t))
                          (let ((nodes (subcompose-slot! sc bid 'editor-block
                                                         (lambda () (comp-fn blk)))))
                            (when (pair? nodes)
                              (let ((ch (car nodes)))
                                (measure-layout-node! ch (tight-constraints text-w span))
                                (place-layout-node! ch gutter-w vy))))
                          (lp rest (+ vy span)))))))))))))

(define (make-editor-node-state evs init-theme)
  (let* ((focused-st (make-state #f))
         (comp-rows-ht (make-hash-table 16))
         (ns (%make-editor-node-state evs init-theme 0 -1 focused-st
                                      #f 0 0 0 1 'absolute '() comp-rows-ht
                                      (make-u64vector 4096 0) #f #f #f -1 -1
                                      #f -1 #f
                                      #f -1 (make-vector 9 #f)
                                      #f #f #f -1 #f
                                      #f #f)))
    ;; Phase 2 Measure policy (reads ONLY Layout-phase states!)
    (set-ens-measure-policy!
     ns
     (lambda (node constraints)
       (let* ((dsnap0 (state-ref (evs-layout-dsnap-state evs)))
              (scroll-row (state-ref (evs-scroll-row-state evs)))
              (scroll-col (state-ref (evs-scroll-col-state evs)))
              (cfg (state-ref (evs-layout-cfg-state evs)))
              (gutter-mode (vector-ref cfg 0))
              (wrap? (vector-ref cfg 1))
              (w (if (constraints-has-bounded-w? constraints)
                     (constraints-max-w constraints)
                     (max 1 (constraints-min-w constraints))))
              (h (if (constraints-has-bounded-h? constraints)
                     (constraints-max-h constraints)
                     (max 1 (constraints-min-h constraints))))
              (dmap (editor-view-display-map evs))
              (rope0 (buffer-snapshot-rope (display-snapshot-buffer-snapshot dsnap0)))
              (gutter-w (compute-gutter-width gutter-mode rope0 w))
              (text-w (max 1 (- w gutter-w)))
              (dsnap
               (if (and wrap? (not (equal? (display-map-wrap-width dmap) text-w)))
                   (begin
                     (display-map-set-wrap-width! dmap text-w
                                                  #:viewport (cons (max 0 scroll-row) (max 1 h)))
                     (display-map-snapshot dmap))
                   dsnap0))
              (total-rows (max 1 (display-snapshot-row-count dsnap)))
              (clamped-top (max 0 (min (- total-rows 1) scroll-row)))
              (eff-left (if wrap? 0 (max 0 scroll-col)))
              (vis-rows (if (> h 0)
                            (display-snapshot-rows dsnap clamped-top h)
                            '()))
              (sc (layout-node-subcompose-state node)))
         (display-map-end-frame! dmap)
         (set-evs-vp-rows! evs (max 1 h))
         (set-evs-text-cols! evs text-w)
         (set-evs-gutter-cols! evs gutter-w)
         (set-ens-cached-dsnap! ns dsnap)
         (set-ens-cached-top-row! ns clamped-top)
         (set-ens-cached-left-col! ns eff-left)
         (set-ens-cached-gutter-w! ns gutter-w)
         (set-ens-cached-text-w! ns text-w)
         (set-ens-cached-gutter-mode! ns gutter-mode)
         (set-ens-cached-vis-rows! ns vis-rows)
         ;; Tier-2: subcompose ONLY visible composable Stage-5 virtual blocks (INV-LAY3).
         (subcompose-visible-blocks! sc evs vis-rows comp-rows-ht gutter-w text-w)
         ;; Explicitly mark draw-dirty! because scrolling/editing keeps fixed (w, h).
         (layout-node-mark-draw-dirty! node)
         (pack-size w h))))

    ;; Phase 3 Draw callback (reads ONLY Draw-phase states!)
    (set-ens-draw-fn!
     ns
     (lambda (_node surf cx cy w h)
       ;; Always read Draw-phase reactive states so FrameObserver tracks them cleanly.
       (state-ref (evs-syntax-epoch-state evs))
       (let* ((point-anc (state-ref (evs-point-state evs)))
              (mark-anc (state-ref (evs-mark-state evs)))
              (focused? (state-ref focused-st))
              (cursor-vis? (state-ref (evs-cursor-vis-state evs)))
              (cursor-shape (state-ref (evs-cursor-shape-state evs)))
              (hl-line? (state-ref (evs-hl-line-state evs))))
         (when (and (> w 0) (> h 0))
           (let* ((theme (ens-theme ns))
                  (default-face (theme-face theme 'default))
                  (default-bg (style-bg default-face))
                  (cursor-line-bg (style-bg (theme-face theme 'cursor-line default-face)))
                  (region-bg (style-bg (theme-face theme 'region default-face)))
                  (line-num-face (inherit-bg (theme-face theme 'line-number default-face) default-bg))
                  (active-num-face (style-with-attrs
                                    (inherit-bg (theme-face theme 'border-focused line-num-face) default-bg)
                                    ATTR_BOLD))
                  (raw-badge-face (theme-face theme 'raw-byte-badge default-face))
                  (wrap-prefix-face line-num-face)
                  (fold-face (style-with-attrs
                              (inherit-bg (theme-face theme 'status-inactive default-face) default-bg)
                              ATTR_BOLD))
                  (block-face (inherit-bg (theme-face theme 'info default-face) default-bg))
                  (dsnap (or (ens-cached-dsnap ns)
                             (display-map-snapshot (editor-view-display-map evs))))
                  (dsnap-bsnap (display-snapshot-buffer-snapshot dsnap))
                  (live-bsnap (buffer-snapshot (editor-view-buffer evs)))
                  ;; Pick up latest async Tree-sitter syntax tree if rope version matches.
                  (bsnap (if (eq? (buffer-snapshot-rope live-bsnap)
                                  (buffer-snapshot-rope dsnap-bsnap))
                             live-bsnap
                             dsnap-bsnap))
                  (rope (buffer-snapshot-rope bsnap))
                  (has-raw? (rope-has-raw-bytes? rope))
                  (top-row (ens-cached-top-row ns))
                  (left-col (ens-cached-left-col ns))
                  (gutter-w (min w (ens-cached-gutter-w ns)))
                  (text-w (max 0 (- w gutter-w)))
                  (gutter-mode (ens-cached-gutter-mode ns))
                  (vis-rows (ens-cached-vis-rows ns))
                  (pt-byte (snapshot-resolve-anchor bsnap point-anc))
                  (pt-dpt (buffer-byte->display-point dsnap pt-byte))
                  (pt-drow (display-point-row pt-dpt))
                  (pt-dcol (display-point-col pt-dpt))
                  (pt-buf-row (call-with-values (lambda () (rope-byte->point rope pt-byte))
                                (lambda (r _c) r)))
                  (sel-pair (if (not mark-anc)
                                #f
                                (let ((mo (snapshot-resolve-anchor bsnap mark-anc)))
                                  (cond
                                   ((= pt-byte mo) #f)
                                   ((< pt-byte mo) (cons pt-byte mo))
                                   (else (cons mo pt-byte))))))
                  (sel-start (and sel-pair (car sel-pair)))
                  (sel-end   (and sel-pair (cdr sel-pair)))
                  (no-comp-blocks? (= (hash-count (const #t) comp-rows-ht) 0))
                  (dgeom (ens-drawn-geom ns))
                  (can-blit?
                   (and no-comp-blocks?
                        (eq? surf (ens-drawn-surf ns))
                        (surface-front-valid? surf)
                        (= (surface-commit-epoch surf) (ens-drawn-epoch ns))
                        (eq? theme (ens-drawn-theme ns))
                        (eq? dsnap (ens-drawn-dsnap ns))
                        (eq? bsnap (ens-drawn-bsnap ns))
                        (= pt-byte (ens-drawn-pt-byte ns))
                        (equal? sel-pair (ens-drawn-sel ns))
                        (= cx (vector-ref dgeom 0))
                        (= cy (vector-ref dgeom 1))
                        (= w  (vector-ref dgeom 2))
                        (= h  (vector-ref dgeom 3))
                        (= top-row (vector-ref dgeom 4))
                        (= left-col (vector-ref dgeom 5))
                        (= gutter-w (vector-ref dgeom 6))
                        (eq? gutter-mode (vector-ref dgeom 7))
                        (eq? hl-line? (vector-ref dgeom 8)))))
             (if can-blit?
                 (begin
                   (surface-blit-front-rect! surf cx cy w h)
                   (set-ens-drawn-epoch! ns (+ (surface-commit-epoch surf) 1)))
                 (begin
                   ;; Paint editor viewport canvas with active theme default face.
                   (surface-fill-rect! surf cx cy w h 32 default-face)
                   ;; One batched C11 Tree-sitter capture query across the visible byte range.
                   (call-with-values
                     (lambda () (prepare-viewport-highlights! ns evs bsnap theme default-face vis-rows))
                     (lambda (hl-buf vp-min vp-span)
                       (let ((text-x (+ cx gutter-w)))
                         (surface-with-clip!
                          surf cx cy w h
                          (lambda ()
                            (when (> gutter-w 0)
                              (let glp ((rows vis-rows) (vy 0))
                                (when (and (pair? rows) (< vy h))
                                  (draw-editor-gutter! surf cx (+ cy vy) gutter-w gutter-mode
                                                       (car rows) pt-buf-row
                                                       line-num-face active-num-face)
                                  (glp (cdr rows) (+ vy 1)))))
                            (when (> text-w 0)
                              (surface-with-clip!
                               surf text-x cy text-w h
                               (lambda ()
                                 (let rlp ((rows vis-rows) (vy 0))
                                   (when (and (pair? rows) (< vy h))
                                     (unless (hashv-ref comp-rows-ht vy)
                                       (let* ((drow (car rows))
                                              (on-cur? (and hl-line?
                                                            (not (eq? (display-row-kind drow) 'block-line))
                                                            (= (display-row-index drow) pt-drow))))
                                         (draw-display-row! surf text-x (+ cy vy) text-w left-col drow
                                                            rope has-raw? theme default-face raw-badge-face
                                                            wrap-prefix-face fold-face block-face
                                                            hl-buf vp-min vp-span
                                                            sel-start sel-end on-cur?
                                                            default-bg cursor-line-bg region-bg)))
                                     (rlp (cdr rows) (+ vy 1))))))))))))
                   (if no-comp-blocks?
                       (begin
                         (set-ens-drawn-surf! ns surf)
                         (set-ens-drawn-epoch! ns (+ (surface-commit-epoch surf) 1))
                         (vector-set! dgeom 0 cx)
                         (vector-set! dgeom 1 cy)
                         (vector-set! dgeom 2 w)
                         (vector-set! dgeom 3 h)
                         (vector-set! dgeom 4 top-row)
                         (vector-set! dgeom 5 left-col)
                         (vector-set! dgeom 6 gutter-w)
                         (vector-set! dgeom 7 gutter-mode)
                         (vector-set! dgeom 8 hl-line?)
                         (set-ens-drawn-theme! ns theme)
                         (set-ens-drawn-dsnap! ns dsnap)
                         (set-ens-drawn-bsnap! ns bsnap)
                         (set-ens-drawn-pt-byte! ns pt-byte)
                         (set-ens-drawn-sel! ns sel-pair))
                       (set-ens-drawn-epoch! ns -1))))
             ;; Hardware terminal cursor: owned ONLY by focused pane when cursor-visible?.
             (when (and focused? cursor-vis? (> text-w 0))
               (let ((vr (- pt-drow top-row))
                     (vc (- pt-dcol left-col)))
                 (when (and (>= vr 0) (< vr h) (>= vc 0) (< vc text-w))
                   (surface-set-cursor! surf (+ cy vr) (+ cx gutter-w vc)
                                        #:visible? #t #:shape cursor-shape)))))))))
    ns))

(define (update-editor-theme! node tok)
  (let ((rev (vector-ref tok 0))
        (ns  (vector-ref tok 1)))
    (unless (= rev (ens-applied-rev ns))
      (set-ens-theme! ns (vector-ref tok 2))
      (set-ens-applied-rev! ns rev)
      (layout-node-mark-draw-dirty! node))))

(define (update-editor-subcompose-pool! node cap)
  (let ((sc (layout-node-ensure-subcompose-state! node #:max-pool-per-type cap)))
    (subcompose-set-max-pool-per-type! sc cap)))

(define (update-editor-subcompose-locals! node locals-map)
  (let ((sc (layout-node-ensure-subcompose-state! node)))
    (subcompose-set-parent-locals! sc locals-map)))

(define (build-editor-modifier user-mod focus-id focusable? on-key-fn ns)
  (let* ((fmod (focus-target
                #:id focus-id
                #:enabled? focusable?
                #:on-focus-change
                (lambda (f?)
                  (call-with-mutable-snapshot
                   (lambda () (state-set! (ens-focused-state ns) f?))))))
         (base (if (or (not user-mod)
                       (and (modifier? user-mod) (modifier-empty? user-mod)))
                   (clip-to-bounds)
                   (modifier-then user-mod (clip-to-bounds))))
         (with-focus (modifier-then base fmod)))
    (if on-key-fn
        (modifier-then with-focus (on-key-event on-key-fn))
        with-focus)))

(define-once %make-editor-surface-node
  (lambda () (make-layout-node #:tag 'editor-surface)))

(define-composable (%editor-surface-impl evs mod focus-id focusable? on-key-fn pool-cap)
  (let* ((theme (current-composition-local %local-theme))
         (parent-locals (composer-capture-locals-snapshot (current-composer)))
         (ns (remember (evs) (make-editor-node-state evs theme)))
         (eff-mod (remember (mod focus-id focusable? on-key-fn ns)
                    (build-editor-modifier mod focus-id focusable? on-key-fn ns)))
         (theme-tok (remember (theme ns)
                      (vector (ens-next-rev! ns) ns theme))))
    (emit-node %make-editor-surface-node
               ((set-layout-node-modifier! eff-mod)
                (set-layout-node-measure-policy! (ens-measure-policy ns))
                (set-layout-node-draw-fn! (ens-draw-fn ns))
                (update-editor-theme! theme-tok)
                (update-editor-subcompose-pool! pool-cap)
                (update-editor-subcompose-locals! parent-locals)))))

(define* (EditorSurface view-state
                        #:key
                        (modifier %empty-modifier)
                        (focus-id #f)
                        (focusable? #t)
                        (on-key-event #f)
                        (pool-capacity 16))
  (assert-evs 'EditorSurface view-state)
  (assert-modifier-arg 'EditorSurface modifier)
  (unless (boolean? focusable?)
    (raise-assertion-error 'EditorSurface "focusable? must be boolean"))
  (when (and on-key-event (not (procedure? on-key-event)))
    (raise-assertion-error 'EditorSurface "on-key-event must be #f or procedure"))
  (assert-nonneg-int 'EditorSurface "pool-capacity" pool-capacity)
  (%editor-surface-impl (current-composer)
                        view-state modifier focus-id focusable? on-key-event pool-capacity 0))
