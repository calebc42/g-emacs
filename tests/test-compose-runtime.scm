;;; guixmacs --- SRFI-64 unit, zero-alloc, ddmin fuzz & hot-reload suite for Compose Runtime (M2B)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-1)
             (srfi srfi-4)
             (srfi srfi-64)
             (ice-9 atomic)
             (ice-9 control)
             (ice-9 exceptions)
             (ice-9 format)
             (system base compile)
             (system vm program)
             (guixmacs result)
             (guixmacs util)
             (guixmacs contracts)
             (guixmacs sumtree)
             (guixmacs image)
             (guixmacs compose snapshot)
             (guixmacs compose slot-table)
             (guixmacs compose changelist)
             (guixmacs compose runtime)
             (guixmacs compose macros))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-compose-runtime.scm"))
                "/test-support.scm"))

(define (compiled-compose-proc? proc suffix)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file)
                     (string-suffix? suffix file)))))))

(define %compose-compiled?
  (and (compiled-compose-proc? reader-start-group! "slot-table.scm")
       (compiled-compose-proc? composer-skip-current-group! "runtime.scm")))

(define (set-prop! key)
  (lambda (node val)
    (set-tree-node-prop! node key val)))

(test-begin "guixmacs-compose-runtime")

;;; ============================================================================
;;; Group 1: SlotTable Dual-Gap, Node-Count Propagation, GC Scrubbing & Anchors
;;; ============================================================================

(test-group "slot-table-dual-gap-and-anchors"
  (let ((tbl (make-slot-table #:initial-groups 4 #:initial-slots 8)))
    (test-assert "fresh table is empty" (slot-table-empty? tbl))
    (test-equal "fresh group count is 0" 0 (slot-table-group-count tbl))
    (test-equal "fresh slot count is 0" 0 (slot-table-slot-count tbl))
    (test-assert "empty table invariants hold" (slot-table-check-invariants! tbl))

    ;; Build nested tree: root -> [node-A(n1, n2), non-node-B(node-C, node-D), node-E]
    (call-with-slot-writer
     tbl
     (lambda (w)
       (writer-start-group! w %root-group-key #:aux 'root-aux)
       (writer-append-slot! w 'root-s0)
       ;; Child 0: node-A with 2 internal child nodes (effective contribution to root = 1!)
       (writer-start-node-group! w 'node-A #:object-key 'key-A)
       (writer-append-slot! w 'a-prop)
       (writer-start-node-group! w 'node-A1)
       (writer-end-group! w)
       (writer-start-node-group! w 'node-A2)
       (writer-end-group! w)
       (writer-end-group! w)
       ;; Child 1: transparent non-node group with 2 child nodes (effective contribution = 2!)
       (writer-start-group! w 1001 #:object-key 'key-B #:aux 'aux-B)
       (writer-append-slot! w 'b-s0)
       (writer-append-slot! w 'b-s1)
       (writer-start-node-group! w 'node-C)
       (writer-end-group! w)
       (writer-start-node-group! w 'node-D)
       (writer-end-group! w)
       (writer-end-group! w)
       ;; Child 2: leaf node-E (effective contribution = 1!)
       (writer-start-node-group! w 'node-E #:object-key 'key-E)
       (writer-end-group! w)
       (writer-end-group! w)))
    (test-assert "nested table invariants hold" (slot-table-check-invariants! tbl))
    (test-equal "total groups = 8" 8 (slot-table-group-count tbl))
    (test-equal "root effective node count = 1 + 2 + 1 = 4"
                4 (slot-table-group-effective-node-count tbl 0))
    (test-equal "node-A raw child nodes = 2, effective = 1"
                '(2 1)
                (list (slot-table-group-raw-node-count tbl 1)
                      (slot-table-group-effective-node-count tbl 1)))
    (test-equal "non-node-B effective node count = 2"
                2 (slot-table-group-effective-node-count tbl 4))

    ;; Anchors: eq? deduplication & O(1) stability across move, insert, and remove!
    (let ((anc-root (slot-table-anchor tbl 0))
          (anc-a    (slot-table-anchor tbl 1))
          (anc-a2   (slot-table-anchor tbl 3))
          (anc-b    (slot-table-anchor tbl 4))
          (anc-d    (slot-table-anchor tbl 6))
          (anc-e    (slot-table-anchor tbl 7)))
      (test-assert "anchor eq? deduplication" (eq? anc-b (slot-table-anchor tbl 4)))
      (test-equal "initial anchor indices"
                  '(0 1 3 4 6 7)
                  (map (lambda (a) (slot-anchor->group-index tbl a))
                       (list anc-root anc-a anc-a2 anc-b anc-d anc-e)))

      ;; Move child E (index 7) before child A (index 1)!
      (call-with-slot-writer
       tbl
       (lambda (w)
         (writer-move-group! w 0 7 1)))
      (test-assert "invariants hold after move-group! backward" (slot-table-check-invariants! tbl))
      (test-equal "anchors tracked move E before A"
                  '(0 1 2 4 5 7)
                  (map (lambda (a) (slot-anchor->group-index tbl a))
                       (list anc-root anc-e anc-a anc-a2 anc-b anc-d)))
      (test-equal "moved E still holds node-E and key-E"
                  '(node-E key-E)
                  (list (slot-table-group-node tbl (slot-anchor->group-index tbl anc-e))
                        (slot-table-group-object-key tbl (slot-anchor->group-index tbl anc-e))))

      ;; Move child A (now index 2, size 3) to end of root (index 8)!
      (call-with-slot-writer
       tbl
       (lambda (w)
         (writer-move-group! w 0 (slot-anchor->group-index tbl anc-a) 8)))
      (test-assert "invariants hold after move-group! forward" (slot-table-check-invariants! tbl))
      (test-equal "anchors tracked move A to end"
                  '(0 1 2 4 5 7)
                  (map (lambda (a) (slot-anchor->group-index tbl a))
                       (list anc-root anc-e anc-b anc-d anc-a anc-a2)))
      (test-equal "B's aux and user slots survived two moves intact"
                  '(aux-B b-s0 b-s1)
                  (let ((gb (slot-anchor->group-index tbl anc-b)))
                    (list (slot-table-group-aux tbl gb)
                          (slot-table-group-user-slot-at tbl gb 0)
                          (slot-table-group-user-slot-at tbl gb 1))))

      ;; Splice fresh subtree from second SlotTable before B, carrying a reparented anchor!
      (let ((src (make-slot-table))
            (anc-ins #f))
        (call-with-slot-writer
         src
         (lambda (sw)
           (writer-start-node-group! sw 'node-X #:key 777)
           (writer-append-slot! sw 'x-payload)
           (writer-end-group! sw)))
        (set! anc-ins (slot-table-anchor src 0))
        (call-with-slot-writer
         tbl
         (lambda (w)
           (writer-insert-from-table! w 0 (slot-anchor->group-index tbl anc-b) src 0)))
        (test-assert "invariants hold after writer-insert-from-table!"
                     (slot-table-check-invariants! tbl))
        (test-assert "reparented anchor from insert-table is valid on live table"
                     (slot-anchor-valid? tbl anc-ins))
        (test-equal "root effective node count updated to 5"
                    5 (slot-table-group-effective-node-count tbl 0))
        (test-equal "reparented anchor resolves to node-X"
                    'node-X (slot-table-group-node tbl (slot-anchor->group-index tbl anc-ins)))

        ;; Remove B (size 3) and verify B & D anchors become invalid while remaining anchors shift!
        (call-with-slot-writer
         tbl
         (lambda (w)
           (writer-remove-group! w (slot-anchor->group-index tbl anc-b))))
        (test-assert "invariants hold after writer-remove-group!"
                     (slot-table-check-invariants! tbl))
        (test-equal "removed anchors B and D are invalidated"
                    '(#f #f)
                    (list (slot-anchor-valid? tbl anc-b)
                          (slot-anchor-valid? tbl anc-d)))
        (test-equal "root effective node count dropped back to 3"
                    3 (slot-table-group-effective-node-count tbl 0))
        (test-equal "surviving anchor A2 still points to node-A2"
                    'node-A2 (slot-table-group-node tbl (slot-anchor->group-index tbl anc-a2))))))

  ;; GC dead-reference scrubbing in slot gap via make-guardian
  (let ((g (make-guardian))
        (tbl (make-slot-table)))
    (let ((big (make-vector 256 'dead-slot-obj)))
      (g big)
      (call-with-slot-writer
       tbl
       (lambda (w)
         (writer-start-group! w %root-group-key)
         (writer-start-group! w 42)
         (writer-append-slot! w big)
         (writer-end-group! w)
         (writer-end-group! w))))
    (call-with-slot-writer tbl (lambda (w) (writer-remove-group! w 1)))
    (test-assert "invariants hold after scrubbing removed payload" (slot-table-check-invariants! tbl))
    (let ((collected? #f))
      (do ((k 0 (+ k 1))) ((or collected? (>= k 8)))
        (gc)
        (when (g) (set! collected? #t)))
      (test-assert "removed slot payload was scrubbed to %slot-empty and GC-reclaimed" collected?)))

  ;; Reader/writer lock exclusivity & exception cleanup
  (let ((tbl (make-slot-table)))
    (call-with-slot-reader
     tbl
     (lambda (_r)
       (test-equal "active readers == 1" 1 (slot-table-active-readers tbl))
       (test-assert "opening writer while reader active raises assertion"
                    (raises-assertion? (lambda () (open-slot-writer tbl))))))
    (test-equal "reader closed cleanly" 0 (slot-table-active-readers tbl))
    (call-with-slot-writer
     tbl
     (lambda (_w)
       (test-assert "writer active flag #t" (slot-table-has-writer? tbl))
       (test-assert "opening reader while writer active raises assertion"
                    (raises-assertion? (lambda () (open-slot-reader tbl))))
       (test-assert "opening second writer raises assertion"
                    (raises-assertion? (lambda () (open-slot-writer tbl))))))
    (test-equal "writer closed cleanly" #f (slot-table-has-writer? tbl))
    (false-if-exception
     (call-with-slot-writer tbl (lambda (_w) (error "writer boom"))))
    (test-equal "writer lock released after exception" #f (slot-table-has-writer? tbl))))

;;; ============================================================================
;;; Group 2: ChangeList Coalescing, Buffer Recycling & %applier-contract
;;; ============================================================================

(test-group "changelist-and-applier-contract"
  (test-assert "%tree-applier satisfies %applier-contract"
               (implements? %tree-applier %applier-contract))
  (test-assert "make-implementation rejects missing operations"
               (raises-assertion?
                (lambda ()
                  (make-implementation 'bad-applier %applier-contract
                                       (list (cons 'current-node (lambda (s) s)))))))
  (test-assert "make-implementation rejects wrong arity"
               (raises-assertion?
                (lambda ()
                  (make-implementation 'bad-arity %applier-contract
                                       (list (cons 'current-node (lambda () #f))
                                             (cons 'down! (lambda (s n) n))
                                             (cons 'up! (lambda (s) s))
                                             (cons 'insert-top-down! (lambda (s i n) n))
                                             (cons 'insert-bottom-up! (lambda (s i n) n))
                                             (cons 'remove! (lambda (s i c) #t))
                                             (cons 'move! (lambda (s f t c) #t))
                                             (cons 'clear! (lambda (s) #t))
                                             (cons 'on-begin-changes! (lambda (s) #t))
                                             (cons 'on-end-changes! (lambda (s) #t)))))))

  ;; OP_UPS coalescing & buffer recycling
  (let ((cl (make-change-list #:initial-cap 4)))
    (test-assert "fresh change-list is empty" (change-list-empty? cl))
    (emit-ups! cl 1)
    (emit-ups! cl 2)
    (emit-ups! cl 3)
    (test-equal "consecutive OP_UPS coalesced into 1 op" 1 (change-list-op-count cl))
    (test-equal "coalesced OP_UPS count == 6" '((ups 6 0 0)) (change-list->ops-summary cl))
    (emit-side-effect! cl (lambda () 'ok))
    (emit-ups! cl 2)
    (test-equal "non-adjacent OP_UPS kept separate" 3 (change-list-op-count cl))
    (change-list-clear! cl)
    (test-assert "cleared change-list is empty" (change-list-empty? cl))
    (test-equal "cleared summary is ()" '() (change-list->ops-summary cl)))

  ;; Symmetric move! boundary permutations on %tree-applier
  (let* ((st (make-tree-applier-state))
         (ins (contract-ref %tree-applier 'insert-bottom-up!))
         (mv  (contract-ref %tree-applier 'move!))
         (rm  (contract-ref %tree-applier 'remove!))
         (tags (lambda () (map tree-node-tag (tree-node-children (tree-applier-root st))))))
    (for-each (lambda (t i) (ins st i (make-tree-node t))) '(a b c d) '(0 1 2 3))
    (test-equal "initial children" '(a b c d) (tags))
    (mv st 0 3 1)
    (test-equal "move 0 -> 3 (count 1)" '(b c d a) (tags))
    (mv st 3 0 1)
    (test-equal "move 3 -> 0 (count 1)" '(a b c d) (tags))
    (mv st 1 2 2)
    (test-equal "move [1,3) -> 2 (count 2)" '(a d b c) (tags))
    (mv st 1 1 2)
    (test-equal "identity move 1 -> 1 is no-op" '(a d b c) (tags))
    (test-assert "out-of-bounds move raises assertion"
                 (raises-assertion? (lambda () (mv st 0 3 2))))
    (rm st 1 2)
    (test-equal "remove [1,3)" '(a c) (tags))))

;;; ============================================================================
;;; Group 3: define-composable $changed Bitmask (0/1/30/32 params) & Targeted Recompose
;;; ============================================================================

(define-composable (zero-param-widget)
  (emit-node (lambda () (make-tree-node 'zero)) ()))

(define-composable (thirty-param-widget
                    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
                    p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
                    p20 p21 p22 p23 p24 p25 p26 p27 p28 p29)
  (let ((sum (+ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
                p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
                p20 p21 p22 p23 p24 p25 p26 p27 p28 p29)))
    (emit-node (lambda () (make-tree-node 'p30))
               (((set-prop! 'sum) sum)))))

(define-composable (thirty-two-param-widget
                    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
                    p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
                    p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31)
  (let ((sum (+ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
                p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
                p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31)))
    (emit-node (lambda () (make-tree-node 'p32))
               (((set-prop! 'sum) sum)))))

(test-group "define-composable-bitmask-and-targeted-recomposition"
  ;; 0, 30 (61-bit boundary), and 32 (>30 fallback) parameter composables
  (let* ((last-val (make-state 1))
         (comp (make-composition)))
    (composition-set-content!
     comp
     (lambda ()
       (call-composable zero-param-widget)
       (let ((lv (state-ref last-val)))
         (thirty-param-widget 1 1 1 1 1 1 1 1 1 1
                              1 1 1 1 1 1 1 1 1 1
                              1 1 1 1 1 1 1 1 1 lv)
         (thirty-two-param-widget 1 1 1 1 1 1 1 1 1 1
                                  1 1 1 1 1 1 1 1 1 1
                                  1 1 1 1 1 1 1 1 1 1 1 lv))))
    (test-equal "initial 0/30/32-param sums"
                '(root () ((zero () ()) (p30 ((sum . 30)) ()) (p32 ((sum . 32)) ())))
                (tree-node->sexp (composition-root comp)))
    (call-with-mutable-snapshot (lambda () (state-set! last-val 10)))
    (test-assert "recompose updated 30th & 32nd params" (composition-recompose! comp))
    (test-equal "updated 0/30/32-param sums"
                '(root () ((zero () ()) (p30 ((sum . 39)) ()) (p32 ((sum . 41)) ())))
                (tree-node->sexp (composition-root comp)))
    (test-assert "invariants hold" (slot-table-check-invariants! (composition-slot-table comp)))
    (composition-dispose! comp))

  ;; Targeted leaf MVCC <state-object> & coalescing <derived-state> recomposition
  ;; plus multi-sibling node-count delta in the same frame!
  (let* ((leaf-state (make-state 0))
         (scroll-state (make-state 1))
         (has-scroll? (derived-state-of (lambda () (> (state-ref scroll-state) 0))))
         (left-extra? (make-state #f))
         (right-label (make-state 'R1))
         (parent-runs 0)
         (sib-runs 0)
         (leaf-runs 0)
         (derived-leaf-runs 0)
         (comp (make-composition)))
    (define-composable (static-sibling title)
      (set! sib-runs (+ sib-runs 1))
      (emit-node (lambda () (make-tree-node 'sib)) (((set-prop! 'title) title))))
    (define-composable (reactive-leaf)
      (set! leaf-runs (+ leaf-runs 1))
      (emit-node (lambda () (make-tree-node 'leaf))
                 (((set-prop! 'v) (state-ref leaf-state)))))
    (define-composable (derived-leaf)
      (set! derived-leaf-runs (+ derived-leaf-runs 1))
      (emit-node (lambda () (make-tree-node 'dleaf))
                 (((set-prop! 'on) (state-ref has-scroll?)))))
    (define-composable (left-multi)
      (emit-node (lambda () (make-tree-node 'L1)) ())
      (composable-if (state-ref left-extra?)
        (emit-node (lambda () (make-tree-node 'L2)) ())))
    (define-composable (right-multi)
      (emit-node (lambda () (make-tree-node 'R))
                 (((set-prop! 'lbl) (state-ref right-label)))))
    (define-composable (parent-shell)
      (set! parent-runs (+ parent-runs 1))
      (emit-node (lambda () (make-tree-node 'shell)) ()
        (call-composable static-sibling 'fixed)
        (reactive-leaf)
        (derived-leaf)
        (left-multi)
        (right-multi)))
    (composition-set-content! comp (lambda () (parent-shell)))
    (test-equal "initial counts all 1" '(1 1 1 1)
                (list parent-runs sib-runs leaf-runs derived-leaf-runs))
    ;; Mutate leaf-state: ONLY reactive-leaf must recompose!
    (call-with-mutable-snapshot (lambda () (state-set! leaf-state 42)))
    (test-assert "leaf recompose ran" (composition-recompose! comp))
    (test-equal "only reactive-leaf recomposed (parent & siblings skipped completely)"
                '(1 1 2 1)
                (list parent-runs sib-runs leaf-runs derived-leaf-runs))
    ;; Mutate scroll-state 1 -> 50 (derived has-scroll? stays #t -> 0 recomposes!)
    (call-with-mutable-snapshot (lambda () (state-set! scroll-state 50)))
    (test-equal "coalesced derived-state triggers 0 recomposes" #f (composition-recompose! comp))
    (test-equal "derived-leaf still ran only once" 1 derived-leaf-runs)
    ;; Mutate BOTH left-multi (grows 1 -> 2 nodes) AND right-multi in the SAME atomic snapshot!
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! left-extra? #t)
       (state-set! right-label 'R2)))
    (test-assert "simultaneous sibling node-count growth + update succeeded"
                 (composition-recompose! comp))
    (test-equal "rendered tree reflects exact sibling order & props"
                '(root ()
                   ((shell ()
                      ((sib ((title . fixed)) ())
                       (leaf ((v . 42)) ())
                       (dleaf ((on . #t)) ())
                       (L1 () ())
                       (L2 () ())
                       (R ((lbl . R2)) ())))))
                (tree-node->sexp (composition-root comp)))
    (test-assert "parent still ran only once across all leaf updates" (= parent-runs 1))
    (test-assert "slot-table invariants intact"
                 (slot-table-check-invariants! (composition-slot-table comp)))
    (composition-dispose! comp)))

;;; ============================================================================
;;; Group 4: Compiled 100,000-Frame Zero-Allocation Skip Gate (INV-CMP4)
;;; ============================================================================

(test-group "compiled-zero-allocation-skip-gate"
  ;; Compile a real multi-level define-composable subtree + skip loop at -O2!
  (let* ((compiled-harness
          (compile
           '(let ()
              (define-composable (bench-deep-leaf tag val)
                (emit-node (lambda () (make-tree-node tag))
                           (((lambda (n v) (set-tree-node-prop! n 'val v)) val))))
              (define-composable (bench-static-subtree a b c)
                (emit-node (lambda () (make-tree-node 'box)) ()
                  (call-composable bench-deep-leaf 'a a)
                  (call-composable bench-deep-leaf 'b b)
                  (call-composable bench-deep-leaf 'c c)))
              (define (measure-clean-frames comp warmup n)
                (define (run-loop count)
                  (let lp ((i 0))
                    (when (< i count)
                      (composition-recompose! comp)
                      (lp (+ i 1)))))
                (when (> warmup 0) (run-loop warmup))
                (define (m count)
                  (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                         (_  (run-loop count))
                         (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                    (- x1 x0)))
                (let* ((s1 (m 1)) (l1 (m n))
                       (s2 (m 1)) (l2 (m n))
                       (s3 (m 1)) (l3 (m n)))
                  (min (abs (- l1 s1)) (abs (- l2 s2)) (abs (- l3 s3)))))
              (define (measure-subtree-skips comp group-idx a b c warmup n)
                (call-with-composer-skip-benchmark
                 comp group-idx
                 (lambda (composer reset-fn)
                   (define (run-loop count)
                     (let lp ((i 0))
                       (when (< i count)
                         (reset-fn)
                         (bench-static-subtree composer a b c 0)
                         (lp (+ i 1)))))
                   (when (> warmup 0) (run-loop warmup))
                   (define (m count)
                     (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                            (_  (run-loop count))
                            (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                       (- x1 x0)))
                   (let* ((s1 (m 1)) (l1 (m n))
                          (s2 (m 1)) (l2 (m n))
                          (s3 (m 1)) (l3 (m n)))
                     (cons (composer-skip-count composer)
                           (min (abs (- l1 s1)) (abs (- l2 s2)) (abs (- l3 s3))))))))
              (list bench-static-subtree measure-clean-frames measure-subtree-skips))
           #:env (current-module)
           #:to 'value
           #:optimization-level 2))
         (bench-static-subtree (car compiled-harness))
         (measure-clean-frames (cadr compiled-harness))
         (measure-subtree-skips (caddr compiled-harness))
         (comp (make-composition)))
    (composition-set-content!
     comp
     (lambda ()
       (bench-static-subtree 'alpha 42 #t)))
    (test-equal "benchmark subtree mounted cleanly"
                '(root ()
                   ((box ()
                      ((a ((val . alpha)) ())
                       (b ((val . 42)) ())
                       (c ((val . #t)) ())))))
                (tree-node->sexp (composition-root comp)))
    (if %compose-compiled?
        (let ((clean-bytes (measure-clean-frames comp 5000 100000))
              (skip-res    (measure-subtree-skips comp 1 'alpha 42 #t 5000 100000)))
          (test-equal "Gate 4A: 100k clean composition-recompose! frames allocate 0 bytes"
                      0 clean-bytes)
          (test-assert "Gate 4B: 3x100k compiled subtree skips counted >= 300000"
                       (>= (car skip-res) 300000))
          (test-equal "Gate 4B: 100k compiled define-composable skips allocate 0 bytes"
                      0 (cdr skip-res)))
        (let ((clean-bytes (measure-clean-frames comp 0 500))
              (skip-res    (measure-subtree-skips comp 1 'alpha 42 #t 0 500)))
          (test-assert "interpreted skip smoke ran" (>= (car skip-res) 1500))
          (test-equal "zero-alloc gate skipped under interpreted tree-eval"
                      #f %compose-compiled?)))
    (composition-dispose! comp)))

;;; ============================================================================
;;; Group 5: Phase-1 Interruptibility & Rollback (Exception & M0.5 :cancel Prompt)
;;; ============================================================================

(test-group "phase1-interruptibility-and-rollback"
  (let* ((mode (make-state 'ok-1))
         (fault-mode #f)
         (events '())
         (comp (make-composition)))
    (define (log! ev) (set! events (cons ev events)))
    (define-composable (faulty-tree)
      (let ((m (state-ref mode)))
        (emit-node (lambda () (make-tree-node 'wrap)) (((set-prop! 'mode) m))
          (composable-if (eq? m 'ok-1)
            (emit-node (lambda () (make-tree-node 'v1)) ())
            (begin
              (remember
               (make-remember-observer
                #:on-remembered! (lambda () (log! 'rem-A))
                #:on-forgotten!  (lambda () (log! 'fgt-A))
                #:on-abandoned!  (lambda () (log! 'abn-A))))
              (remember
               (make-remember-observer
                #:on-remembered! (lambda () (log! 'rem-B))
                #:on-forgotten!  (lambda () (log! 'fgt-B))
                #:on-abandoned!  (lambda () (log! 'abn-B))))
              (side-effect (log! 'side-v2))
              (emit-node (lambda () (make-tree-node 'v2-partial)) ())
              (cond
               ((eq? fault-mode 'throw)
                (error "phase1 boom"))
               ((eq? fault-mode 'cancel)
                (let ((cbox (%eval-cleanup-box)))
                  (when cbox
                    (for-each (lambda (fn) (fn)) (atomic-box-swap! cbox '()))))
                (abort-to-prompt (car fault-tag-box) 'cancelled)))
              (emit-node (lambda () (make-tree-node 'v2-final)) ()))))))
    (define fault-tag-box (list (make-prompt-tag 'compose-cancel)))
    (composition-set-content! comp (lambda () (faulty-tree)))
    (let ((before-sexp (tree-node->sexp (composition-root comp)))
          (before-summary (slot-table-summary-tree (composition-slot-table comp))))
      ;; 1. Exception mid-Phase-1
      (set! fault-mode 'throw)
      (call-with-mutable-snapshot (lambda () (state-set! mode 'ok-2)))
      (let ((threw? #f))
        (with-exception-handler
          (lambda (_ex) (set! threw? #t))
          (lambda () (composition-recompose! comp))
          #:unwind? #t)
        (test-assert "Phase-1 exception propagated" threw?))
      (test-equal "Phase-1 exception fired on-abandoned! in reverse LIFO order & suppressed SideEffect"
                  '(abn-B abn-A) (reverse events))
      (test-equal "Phase-1 exception left Applier tree bit-for-bit unchanged"
                  before-sexp (tree-node->sexp (composition-root comp)))
      (test-equal "Phase-1 exception left SlotTable bit-for-bit unchanged"
                  before-summary (slot-table-summary-tree (composition-slot-table comp)))
      (test-assert "SlotTable invariants intact after exception"
                   (slot-table-check-invariants! (composition-slot-table comp)))
      (test-assert "dirty scope stayed pending after exception"
                   (composition-has-pending-work? comp))

      ;; 2. M0.5 :cancel prompt abort mid-Phase-1
      (set! events '())
      (set! fault-mode 'cancel)
      (let ((cbox (make-atomic-box '())))
        (parameterize ((%eval-cleanup-box cbox))
          (call-with-prompt (car fault-tag-box)
            (lambda () (composition-recompose! comp))
            (lambda (_k val) val))))
      (test-equal "Phase-1 :cancel abort fired on-abandoned! LIFO & suppressed SideEffect"
                  '(abn-B abn-A) (reverse events))
      (test-equal "Phase-1 :cancel left Applier tree bit-for-bit unchanged"
                  before-sexp (tree-node->sexp (composition-root comp)))
      (test-equal "Phase-1 :cancel left SlotTable bit-for-bit unchanged"
                  before-summary (slot-table-summary-tree (composition-slot-table comp)))
      (test-assert "SlotTable invariants intact after :cancel"
                   (slot-table-check-invariants! (composition-slot-table comp)))
      (test-assert "dirty scope stayed pending after :cancel"
                   (composition-has-pending-work? comp))

      ;; 3. Clear fault -> next composition-recompose! recovers cleanly!
      (set! events '())
      (set! fault-mode #f)
      (test-assert "recovery recompose succeeded" (composition-recompose! comp))
      (test-equal "recovery fired on-remembered! FIFO then SideEffect FIFO"
                  '(rem-A rem-B side-v2) (reverse events))
      (test-equal "recovery committed new tree"
                  '(root () ((wrap ((mode . ok-2)) ((v2-partial () ()) (v2-final () ())))))
                  (tree-node->sexp (composition-root comp)))
      (test-assert "SlotTable invariants intact after recovery"
                   (slot-table-check-invariants! (composition-slot-table comp))))
    (composition-dispose! comp)))

;;; ============================================================================
;;; Group 6: Remember Lifecycle, DisposableEffect, LaunchedEffect & CompositionLocal
;;; ============================================================================

(test-group "remember-lifecycle-launched-effect-and-composition-local"
  ;; 6A. Exact ordering: on-forgotten! (LIFO) -> on-remembered! (FIFO) -> SideEffect (FIFO)
  ;;     + DisposableEffect key-change & unmount cleanup
  (let* ((k (make-state 'k1))
         (events '())
         (comp (make-composition)))
    (define (log! ev) (set! events (cons ev events)))
    (define-composable (lifecycle-demo)
      (let ((cur (state-ref k)))
        (remember (cur)
          (make-remember-observer
           #:on-remembered! (lambda () (log! (list 'rem1 cur)))
           #:on-forgotten!  (lambda () (log! (list 'fgt1 cur)))))
        (remember (cur)
          (make-remember-observer
           #:on-remembered! (lambda () (log! (list 'rem2 cur)))
           #:on-forgotten!  (lambda () (log! (list 'fgt2 cur)))))
        (disposable-effect (cur)
          (log! (list 'disp-enter cur))
          (lambda () (log! (list 'disp-exit cur))))
        (side-effect (log! (list 'side1 cur)))
        (side-effect (log! (list 'side2 cur)))
        (emit-node (lambda () (make-tree-node 'lc)) (((set-prop! 'k) cur)))))
    (composition-set-content! comp (lambda () (lifecycle-demo)))
    (test-equal "initial mount lifecycle order"
                '((rem1 k1) (rem2 k1) (disp-enter k1) (side1 k1) (side2 k1))
                (reverse events))
    (set! events '())
    (call-with-mutable-snapshot (lambda () (state-set! k 'k2)))
    (composition-recompose! comp)
    (test-equal "key change order: forgotten LIFO -> remembered FIFO -> side-effect FIFO"
                '((disp-exit k1) (fgt2 k1) (fgt1 k1)
                  (rem1 k2) (rem2 k2) (disp-enter k2)
                  (side1 k2) (side2 k2))
                (reverse events))
    (set! events '())
    (composition-dispose! comp)
    (test-equal "dispose fires forgotten LIFO"
                '((disp-exit k2) (fgt2 k2) (fgt1 k2))
                (reverse events)))

  ;; 6B. Cooperative LaunchedEffect under run-deterministic-fibers (key change & dispose cancel)
  (call-with-seed-iterations
   "compose-launched-effect"
   (lambda (seed _iter)
     (let ((res
            (run-deterministic-fibers
             seed
             (lambda (progress!)
               (let* ((fibers-mod (resolve-interface '(fibers)))
                      (ops-mod (resolve-interface '(fibers operations)))
                      (ch-mod (resolve-interface '(fibers channels)))
                      (perform-op (module-ref ops-mod 'perform-operation))
                      (make-channel (module-ref ch-mod 'make-channel))
                      (put-message (module-ref ch-mod 'put-message))
                      (get-message (module-ref ch-mod 'get-message))
                      (started-ch (make-channel))
                      (cancelled-ch (make-channel))
                      (ekey (make-state 'run-1))
                      (comp (make-composition)))
                 (define-composable (effect-host)
                   (let ((k (state-ref ekey)))
                     (launched-effect (k)
                       (lambda (tok)
                         (put-message started-ch k)
                         (progress!)
                         (perform-op (effect-cancel-operation tok))
                         (put-message cancelled-ch k)))
                     (emit-node (lambda () (make-tree-node 'host)) (((set-prop! 'k) k)))))
                 (composition-set-content! comp (lambda () (effect-host)))
                 (let ((s1 (get-message started-ch)))
                   (progress!)
                   ;; Change key -> cancels run-1 and starts run-2!
                   (call-with-mutable-snapshot (lambda () (state-set! ekey 'run-2)))
                   (composition-recompose! comp)
                   (let ((c1 (get-message cancelled-ch))
                         (s2 (get-message started-ch)))
                     (progress!)
                     ;; Dispose composition -> cancels run-2!
                     (composition-dispose! comp)
                     (let ((c2 (get-message cancelled-ch)))
                       (list s1 c1 s2 c2)))))))))
       (test-equal "LaunchedEffect started, cancelled on key change, restarted, cancelled on dispose"
                   '(run-1 run-1 run-2 run-2) res))))

  ;; 6C. Dynamic vs Static CompositionLocal (skipping intermediate shell + T1 sumtree-base=2)
  (for-each
   (lambda (tree-base)
     (call-with-test-sumtree-base
      tree-base
      (lambda ()
        (let* ((dyn-theme (make-composition-local (lambda () 'default-dyn) #:name 'dyn-theme))
               (stat-font (make-static-composition-local (lambda () 'mono-12) #:name 'stat-font))
               (extra-locs (map (lambda (i)
                                  (make-composition-local (lambda () i) #:name 'extra))
                                (iota 8)))
               (theme-state (make-state 'dark))
               (font-state (make-state 'mono-14))
               (shell-runs 0)
               (leaf-runs 0)
               (comp (make-composition)))
          (define-composable (theme-leaf)
            (set! leaf-runs (+ leaf-runs 1))
            (emit-node (lambda () (make-tree-node 'tleaf))
                       (((set-prop! 'theme) (current-composition-local dyn-theme))
                        ((set-prop! 'font)  (current-composition-local stat-font)))))
          (define-composable (intermediate-shell)
            (set! shell-runs (+ shell-runs 1))
            (emit-node (lambda () (make-tree-node 'mid)) ()
              (theme-leaf)))
          (define-composable (local-root)
            (let ((t (state-ref theme-state))
                  (f (state-ref font-state)))
              (with-composition-locals ((dyn-theme t)
                                        (stat-font f)
                                        ((list-ref extra-locs 0) 'e0)
                                        ((list-ref extra-locs 1) 'e1)
                                        ((list-ref extra-locs 2) 'e2)
                                        ((list-ref extra-locs 3) 'e3)
                                        ((list-ref extra-locs 4) 'e4)
                                        ((list-ref extra-locs 5) 'e5))
                (intermediate-shell))))
          (composition-set-content! comp (lambda () (local-root)))
          (test-equal (format #f "B=~a initial CompositionLocal values" tree-base)
                      '(root () ((mid () ((tleaf ((font . mono-14) (theme . dark)) ())))))
                      (tree-node->sexp (composition-root comp)))
          (test-equal (format #f "B=~a initial shell & leaf counts" tree-base)
                      '(1 1) (list shell-runs leaf-runs))
          ;; Dynamic local change -> recomposes leaf ONLY while SKIPPING intermediate-shell!
          (call-with-mutable-snapshot (lambda () (state-set! theme-state 'solarized)))
          (composition-recompose! comp)
          (test-equal (format #f "B=~a dynamic local updated leaf in 1 frame" tree-base)
                      '(root () ((mid () ((tleaf ((font . mono-14) (theme . solarized)) ())))))
                      (tree-node->sexp (composition-root comp)))
          (test-equal (format #f "B=~a dynamic local skipped intermediate-shell!" tree-base)
                      '(1 2) (list shell-runs leaf-runs))
          ;; Static local change -> recomposes BOTH intermediate-shell and leaf!
          (call-with-mutable-snapshot (lambda () (state-set! font-state 'iosevka-16)))
          (composition-recompose! comp)
          (test-equal (format #f "B=~a static local updated leaf" tree-base)
                      '(root () ((mid () ((tleaf ((font . iosevka-16) (theme . solarized)) ())))))
                      (tree-node->sexp (composition-root comp)))
          (test-equal (format #f "B=~a static local recomposed shell + leaf" tree-base)
                      '(2 3) (list shell-runs leaf-runs))
          (composition-dispose! comp)))))
   '(6 2)))

;;; ============================================================================
;;; Group 7: M0.5 image-reload-module! Live Hot-Reload Gate (INV-CMP3)
;;; ============================================================================

(test-group "m05-live-hot-reload-continuity"
  (let* ((tmp-dir (format #f "/tmp/guixmacs-m2b-hotreload-~a" (getpid)))
         (mod-dir (string-append tmp-dir "/hotm2b"))
         (mod-file (string-append mod-dir "/widget.scm"))
         (mod-name '(hotm2b widget))
         (old-lp %load-path)
         (img (make-live-image))
         (comp (make-composition)))
    (define (write-text path str)
      (call-with-output-file path (lambda (p) (display str p))))
    (system* "rm" "-rf" tmp-dir)
    (mkdir tmp-dir)
    (mkdir mod-dir)
    (set! %load-path (cons tmp-dir %load-path))
    (call-with-eval-cleanup
      (lambda ()
        (false-if-exception (composition-dispose! comp))
        (set! %load-path old-lp)
        (system* "rm" "-rf" tmp-dir))
      (lambda ()
        ;; Version 1 of the module
        (write-text
         mod-file
         "(define-module (hotm2b widget)
            #:use-module (guixmacs compose snapshot)
            #:use-module (guixmacs compose runtime)
            #:use-module (guixmacs compose macros)
            #:export (hot-counter-state hot-remembered-box hot-widget))
          (define-once hot-counter-state (make-state 10))
          (define-once hot-remembered-box (vector #f))
          (define-composable (hot-widget title)
            (let ((box (remember (vector 'surviving-id 1))))
              (vector-set! hot-remembered-box 0 box)
              (emit-node (lambda () (make-tree-node 'v1-card))
                         (((lambda (n v) (set-tree-node-prop! n 'title v)) title)
                          ((lambda (n v) (set-tree-node-prop! n 'count v)) (state-ref hot-counter-state))))))
         ")
        (let ((mod (resolve-module mod-name)))
          (let* ((hw-var (module-variable mod 'hot-widget))
                 (st-var (module-variable mod 'hot-counter-state))
                 (rb-var (module-variable mod 'hot-remembered-box)))
            (composition-set-content!
             comp
             (lambda ()
               ((variable-ref hw-var) 'hello)))
            (let ((orig-box (vector-ref (variable-ref rb-var) 0)))
              (test-equal "v1 rendered tree"
                          '(root () ((v1-card ((count . 10) (title . hello)) ())))
                          (tree-node->sexp (composition-root comp)))
              (test-equal "v1 remembered box initialized" #(surviving-id 1) orig-box)
              (vector-set! orig-box 1 999)

              ;; Version 2: add 25 lines of comments & helper definitions ABOVE hot-widget
              ;; AND add extra helper code BEFORE (remember ...) AND change rendered tree to v2-card!
              (write-text
               mod-file
               (string-append
                "(define-module (hotm2b widget)
                   #:use-module (guixmacs compose snapshot)
                   #:use-module (guixmacs compose runtime)
                   #:use-module (guixmacs compose macros)
                   #:export (hot-counter-state hot-remembered-box hot-widget))
                 ;; Line shift padding 1
                 ;; Line shift padding 2
                 ;; Line shift padding 3
                 ;; Line shift padding 4
                 ;; Line shift padding 5
                 ;; Line shift padding 6
                 ;; Line shift padding 7
                 ;; Line shift padding 8
                 ;; Line shift padding 9
                 ;; Line shift padding 10
                 ;; Line shift padding 11
                 ;; Line shift padding 12
                 ;; Line shift padding 13
                 ;; Line shift padding 14
                 ;; Line shift padding 15
                 ;; Line shift padding 16
                 ;; Line shift padding 17
                 ;; Line shift padding 18
                 ;; Line shift padding 19
                 ;; Line shift padding 20
                 (define (helper-shifted-1 x) (+ x 1))
                 (define (helper-shifted-2 x) (* x 2))
                 (define (helper-shifted-3 x) (- x 1))
                 (define-once hot-counter-state (make-state 10))
                 (define-once hot-remembered-box (vector #f))
                 (define-composable (hot-widget title)
                   (let* ((extra-line (helper-shifted-1 0))
                          (box (remember (vector 'brand-new-should-not-replace extra-line))))
                     (vector-set! hot-remembered-box 0 box)
                     (emit-node (lambda () (make-tree-node 'v2-card))
                                (((lambda (n v) (set-tree-node-prop! n 'title v)) title)
                                 ((lambda (n v) (set-tree-node-prop! n 'count v)) (state-ref hot-counter-state))
                                 ((lambda (n v) (set-tree-node-prop! n 'badge v)) 'reloaded)))))
                "))
              (let ((rep (image-reload-module! img mod-name)))
                (test-assert "image-reload-module! succeeded" (ok? rep))
                ;; Trigger standalone child MVCC invalidation (WITHOUT invalidating parent!)
                ;; proving already-mounted <recompose-scope> dispatches through module variable!
                (call-with-mutable-snapshot
                 (lambda () (state-set! (variable-ref st-var) 11)))
                (test-assert "post-reload recompose succeeded" (composition-recompose! comp))
                (test-equal "v2 rendered tree active immediately after standalone child recompose"
                            '(root () ((v2-card ((badge . reloaded) (count . 11) (title . hello)) ())))
                            (tree-node->sexp (composition-root comp)))
                (let ((post-box (vector-ref (variable-ref rb-var) 0)))
                  (test-assert "remembered slot preserved exact eq? identity across 25-line shift reload!"
                               (eq? orig-box post-box))
                  (test-equal "remembered slot preserved mutated value 999!"
                              999 (vector-ref post-box 1)))
                (test-assert "slot-table invariants intact after hot-reload"
                             (slot-table-check-invariants! (composition-slot-table comp)))))))))))

;;; ============================================================================
;;; Group 8: Seeded ddmin Dynamic-Branch & Keyed-List Reorder Fuzz (with-key)
;;; ============================================================================

(define (generate-compose-fuzz-ops seed n-ops)
  (let ((rng (make-prng seed))
        (next-k 10))
    (let loop ((i 0) (acc '()))
      (if (>= i n-ops)
          (reverse acc)
          (let ((c (rng 100)))
            (loop
             (+ i 1)
             (cons
              (cond
               ((< c 10) (list 'toggle-branch))
               ((< c 22) (let ((k next-k))
                           (set! next-k (+ next-k 1))
                           (list 'insert (rng 8) k (rng 100))))
               ((< c 32) (list 'delete (rng 8)))
               ((< c 46) (list 'move (rng 8) (rng 8)))
               ((< c 56) (list 'reverse-items))
               ((< c 66) (list 'update-val (rng 8) (rng 500)))
               ((< c 72) (list 'bump-leaf))
               ((< c 80) (list 'sibling-toggle (rng 8)))
               ((< c 88) (list 'delete-and-mutate-child (rng 8)))
               ((< c 95) (list 'theme-and-shuffle))
               (else     (list 'fault-frame (rng 500))))
              acc)))))))

(define (run-compose-oracle-trace ops)
  ;; Compares live Compose runtime (composable-if + with-key + remember + MVCC +
  ;; dynamic CompositionLocal + multi-scope deltas + zombie delete+mutate + Phase-1 abort)
  ;; against a pure reference model AND full composition-check-invariants! after every step.
  (let* ((theme-local (make-composition-local (lambda () 'light) #:name 'fuzz-theme))
         (theme-st    (make-state 'light))
         (branch-st   (make-state #t))
         (sib-extra?  (make-state #f))
         (items-st    (make-state '((1 . 10) (2 . 20) (3 . 30))))
         (leaf-st     (make-state 0))
         (row-states  (make-hash-table 16))
         (fault?      #f)
         (next-serial 1)
         (comp        (make-composition))
         ;; Oracle state
         (o-theme     'light)
         (o-branch    #t)
         (o-sib-extra #f)
         (o-items     '((1 . 10) (2 . 20) (3 . 30)))
         (o-leaf      0)
         (o-serials   (make-hash-table 16))
         (o-row-bumps (make-hash-table 16))
         (fail-msg    #f))
    (for-each (lambda (k)
                (hashv-set! row-states k (make-state 0))
                (hashv-set! o-row-bumps k 0))
              '(1 2 3))
    (define (alloc-serial!)
      (let ((s next-serial))
        (set! next-serial (+ next-serial 1))
        s))
    (define-composable (sib-badge)
      (let ((extra? (state-ref sib-extra?)))
        (emit-node (lambda () (make-tree-node 'badge-1)) ())
        (composable-if extra?
          (emit-node (lambda () (make-tree-node 'badge-2)) ())
          #f)))
    (define-composable (keyed-row k val row-st)
      (let ((ser (remember (alloc-serial!)))
            (th  (current-composition-local theme-local))
            (bmp (state-ref row-st)))
        (emit-node (lambda () (make-tree-node 'row))
                   (((set-prop! 'bmp) bmp)
                    ((set-prop! 'k) k)
                    ((set-prop! 'ser) ser)
                    ((set-prop! 'th) th)
                    ((set-prop! 'v) val)))))
    (define-composable (fuzz-root)
      (let ((br  (state-ref branch-st))
            (its (state-ref items-st))
            (lv  (state-ref leaf-st))
            (th  (state-ref theme-st)))
        (with-composition-locals ((theme-local th))
          (emit-node (lambda () (make-tree-node 'container)) ()
            (composable-if br
              (emit-node (lambda () (make-tree-node 'banner-A)) (((set-prop! 'lv) lv)))
              (emit-node (lambda () (make-tree-node 'banner-B)) (((set-prop! 'lv) lv))))
            (sib-badge)
            (for-each
             (lambda (pair)
               (let* ((k (car pair))
                      (rst (or (hashv-ref row-states k)
                               (let ((s (make-state 0)))
                                 (hashv-set! row-states k s)
                                 s))))
                 (with-key k
                   (when fault?
                     (error "injected fuzz fault"))
                   (keyed-row k (cdr pair) rst))))
             its)))))
    (define (expected-sexp)
      (let ((banner (if o-branch
                        `(banner-A ((lv . ,o-leaf)) ())
                        `(banner-B ((lv . ,o-leaf)) ())))
            (badges (if o-sib-extra
                        '((badge-1 () ()) (badge-2 () ()))
                        '((badge-1 () ()))))
            (rows (map (lambda (p)
                         (let ((k (car p)))
                           `(row ((bmp . ,(or (hashv-ref o-row-bumps k) 0))
                                  (k . ,k)
                                  (ser . ,(hashv-ref o-serials k))
                                  (th . ,o-theme)
                                  (v . ,(cdr p)))
                                 ())))
                       o-items)))
        `(root () ((container () ,(cons banner (append badges rows)))))))
    (with-exception-handler
      (lambda (ex)
        (false-if-exception (composition-dispose! comp))
        (format #f "unexpected exception: ~a" ex))
      (lambda ()
        ;; Initial mount
        (composition-set-content! comp (lambda () (fuzz-root)))
        (composition-check-invariants! comp)
        ;; Record initial serials assigned to keys 1, 2, 3
        (let ((init-rows
               (filter (lambda (n) (eq? (tree-node-tag n) 'row))
                       (tree-node-children (car (tree-node-children (composition-root comp)))))))
          (for-each (lambda (n)
                      (hashv-set! o-serials (tree-node-prop n 'k) (tree-node-prop n 'ser)))
                    init-rows))
        (let step ((rest ops) (idx 0))
          (unless (or (null? rest) fail-msg)
            (let ((op (car rest)))
              (case (car op)
                ((toggle-branch)
                 (set! o-branch (not o-branch))
                 (call-with-mutable-snapshot (lambda () (state-set! branch-st o-branch)))
                 (composition-recompose! comp))
                ((insert)
                 (let* ((len (length o-items))
                        (pos (if (= len 0) 0 (modulo (cadr op) (+ len 1))))
                        (k (caddr op))
                        (v (cadddr op)))
                   (when (< len 10)
                     (let ((ser-before next-serial))
                       (hashv-set! row-states k (make-state 0))
                       (hashv-set! o-row-bumps k 0)
                       (set! o-items (append (take o-items pos) (cons (cons k v) (drop o-items pos))))
                       (call-with-mutable-snapshot (lambda () (state-set! items-st o-items)))
                       (composition-recompose! comp)
                       (hashv-set! o-serials k ser-before)))))
                ((delete)
                 (let ((len (length o-items)))
                   (when (> len 0)
                     (let* ((pos (modulo (cadr op) len))
                            (k (car (list-ref o-items pos))))
                       (set! o-items (append (take o-items pos) (drop o-items (+ pos 1))))
                       (hashv-remove! o-serials k)
                       (hashv-remove! o-row-bumps k)
                       (call-with-mutable-snapshot (lambda () (state-set! items-st o-items)))
                       (composition-recompose! comp)))))
                ((move)
                 (let ((len (length o-items)))
                   (when (>= len 2)
                     (let* ((from (modulo (cadr op) len))
                            (to   (modulo (caddr op) len))
                            (item (list-ref o-items from))
                            (rem  (append (take o-items from) (drop o-items (+ from 1)))))
                       (set! o-items (append (take rem to) (cons item (drop rem to))))
                       (call-with-mutable-snapshot (lambda () (state-set! items-st o-items)))
                       (composition-recompose! comp)))))
                ((reverse-items)
                 (set! o-items (reverse o-items))
                 (call-with-mutable-snapshot (lambda () (state-set! items-st o-items)))
                 (composition-recompose! comp))
                ((update-val)
                 (let ((len (length o-items)))
                   (when (> len 0)
                     (let* ((pos (modulo (cadr op) len))
                            (nv  (caddr op))
                            (old (list-ref o-items pos)))
                       (set! o-items (append (take o-items pos)
                                             (cons (cons (car old) nv)
                                                   (drop o-items (+ pos 1)))))
                       (call-with-mutable-snapshot (lambda () (state-set! items-st o-items)))
                       (composition-recompose! comp)))))
                ((bump-leaf)
                 (set! o-leaf (+ o-leaf 1))
                 (call-with-mutable-snapshot (lambda () (state-set! leaf-st o-leaf)))
                 (composition-recompose! comp))
                ((sibling-toggle)
                 ;; Simultaneous sibling scope node-count delta + child row scope bump (F-01).
                 (set! o-sib-extra (not o-sib-extra))
                 (let ((len (length o-items)))
                   (if (> len 0)
                       (let* ((pos (modulo (cadr op) len))
                              (k (car (list-ref o-items pos)))
                              (rst (hashv-ref row-states k))
                              (nb (+ (or (hashv-ref o-row-bumps k) 0) 1)))
                         (hashv-set! o-row-bumps k nb)
                         (call-with-mutable-snapshot
                          (lambda ()
                            (state-set! sib-extra? o-sib-extra)
                            (when rst (state-set! rst nb)))))
                       (call-with-mutable-snapshot
                        (lambda () (state-set! sib-extra? o-sib-extra)))))
                 (composition-recompose! comp))
                ((delete-and-mutate-child)
                 ;; Simultaneous parent row deletion + deleted child row state mutation (F-02).
                 (let ((len (length o-items)))
                   (when (> len 0)
                     (let* ((pos (modulo (cadr op) len))
                            (k (car (list-ref o-items pos)))
                            (rst (hashv-ref row-states k))
                            (nb (+ (or (hashv-ref o-row-bumps k) 0) 1)))
                       (set! o-items (append (take o-items pos) (drop o-items (+ pos 1))))
                       (hashv-remove! o-serials k)
                       (hashv-remove! o-row-bumps k)
                       (call-with-mutable-snapshot
                        (lambda ()
                          (state-set! items-st o-items)
                          (when rst (state-set! rst nb))))
                       (composition-recompose! comp)))))
                ((theme-and-shuffle)
                 ;; Simultaneous dynamic CompositionLocal update + keyed list reorder (F-04).
                 (set! o-theme (if (eq? o-theme 'light) 'dark 'light))
                 (set! o-items (reverse o-items))
                 (call-with-mutable-snapshot
                  (lambda ()
                    (state-set! theme-st o-theme)
                    (state-set! items-st o-items)))
                 (composition-recompose! comp))
                ((fault-frame)
                 ;; Inject mid-Phase-1 fault on a reversed list -> must roll back identically, then recover!
                 (when (> (length o-items) 0)
                   (let ((before-s (tree-node->sexp (composition-root comp))))
                     (set! fault? #t)
                     (call-with-mutable-snapshot (lambda () (state-set! items-st (reverse o-items))))
                     (false-if-exception (composition-recompose! comp))
                     (composition-check-invariants! comp)
                     (unless (equal? (tree-node->sexp (composition-root comp)) before-s)
                       (set! fail-msg (format #f "step ~a fault-frame mutated tree!" idx)))
                     (set! fault? #f)
                     (set! o-items (reverse o-items))
                     (composition-recompose! comp)))))
              (unless fail-msg
                (composition-check-invariants! comp)
                (let ((got (tree-node->sexp (composition-root comp)))
                      (exp (expected-sexp)))
                  (unless (equal? got exp)
                    (set! fail-msg
                          (format #f "step ~a op ~s mismatch:\n  got: ~s\n  exp: ~s"
                                  idx op got exp))))))
            (step (cdr rest) (+ idx 1))))
        (composition-dispose! comp)
        (composition-check-invariants! comp)
        fail-msg)
      #:unwind? #t)))

(test-group "seeded-ddmin-dynamic-branch-and-keyed-list-fuzz"
  (call-with-seed-iterations
   "compose-keyed-fuzz"
   (lambda (seed _iter)
     (let* ((n-ops (test-operations 250))
            (ops (generate-compose-fuzz-ops seed n-ops))
            (err-msg (run-compose-oracle-trace ops)))
       (when err-msg
         (let ((shrunk (shrink-failing-ops ops (lambda (cand) (and (run-compose-oracle-trace cand) #t)))))
           (report-shrunk-ops! "compose-keyed-fuzz" seed (length ops) shrunk)))
       (test-equal "Compose keyed-list + branch + abort oracle matched 100%" #f err-msg)))))

;;; ============================================================================
;;; Group 9: M2B Adversarial Critical Regressions (F-01 through F-05)
;;; ============================================================================

(test-group "m2b-adversarial-critical-regressions"
  ;; F-01a: Simultaneous sibling scope node insertions & removals in one snapshot
  (let* ((left-extra? (make-state #f))
         (right-extra? (make-state #f))
         (comp (make-composition)))
    (define-composable (f01-left)
      (emit-node (lambda () (make-tree-node 'L1)) ())
      (composable-if (state-ref left-extra?)
        (emit-node (lambda () (make-tree-node 'L2)) ())))
    (define-composable (f01-right)
      (emit-node (lambda () (make-tree-node 'R1)) ())
      (composable-if (state-ref right-extra?)
        (emit-node (lambda () (make-tree-node 'R2)) ())))
    (define-composable (f01-shell)
      (emit-node (lambda () (make-tree-node 'shell)) ()
        (f01-left)
        (f01-right)))
    (composition-set-content! comp (lambda () (f01-shell)))
    ;; Both grow 1 -> 2 in same atomic snapshot
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! left-extra? #t)
       (state-set! right-extra? #t)))
    (test-assert "F-01a simultaneous growth recomposed" (composition-recompose! comp))
    (test-equal "F-01a simultaneous growth tree exact"
                '(root () ((shell () ((L1 () ()) (L2 () ()) (R1 () ()) (R2 () ())))))
                (tree-node->sexp (composition-root comp)))
    (test-assert "F-01a invariants after growth"
                 (slot-table-check-invariants! (composition-slot-table comp)))
    ;; Both shrink 2 -> 1 in same atomic snapshot
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! left-extra? #f)
       (state-set! right-extra? #f)))
    (test-assert "F-01a simultaneous shrink recomposed" (composition-recompose! comp))
    (test-equal "F-01a simultaneous shrink tree exact"
                '(root () ((shell () ((L1 () ()) (R1 () ())))))
                (tree-node->sexp (composition-root comp)))
    (test-assert "F-01a invariants after shrink"
                 (slot-table-check-invariants! (composition-slot-table comp)))
    (composition-dispose! comp))

  ;; F-01b: Internal node growth inside is-node? container concurrent with outer sibling insert
  (let* ((inner-more? (make-state #f))
         (outer-more? (make-state #f))
         (comp (make-composition)))
    (define-composable (f01b-inner)
      (composable-if (state-ref inner-more?)
        (begin
          (emit-node (lambda () (make-tree-node 'i1)) ())
          (emit-node (lambda () (make-tree-node 'i2)) ())
          (emit-node (lambda () (make-tree-node 'i3)) ()))))
    (define-composable (f01b-shell)
      (emit-node (lambda () (make-tree-node 'shell-1)) ()
        (f01b-inner)))
    (define-composable (f01b-right-top)
      (emit-node (lambda () (make-tree-node 'rt-1)) ())
      (composable-if (state-ref outer-more?)
        (emit-node (lambda () (make-tree-node 'rt-2)) ())))
    (composition-set-content!
     comp
     (lambda ()
       (f01b-shell)
       (f01b-right-top)))
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! inner-more? #t)
       (state-set! outer-more? #t)))
    (test-assert "F-01b container+outer sibling growth recomposed" (composition-recompose! comp))
    (test-equal "F-01b tree exact"
                '(root ()
                   ((shell-1 () ((i1 () ()) (i2 () ()) (i3 () ())))
                    (rt-1 () ())
                    (rt-2 () ())))
                (tree-node->sexp (composition-root comp)))
    (test-assert "F-01b invariants intact"
                 (slot-table-check-invariants! (composition-slot-table comp)))
    (composition-dispose! comp))

  ;; F-02: Parent deletes branch / keyed item in same snapshot that mutates deleted child's state
  ;;       + Phase-1 abort after parent queues removal followed by clean retry
  (let* ((show? (make-state #t))
         (child-v (make-state 1))
         (items (make-state '(k1 k2 k3)))
         (k2-v (make-state 1))
         (abort-after-hide? #f)
         (comp (make-composition)))
    (define-composable (f02-inner)
      (let ((v (state-ref child-v)))
        (emit-node (lambda () (make-tree-node 'inner)) (((set-prop! 'v) v)))
        (composable-if (> v 1)
          (emit-node (lambda () (make-tree-node 'inner-extra)) ()))))
    (define-composable (f02-k2-item)
      (let ((v (state-ref k2-v)))
        (emit-node (lambda () (make-tree-node 'k2)) (((set-prop! 'v) v)))
        (composable-if (> v 1)
          (emit-node (lambda () (make-tree-node 'k2-extra)) ()))))
    (define-composable (f02-parent)
      (composable-if (state-ref show?)
        (f02-inner))
      (when (and abort-after-hide? (not (state-ref show?)))
        (error "f02 abort after queuing removal"))
      (for-each (lambda (k)
                  (with-key k
                    (if (eq? k 'k2)
                        (f02-k2-item)
                        (emit-node (lambda () (make-tree-node k)) ()))))
                (state-ref items)))
    (composition-set-content! comp (lambda () (f02-parent)))
    (let ((before-abort (tree-node->sexp (composition-root comp))))
      ;; Inject abort after parent removes branch while child-v and k2-v also mutate
      (set! abort-after-hide? #t)
      (call-with-mutable-snapshot
       (lambda ()
         (state-set! show? #f)
         (state-set! child-v 2)
         (state-set! items '(k1 k3))
         (state-set! k2-v 2)))
      (false-if-exception (composition-recompose! comp))
      (test-equal "F-02 aborted frame left tree untouched"
                  before-abort (tree-node->sexp (composition-root comp)))
      ;; Clear fault -> retry succeeds with zombie removed scopes suppressed
      (set! abort-after-hide? #f)
      (test-assert "F-02 retry after abort succeeded" (composition-recompose! comp))
      (test-equal "F-02 final tree exact after zombie suppression"
                  '(root () ((k1 () ()) (k3 () ())))
                  (tree-node->sexp (composition-root comp)))
      (test-assert "F-02 invariants intact"
                   (slot-table-check-invariants! (composition-slot-table comp))))
    (composition-dispose! comp))

  ;; F-03: Passing parent's <remember-observer> and live root-scope/parent-scope as child params & keys
  (let* ((show-child? (make-state #t))
         (root-tick (make-state 10))
         (forgets 0)
         (comp (make-composition)))
    (define-composable (f03-child obs pscope)
      (let ((kval (remember (obs pscope) 'keyed-ok)))
        (with-key obs
          (emit-node (lambda () (make-tree-node 'child))
                     (((set-prop! 'ok) (and (remember-observer? obs)
                                            (recompose-scope? pscope)
                                            kval)))))))
    (define-composable (f03-parent)
      (let ((obs (remember (make-remember-observer
                            #:on-forgotten! (lambda () (set! forgets (+ forgets 1)))))))
        (emit-node (lambda () (make-tree-node 'p)) ()
          (composable-if (state-ref show-child?)
            (f03-child obs (composition-root-scope comp))))))
    (composition-set-content!
     comp
     (lambda ()
       (let ((rt (state-ref root-tick)))
         (emit-node (lambda () (make-tree-node 'app)) (((set-prop! 'rt) rt))
           (f03-parent)))))
    ;; Unmount child while parent & root remain mounted!
    (call-with-mutable-snapshot (lambda () (state-set! show-child? #f)))
    (test-assert "F-03 unmount child succeeded" (composition-recompose! comp))
    (test-equal "F-03 parent observer NOT prematurely forgotten" 0 forgets)
    (test-assert "F-03 root scope remains valid"
                 (recompose-scope-valid? (composition-root-scope comp)))
    ;; Verify root still recomposes cleanly
    (call-with-mutable-snapshot (lambda () (state-set! root-tick 99)))
    (test-assert "F-03 root still recomposes after child unmount" (composition-recompose! comp))
    (test-equal "F-03 root tree updated"
                '(root () ((app ((rt . 99)) ((p () ())))))
                (tree-node->sexp (composition-root comp)))
    ;; Dispose fires parent's on-forgotten! exactly once
    (composition-dispose! comp)
    (test-equal "F-03 dispose fires parent observer exactly once" 1 forgets))

  ;; F-04a: Nested with-composition-locals (outer static & dynamic updates, inner shadowing,
  ;;        standalone leaf recomposition reading committed aux, and dynamic binding drop)
  (let* ((loc-a (make-static-composition-local (lambda () 'a0) #:name 'f04-a))
         (loc-d (make-composition-local (lambda () 'd0) #:name 'f04-d))
         (loc-b (make-static-composition-local (lambda () 'b0) #:name 'f04-b))
         (st-a (make-state 'a1))
         (st-d (make-state 'd1))
         (st-shadow? (make-state #f))
         (st-leaf-tick (make-state 0))
         (comp (make-composition)))
    (define-composable (f04a-leaf)
      (let ((lt (state-ref st-leaf-tick)))
        (emit-node (lambda () (make-tree-node 'leaf))
                   (((set-prop! 'a) (current-composition-local loc-a))
                    ((set-prop! 'd) (current-composition-local loc-d))
                    ((set-prop! 'b) (current-composition-local loc-b))
                    ((set-prop! 't) lt)))))
    (define-composable (f04a-inner)
      (if (state-ref st-shadow?)
          (with-composition-locals ((loc-b 'b1)
                                    (loc-d 'inner-override))
            (f04a-leaf))
          (with-composition-locals ((loc-b 'b1))
            (f04a-leaf))))
    (define-composable (f04a-outer)
      (with-composition-locals ((loc-a (state-ref st-a))
                                (loc-d (state-ref st-d)))
        (f04a-inner)))
    (composition-set-content! comp (lambda () (f04a-outer)))
    ;; Update outer static & dynamic locals -> must flow through inner provider!
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! st-a 'a2)
       (state-set! st-d 'd2)))
    (composition-recompose! comp)
    (test-equal "F-04a outer static & dynamic updates flowed through nested provider"
                '(root () ((leaf ((a . a2) (b . b1) (d . d2) (t . 0)) ())))
                (tree-node->sexp (composition-root comp)))
    ;; Standalone leaf recompose must read committed merged aux map!
    (call-with-mutable-snapshot (lambda () (state-set! st-leaf-tick 1)))
    (composition-recompose! comp)
    (test-equal "F-04a standalone leaf restart preserved outer merged locals"
                '(root () ((leaf ((a . a2) (b . b1) (d . d2) (t . 1)) ())))
                (tree-node->sexp (composition-root comp)))
    ;; Turn on inner shadowing of loc-d
    (call-with-mutable-snapshot (lambda () (state-set! st-shadow? #t)))
    (composition-recompose! comp)
    (test-equal "F-04a inner provider shadows outer dynamic local"
                '(root () ((leaf ((a . a2) (b . b1) (d . inner-override) (t . 1)) ())))
                (tree-node->sexp (composition-root comp)))
    ;; Drop inner shadow binding -> reverts cleanly to outer d2!
    (call-with-mutable-snapshot (lambda () (state-set! st-shadow? #f)))
    (composition-recompose! comp)
    (test-equal "F-04a dropping inner dynamic binding reverted to outer d2"
                '(root () ((leaf ((a . a2) (b . b1) (d . d2) (t . 1)) ())))
                (tree-node->sexp (composition-root comp)))
    (composition-dispose! comp))

  ;; F-04b: Simultaneous dynamic CompositionLocal update + with-key reorder with conditional node
  (let* ((dyn-loc (make-composition-local (lambda () 't0) #:name 'f04b-dyn))
         (theme-st (make-state 't1))
         (order-st (make-state '(a b)))
         (comp (make-composition)))
    (define-composable (f04b-keyed-leaf k)
      (let ((t (current-composition-local dyn-loc)))
        (emit-node (lambda () (make-tree-node k)) (((set-prop! 't) t)))
        (composable-if (and (eq? k 'b) (eq? t 't2))
          (emit-node (lambda () (make-tree-node 'b-extra)) ()))))
    (define-composable (f04b-mid-wrapper k)
      (f04b-keyed-leaf k))
    (define-composable (f04b-reorder-shell order)
      (emit-node (lambda () (make-tree-node 'list)) ()
        (for-each (lambda (k)
                    (with-key k
                      (f04b-mid-wrapper k)))
                  order)))
    (define-composable (f04b-root)
      (with-composition-locals ((dyn-loc (state-ref theme-st)))
        (f04b-reorder-shell (state-ref order-st))))
    (composition-set-content! comp (lambda () (f04b-root)))
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! theme-st 't2)
       (state-set! order-st '(b a))))
    (test-assert "F-04b dynamic local + reorder recomposed" (composition-recompose! comp))
    (test-equal "F-04b conditional b-extra inserted right after b (not after a!)"
                '(root () ((list () ((b ((t . t2)) ()) (b-extra () ()) (a ((t . t2)) ())))))
                (tree-node->sexp (composition-root comp)))
    (test-assert "F-04b invariants intact"
                 (slot-table-check-invariants! (composition-slot-table comp)))
    (composition-dispose! comp))

  ;; F-04c: Phase-1 exception & M0.5 :cancel abort preserve dynamic local subscriptions
  (let* ((dyn-loc (make-composition-local (lambda () 'init) #:name 'f04c-dyn))
         (theme-st (make-state 't1))
         (fault-mode #f)
         (tag (make-prompt-tag 'f04c-cancel))
         (comp (make-composition)))
    (define-composable (f04c-reader)
      (cond
       ((eq? fault-mode 'throw) (error "f04c reader throw"))
       ((eq? fault-mode 'cancel)
        (let ((cbox (%eval-cleanup-box)))
          (when cbox
            (for-each (lambda (fn) (fn)) (atomic-box-swap! cbox '()))))
        (abort-to-prompt tag 'cancelled)))
      (emit-node (lambda () (make-tree-node 'dleaf))
                 (((set-prop! 't) (current-composition-local dyn-loc)))))
    (define-composable (f04c-root)
      (with-composition-locals ((dyn-loc (state-ref theme-st)))
        (f04c-reader)))
    (composition-set-content! comp (lambda () (f04c-root)))
    ;; 1. Abort via exception before reading dyn-loc
    (set! fault-mode 'throw)
    (call-with-mutable-snapshot (lambda () (state-set! theme-st 't2)))
    (false-if-exception (composition-recompose! comp))
    (set! fault-mode #f)
    (call-with-mutable-snapshot (lambda () (state-set! theme-st 't1)))
    (composition-recompose! comp)
    (call-with-mutable-snapshot (lambda () (state-set! theme-st 't3)))
    (composition-recompose! comp)
    (test-equal "F-04c dynamic local subscription survived Phase-1 exception abort"
                '(root () ((dleaf ((t . t3)) ())))
                (tree-node->sexp (composition-root comp)))
    ;; 2. Abort via M0.5 :cancel prompt before reading dyn-loc
    (set! fault-mode 'cancel)
    (call-with-mutable-snapshot (lambda () (state-set! theme-st 't4)))
    (let ((cbox (make-atomic-box '())))
      (parameterize ((%eval-cleanup-box cbox))
        (call-with-prompt tag
          (lambda () (composition-recompose! comp))
          (lambda (_k v) v))))
    (set! fault-mode #f)
    (call-with-mutable-snapshot (lambda () (state-set! theme-st 't3)))
    (composition-recompose! comp)
    (call-with-mutable-snapshot (lambda () (state-set! theme-st 't5)))
    (composition-recompose! comp)
    (test-equal "F-04c dynamic local subscription survived Phase-1 :cancel abort"
                '(root () ((dleaf ((t . t5)) ())))
                (tree-node->sexp (composition-root comp)))
    (composition-dispose! comp))

  ;; F-05a: Live image-reload-module! changing define-composable arity
  ;;        (1 -> 2 parent recompose, 2 -> 4 standalone N->N+2 escalation, 4 -> 1 shrink)
  (let* ((tmp-dir (format #f "/tmp/guixmacs-f05a-~a" (getpid)))
         (mod-dir (string-append tmp-dir "/hotf05"))
         (mod-file (string-append mod-dir "/arity.scm"))
         (mod-name '(hotf05 arity))
         (old-lp %load-path)
         (img (make-live-image))
         (trig (make-state 0))
         (comp (make-composition)))
    (define (write-text path str)
      (call-with-output-file path (lambda (p) (display str p))))
    (system* "rm" "-rf" tmp-dir)
    (mkdir tmp-dir)
    (mkdir mod-dir)
    (set! %load-path (cons tmp-dir %load-path))
    (call-with-eval-cleanup
      (lambda ()
        (false-if-exception (composition-dispose! comp))
        (set! %load-path old-lp)
        (system* "rm" "-rf" tmp-dir))
      (lambda ()
        (write-text
         mod-file
         "(define-module (hotf05 arity)
            #:use-module (guixmacs compose snapshot)
            #:use-module (guixmacs compose runtime)
            #:use-module (guixmacs compose macros)
            #:export (f05-child-state f05-widget))
          (define-once f05-child-state (make-state 100))
          (define-composable (f05-widget a)
            (let ((cs (state-ref f05-child-state)))
              (emit-node (lambda () (make-tree-node 'w1))
                         (((lambda (n v) (set-tree-node-prop! n 'a v)) a)
                          ((lambda (n v) (set-tree-node-prop! n 'cs v)) cs)))))
         ")
        (let* ((mod (resolve-module mod-name))
               (w-var (module-variable mod 'f05-widget))
               (cs-var (module-variable mod 'f05-child-state)))
          (composition-set-content!
           comp
           (lambda ()
             (state-ref trig)
             (let* ((w (variable-ref w-var))
                    (ar (procedure-property w 'guixmacs-composable-arity)))
               (cond
                ((= ar 1) (w 'p1))
                ((= ar 2) (w 'p1 'p2))
                ((= ar 4) (w 'p1 'p2 'p3 'p4))
                (else (error "unexpected arity" ar))))))
          (test-equal "F-05a v1 arity=1 mounted"
                      '(root () ((w1 ((a . p1) (cs . 100)) ())))
                      (tree-node->sexp (composition-root comp)))

          ;; Reload 1 -> 2 under parent recomposition
          (write-text
           mod-file
           "(define-module (hotf05 arity)
              #:use-module (guixmacs compose snapshot)
              #:use-module (guixmacs compose runtime)
              #:use-module (guixmacs compose macros)
              #:export (f05-child-state f05-widget))
            (define-once f05-child-state (make-state 100))
            (define-composable (f05-widget a b)
              (let ((cs (state-ref f05-child-state)))
                (emit-node (lambda () (make-tree-node 'w2))
                           (((lambda (n v) (set-tree-node-prop! n 'a v)) a)
                            ((lambda (n v) (set-tree-node-prop! n 'b v)) b)
                            ((lambda (n v) (set-tree-node-prop! n 'cs v)) cs)))))
           ")
          (test-assert "F-05a reload 1->2 ok" (ok? (image-reload-module! img mod-name)))
          (call-with-mutable-snapshot (lambda () (state-set! trig 1)))
          (test-assert "F-05a recompose 1->2 ok" (composition-recompose! comp))
          (test-equal "F-05a v2 arity=2 rendered"
                      '(root () ((w2 ((a . p1) (b . p2) (cs . 100)) ())))
                      (tree-node->sexp (composition-root comp)))

          ;; Reload 2 -> 4 (N -> N+2 collision!) triggered by STANDALONE child state invalidation!
          (write-text
           mod-file
           "(define-module (hotf05 arity)
              #:use-module (guixmacs compose snapshot)
              #:use-module (guixmacs compose runtime)
              #:use-module (guixmacs compose macros)
              #:export (f05-child-state f05-widget))
            (define-once f05-child-state (make-state 100))
            (define-composable (f05-widget a b c d)
              (let ((cs (state-ref f05-child-state)))
                (emit-node (lambda () (make-tree-node 'w4))
                           (((lambda (n v) (set-tree-node-prop! n 'a v)) a)
                            ((lambda (n v) (set-tree-node-prop! n 'b v)) b)
                            ((lambda (n v) (set-tree-node-prop! n 'c v)) c)
                            ((lambda (n v) (set-tree-node-prop! n 'd v)) d)
                            ((lambda (n v) (set-tree-node-prop! n 'cs v)) cs)))))
           ")
          (test-assert "F-05a reload 2->4 ok" (ok? (image-reload-module! img mod-name)))
          (call-with-mutable-snapshot
           (lambda () (state-set! (variable-ref cs-var) 202)))
          (test-assert "F-05a standalone child escalation 2->4 ok"
                       (composition-recompose! comp))
          (test-equal "F-05a v3 arity=4 rendered in 1 frame"
                      '(root () ((w4 ((a . p1) (b . p2) (c . p3) (cs . 202) (d . p4)) ())))
                      (tree-node->sexp (composition-root comp)))

          ;; Reload 4 -> 1 shrink back under parent recomposition
          (write-text
           mod-file
           "(define-module (hotf05 arity)
              #:use-module (guixmacs compose snapshot)
              #:use-module (guixmacs compose runtime)
              #:use-module (guixmacs compose macros)
              #:export (f05-child-state f05-widget))
            (define-once f05-child-state (make-state 100))
            (define-composable (f05-widget a)
              (let ((cs (state-ref f05-child-state)))
                (emit-node (lambda () (make-tree-node 'w1-again))
                           (((lambda (n v) (set-tree-node-prop! n 'a v)) a)
                            ((lambda (n v) (set-tree-node-prop! n 'cs v)) cs)))))
           ")
          (test-assert "F-05a reload 4->1 ok" (ok? (image-reload-module! img mod-name)))
          (call-with-mutable-snapshot (lambda () (state-set! trig 2)))
          (test-assert "F-05a shrink 4->1 ok" (composition-recompose! comp))
          (test-equal "F-05a v4 arity=1 rendered"
                      '(root () ((w1-again ((a . p1) (cs . 202)) ())))
                      (tree-node->sexp (composition-root comp)))
          (test-assert "F-05a invariants intact"
                       (slot-table-check-invariants! (composition-slot-table comp)))))))

  ;; F-05b: composition-invalidate-all! & targeted composition-invalidate-groups-with-key!
  (let* ((ver 'v1)
         (a-runs 0)
         (b-runs 0)
         (comp (make-composition)))
    (define-composable (f05b-target title)
      (set! a-runs (+ a-runs 1))
      (emit-node (lambda () (make-tree-node 'target))
                 (((set-prop! 'title) title)
                  ((set-prop! 'ver) ver))))
    (define-composable (f05b-sibling title)
      (set! b-runs (+ b-runs 1))
      (emit-node (lambda () (make-tree-node 'sibling))
                 (((set-prop! 'title) title)
                  ((set-prop! 'ver) ver))))
    (composition-set-content!
     comp
     (lambda ()
       (call-composable f05b-target 't)
       (call-composable f05b-sibling 's)))
    (test-equal "F-05b initial runs (1 1)" '(1 1) (list a-runs b-runs))
    ;; composition-invalidate-all! re-executes BOTH unchanged-arg children!
    (set! ver 'v2)
    (composition-invalidate-all! comp)
    (test-assert "F-05b invalidate-all recomposed" (composition-recompose! comp))
    (test-equal "F-05b invalidate-all re-ran both children" '(2 2) (list a-runs b-runs))
    (test-equal "F-05b invalidate-all updated both trees"
                '(root ()
                   ((target ((title . t) (ver . v2)) ())
                    (sibling ((title . s) (ver . v2)) ())))
                (tree-node->sexp (composition-root comp)))
    ;; composition-invalidate-groups-with-key! re-executes ONLY matching target!
    (set! ver 'v3)
    (test-assert "F-05b keyed invalidate hit target"
                 (composition-invalidate-groups-with-key! comp (composable-procedure-key f05b-target)))
    (test-assert "F-05b keyed invalidate recomposed" (composition-recompose! comp))
    (test-equal "F-05b keyed invalidate re-ran ONLY target" '(3 2) (list a-runs b-runs))
    (test-equal "F-05b keyed invalidate updated ONLY target tree"
                '(root ()
                   ((target ((title . t) (ver . v3)) ())
                    (sibling ((title . s) (ver . v2)) ())))
                (tree-node->sexp (composition-root comp)))
    (composition-dispose! comp)))

;;; ============================================================================
;;; Group 10: M2B Adversarial High Regressions (F-06 through F-10)
;;; ============================================================================

(test-group "m2b-adversarial-high-regressions"
  ;; F-06: Mid-Phase-1 re-invalidation of active scope & abort preserving both initial + new scopes
  (let* ((ext-val 1)
         (comp (make-composition)))
    (composition-set-content!
     comp
     (lambda ()
       (let ((v ext-val))
         (when (= v 2)
           (set! ext-val 3)
           (recompose-scope-invalidate! (composition-root-scope comp)))
         (emit-node (lambda () (make-tree-node 'x)) (((set-prop! 'v) v))))))
    (set! ext-val 2)
    (recompose-scope-invalidate! (composition-root-scope comp))
    (test-assert "F-06 frame 2 recomposed" (composition-recompose! comp))
    (test-equal "F-06 frame 2 rendered 2"
                '(root () ((x ((v . 2)) ())))
                (tree-node->sexp (composition-root comp)))
    (test-assert "F-06 frame 3 ran for mid-Phase-1 re-invalidation"
                 (composition-recompose! comp))
    (test-equal "F-06 frame 3 rendered 3"
                '(root () ((x ((v . 3)) ())))
                (tree-node->sexp (composition-root comp)))
    (composition-dispose! comp))

  ;; F-06b: Phase-1 abort preserves BOTH initial pending scope AND mid-Phase-1 newly invalidated sibling
  (let* ((a-st (make-state 1))
         (b-runs 0)
         (a-runs 0)
         (b-sc #f)
         (abort-a? #f)
         (inv-b? #f)
         (comp (make-composition)))
    (define-composable (f06b2-a)
      (set! a-runs (+ a-runs 1))
      (let ((v (state-ref a-st)))
        (when inv-b?
          (set! inv-b? #f)
          (recompose-scope-invalidate! b-sc))
        (when abort-a?
          (error "f06b2 abort"))
        (emit-node (lambda () (make-tree-node 'a)) (((set-prop! 'v) v)))))
    (define-composable (f06b2-b)
      (set! b-runs (+ b-runs 1))
      (emit-node (lambda () (make-tree-node 'b)) ()))
    (composition-set-content!
     comp
     (lambda ()
       (f06b2-a)
       (f06b2-b)))
    (set! b-sc (let ((tbl (composition-slot-table comp)))
                 (let lp ((g 0))
                   (if (and (slot-table-group-has-aux? tbl g)
                            (recompose-scope? (slot-table-group-aux tbl g))
                            (= (slot-table-group-key tbl g) (composable-procedure-key f06b2-b)))
                       (slot-table-group-aux tbl g)
                       (lp (+ g 1))))))
    (set! a-runs 0)
    (set! b-runs 0)
    (set! inv-b? #t)
    (set! abort-a? #t)
    (call-with-mutable-snapshot (lambda () (state-set! a-st 2)))
    (false-if-exception (composition-recompose! comp))
    (set! abort-a? #f)
    (test-assert "F-06b retry recomposed after abort" (composition-recompose! comp))
    (test-equal "F-06b both initial A and mid-Phase-1 invalidated B ran on retry"
                '(2 1) (list a-runs b-runs))
    (composition-dispose! comp))

  ;; F-07: composer-emit-node! defers factory-thunk strictly to Phase 2
  (let* ((mode (make-state 'a))
         (show-first? (make-state #t))
         (created-b 0)
         (created-v2 0)
         (tag (make-prompt-tag 'f07-cancel))
         (comp (make-composition)))
    (define-composable (f07-w)
      (when (state-ref show-first?)
        (emit-node (lambda () (make-tree-node 'first)) ()))
      (emit-node (lambda ()
                   (set! created-b (+ created-b 1))
                   (make-tree-node 'second))
                 ())
      (let ((m (state-ref mode)))
        (when (not (eq? m 'a))
          (emit-node (lambda ()
                       (set! created-v2 (+ created-v2 1))
                       (make-tree-node 'v2-node))
                     (((set-prop! 'm) m)))
          (cond
           ((eq? m 'throw) (error "f07 abort throw"))
           ((eq? m 'cancel)
            (let ((cbox (%eval-cleanup-box)))
              (when cbox
                (for-each (lambda (fn) (fn)) (atomic-box-swap! cbox '()))))
            (abort-to-prompt tag 'cancelled))))))
    (composition-set-content! comp (lambda () (f07-w)))
    (test-equal "F-07 initial created-b == 1" 1 created-b)
    ;; 1. Hide ungrouped sibling before 'second -> NO redundant factory call!
    (call-with-mutable-snapshot (lambda () (state-set! show-first? #f)))
    (composition-recompose! comp)
    (test-equal "F-07 hiding sibling before matched node ran factory 0 extra times" 1 created-b)
    ;; 2. Abort via exception after emit-node -> 0 Phase-1 factory calls!
    (call-with-mutable-snapshot (lambda () (state-set! mode 'throw)))
    (false-if-exception (composition-recompose! comp))
    (test-equal "F-07 Phase-1 exception invoked factory 0 times" 0 created-v2)
    ;; 3. Abort via M0.5 :cancel prompt after emit-node -> 0 Phase-1 factory calls!
    (call-with-mutable-snapshot (lambda () (state-set! mode 'cancel)))
    (let ((cbox (make-atomic-box '())))
      (parameterize ((%eval-cleanup-box cbox))
        (call-with-prompt tag
          (lambda () (composition-recompose! comp))
          (lambda (_k v) v))))
    (test-equal "F-07 Phase-1 :cancel invoked factory 0 times" 0 created-v2)
    ;; 4. Recovery commits -> factory runs exactly once in Phase 2!
    (call-with-mutable-snapshot (lambda () (state-set! mode 'ok)))
    (test-assert "F-07 recovery succeeded" (composition-recompose! comp))
    (test-equal "F-07 recovery created v2-node exactly once" 1 created-v2)
    (test-equal "F-07 recovery tree exact"
                '(root () ((second () ()) (v2-node ((m . ok)) ())))
                (tree-node->sexp (composition-root comp)))
    (test-assert "F-07 invariants intact"
                 (slot-table-check-invariants! (composition-slot-table comp)))
    (composition-dispose! comp))

  ;; F-08: Re-entrant dispose/recompose/set-content rejected in both Phase 1 and Phase 2
  (let* ((trig (make-state 0))
         (p1-errs '())
         (p2-rem-errs '())
         (p2-se-errs '())
         (comp (make-composition)))
    (composition-set-content!
     comp
     (lambda ()
       (let ((t (state-ref trig)))
         (when (= t 1)
           (set! p1-errs
                 (list (raises-assertion? (lambda () (composition-dispose! comp)))
                       (raises-assertion? (lambda () (composition-recompose! comp)))
                       (raises-assertion? (lambda () (composition-set-content! comp (lambda () #f)))))))
         (when (= t 2)
           (remember (make-remember-observer
                      #:on-remembered!
                      (lambda ()
                        (set! p2-rem-errs
                              (list (raises-assertion? (lambda () (composition-dispose! comp)))
                                    (raises-assertion? (lambda () (composition-recompose! comp)))
                                    (raises-assertion? (lambda () (composition-set-content! comp (lambda () #f)))))))))
           (side-effect
            (set! p2-se-errs
                  (list (raises-assertion? (lambda () (composition-dispose! comp)))
                        (raises-assertion? (lambda () (composition-recompose! comp)))
                        (raises-assertion? (lambda () (composition-set-content! comp (lambda () #f))))))))
         (emit-node (lambda () (make-tree-node 'reent)) (((set-prop! 't) t))))))
    (call-with-mutable-snapshot (lambda () (state-set! trig 1)))
    (test-assert "F-08 Phase-1 frame succeeded" (composition-recompose! comp))
    (test-equal "F-08 Phase-1 re-entrancy blocked for all 3 ops" '(#t #t #t) p1-errs)
    (test-equal "F-08 0 leaked readers after Phase-1 re-entrancy attempts"
                0 (slot-table-active-readers (composition-slot-table comp)))
    (test-equal "F-08 composition still alive" #f (composition-disposed? comp))
    (call-with-mutable-snapshot (lambda () (state-set! trig 2)))
    (test-assert "F-08 Phase-2 frame succeeded" (composition-recompose! comp))
    (test-equal "F-08 Phase-2 on-remembered! re-entrancy blocked" '(#t #t #t) p2-rem-errs)
    (test-equal "F-08 Phase-2 side-effect re-entrancy blocked" '(#t #t #t) p2-se-errs)
    (test-assert "F-08 normal dispose afterward succeeded" (composition-dispose! comp)))

  ;; F-09: Per-callback exception isolation & same-pass remember+forget holder routing
  ;; 1. composition-dispose! isolates throwing on-forgotten!, still resets SlotTable & Applier, re-raises
  (let* ((fgt1-ran? #f)
         (astate (make-tree-applier-state))
         (comp (make-composition #:applier-state astate)))
    (composition-set-content!
     comp
     (lambda ()
       (remember (make-remember-observer
                  #:on-forgotten! (lambda () (set! fgt1-ran? #t))))
       (remember (make-remember-observer
                  #:on-forgotten! (lambda () (error "fgt2 dispose boom"))))
       (emit-node (lambda () (make-tree-node 'n)) ())))
    (let ((threw? #f))
      (with-exception-handler
        (lambda (_ex) (set! threw? #t))
        (lambda () (composition-dispose! comp))
        #:unwind? #t)
      (test-assert "F-09 dispose re-raised observer exception" threw?))
    (test-assert "F-09 dispose still ran sibling on-forgotten!" fgt1-ran?)
    (test-assert "F-09 dispose still reset SlotTable to empty"
                 (slot-table-empty? (composition-slot-table comp)))
    (test-equal "F-09 dispose still cleared Applier children"
                '() (tree-node-children (tree-applier-root astate))))

  ;; 2. Phase-1 abort isolates throwing on-abandoned!
  (let* ((abn-events '())
         (trig (make-state 0))
         (comp (make-composition)))
    (composition-set-content!
     comp
     (lambda ()
       (when (> (state-ref trig) 0)
         (remember (make-remember-observer
                    #:on-abandoned! (lambda () (set! abn-events (cons 'abn-A abn-events)))))
         (remember (make-remember-observer
                    #:on-abandoned! (lambda ()
                                      (set! abn-events (cons 'abn-B abn-events))
                                      (error "abn-B boom"))))
         (error "phase1 boom"))
       (emit-node (lambda () (make-tree-node 'x)) ())))
    (call-with-mutable-snapshot (lambda () (state-set! trig 1)))
    (let ((caught #f))
      (with-exception-handler
        (lambda (ex)
          (set! caught (if (exception-with-irritants? ex)
                           (apply format #f (exception-message ex) (exception-irritants ex))
                           (exception-message ex))))
        (lambda () (composition-recompose! comp))
        #:unwind? #t)
      (test-equal "F-09 Phase-1 abort re-raised first abandoned exception" "abn-B boom" caught))
    (test-equal "F-09 Phase-1 abort still ran remaining on-abandoned!"
                '(abn-B abn-A) (reverse abn-events))
    (composition-dispose! comp))

  ;; 3. Phase-2 commit isolates throwing on-forgotten!, on-remembered!, and SideEffect
  (let* ((k (make-state 'k1))
         (log '())
         (comp (make-composition)))
    (define (rec! e) (set! log (cons e log)))
    (composition-set-content!
     comp
     (lambda ()
       (let ((cur (state-ref k)))
         (remember (cur)
           (make-remember-observer
            #:on-remembered! (lambda ()
                               (rec! (list 'rem1 cur))
                               (when (eq? cur 'k2) (error "rem1 boom")))
            #:on-forgotten!  (lambda () (rec! (list 'fgt1 cur)))))
         (remember (cur)
           (make-remember-observer
            #:on-remembered! (lambda () (rec! (list 'rem2 cur)))
            #:on-forgotten!  (lambda ()
                               (rec! (list 'fgt2 cur))
                               (when (eq? cur 'k1) (error "fgt2 boom")))))
         (side-effect (rec! (list 'se1 cur)) (when (eq? cur 'k2) (error "se1 boom")))
         (side-effect (rec! (list 'se2 cur)))
         (emit-node (lambda () (make-tree-node 'p2)) (((set-prop! 'k) cur))))))
    (set! log '())
    (call-with-mutable-snapshot (lambda () (state-set! k 'k2)))
    (let ((caught #f))
      (with-exception-handler
        (lambda (ex)
          (set! caught (if (exception-with-irritants? ex)
                           (apply format #f (exception-message ex) (exception-irritants ex))
                           (exception-message ex))))
        (lambda () (composition-recompose! comp))
        #:unwind? #t)
      (test-equal "F-09 Phase-2 re-raised first exception (fgt2)" "fgt2 boom" caught))
    (test-equal "F-09 Phase-2 ran all remaining forgets, remembers, and side-effects"
                '((fgt2 k1) (fgt1 k1) (rem1 k2) (rem2 k2) (se1 k2) (se2 k2))
                (reverse log))
    (composition-dispose! comp))

  ;; 4. Same-pass remember+forget holder partition + key-change reusing same observer instance
  (let ((h-same (list 'same-holder))
        (h-fgt  (list 'fgt-holder))
        (h-rem  (list 'rem-holder)))
    (call-with-values
      (lambda ()
        (partition-same-pass-remember-holders (list h-same h-rem) (list h-fgt h-same)))
      (lambda (same-abn forgets rems)
        (test-equal "F-09 partition routes identical holder to on-abandoned!"
                    (list h-same) same-abn)
        (test-equal "F-09 partition keeps disjoint forget holder"
                    (list h-fgt) forgets)
        (test-equal "F-09 partition keeps disjoint remember holder"
                    (list h-rem) rems))))
  (let* ((events '())
         (shared-obs (make-remember-observer
                      #:on-remembered! (lambda () (set! events (cons 'rem events)))
                      #:on-forgotten!  (lambda () (set! events (cons 'fgt events)))
                      #:on-abandoned!  (lambda () (set! events (cons 'abn events)))))
         (k (make-state 'k1))
         (comp (make-composition)))
    (composition-set-content!
     comp
     (lambda ()
       (remember ((state-ref k)) shared-obs)
       (emit-node (lambda () (make-tree-node 'sh)) ())))
    (set! events '())
    (call-with-mutable-snapshot (lambda () (state-set! k 'k2)))
    (composition-recompose! comp)
    (test-equal "F-09 key-change returning same observer in fresh holder fires forgotten then remembered"
                '(fgt rem) (reverse events))
    (composition-dispose! comp))

  ;; F-10: SlotTable unwind integrity, open-stack guards, splice boundary & reader/query bounds
  ;; 1. call-with-slot-writer mid-write throw with nested open groups preserves invariants!
  (let ((tbl (make-slot-table)))
    (false-if-exception
     (call-with-slot-writer
      tbl
      (lambda (w)
        (writer-start-group! w 100)
        (writer-start-group! w 200)
        (writer-end-group! w)
        (writer-start-group! w 300)
        (error "mid-write nested crash"))))
    (test-assert "F-10 writer lock released after nested crash" (not (slot-table-has-writer? tbl)))
    (test-assert "F-10 invariants valid after mid-write nested crash"
                 (slot-table-check-invariants! tbl))
    (test-equal "F-10 all 3 groups cleanly closed" 3 (slot-table-group-count tbl)))

  ;; 2. Open-stack guards, direct-child boundary checks, reader parent-end & bounds assertions
  (let ((tbl (make-slot-table))
        (src (make-slot-table)))
    (call-with-slot-writer
     src
     (lambda (sw)
       (writer-start-group! sw 99)
       (writer-end-group! sw)))
    (call-with-slot-writer
     tbl
     (lambda (w)
       (writer-start-group! w %root-group-key) ;; g=0
       (test-assert "F-10 writer-advance! forbidden while group open"
                    (raises-assertion? (lambda () (writer-advance! w 1))))
       (test-assert "F-10 writer-remove-group! forbidden while group open"
                    (raises-assertion? (lambda () (writer-remove-group! w 0))))
       (test-assert "F-10 writer-move-group! forbidden while group open"
                    (raises-assertion? (lambda () (writer-move-group! w -1 0 0))))
       (writer-start-group! w 10) ;; g=1 (size=2)
       (writer-start-group! w 11) ;; g=2 (grandchild inside g=1)
       (writer-end-group! w)
       (writer-end-group! w)
       (writer-start-group! w 20) ;; g=3 (size=1)
       (writer-end-group! w)
       (writer-end-group! w)
       (test-assert "F-10 writer-move-group! rejects grandchild splice boundary"
                    (raises-assertion? (lambda () (writer-move-group! w 0 3 2))))
       (test-assert "F-10 writer-insert-from-table! rejects grandchild splice boundary"
                    (raises-assertion? (lambda () (writer-insert-from-table! w 0 2 src 0))))))
    (test-assert "F-10 invariants intact after rejected splice ops"
                 (slot-table-check-invariants! tbl))
    (test-assert "F-10 slot-table-group-key rejects -1"
                 (raises-assertion? (lambda () (slot-table-group-key tbl -1))))
    (test-assert "F-10 slot-table-group-key rejects group-count"
                 (raises-assertion? (lambda () (slot-table-group-key tbl (slot-table-group-count tbl)))))
    (call-with-slot-reader
     tbl
     (lambda (r)
       (test-assert "F-10 reader-reposition! rejects -1"
                    (raises-assertion? (lambda () (reader-reposition! r -1))))
       (test-assert "F-10 reader-reposition! rejects gc+1"
                    (raises-assertion? (lambda () (reader-reposition! r (+ (slot-table-group-count tbl) 1)))))
       (reader-start-group! r) ;; root (g=0)
       (reader-start-group! r) ;; g=1
       (reader-start-group! r) ;; g=2 (empty, at end)
       (test-assert "F-10 reader-start-group! rejects parent-end escape"
                    (raises-assertion? (lambda () (reader-start-group! r))))
       (test-assert "F-10 reader-skip-group! rejects parent-end escape"
                    (raises-assertion? (lambda () (reader-skip-group! r))))))))

;;; ============================================================================
;;; Group 11: M2B Adversarial Medium Regressions (F-11 through F-15)
;;; ============================================================================

(test-group "m2b-adversarial-medium-regressions"
  (define (raises-assertion? thunk)
    (let ((caught #f))
      (with-exception-handler
        (lambda (ex) (set! caught (assertion-failure? ex)))
        thunk
        #:unwind? #t)
      caught))

  ;; F-11a: define-composable structural equal? skips fresh strings, lists, vectors, floats
  (let* ((trigger (make-state 0))
         (str-st  (make-state "hello"))
         (lst-st  (make-state '(1 2 3)))
         (vec-st  (make-state #(a b)))
         (flt-st  (make-state 1.5))
         (child-runs 0)
         (comp (make-composition)))
    (define-composable (f11-struct-child s l v f)
      (set! child-runs (+ child-runs 1))
      (emit-node (lambda () (make-tree-node 'sleaf))
                 (((set-prop! 's) s)
                  ((set-prop! 'l) l)
                  ((set-prop! 'v) v)
                  ((set-prop! 'f) f))))
    (define-composable (f11-struct-root)
      (let ((_t (state-ref trigger)))
        (f11-struct-child (string-copy (state-ref str-st))
                          (list-copy (state-ref lst-st))
                          (vector-copy (state-ref vec-st))
                          (+ (state-ref flt-st) 0.0))))
    (composition-set-content! comp (lambda () (f11-struct-root)))
    (test-equal "F-11a initial child runs = 1" 1 child-runs)
    ;; Recompose parent with freshly allocated structurally-equal values -> child MUST skip!
    (call-with-mutable-snapshot (lambda () (state-set! trigger 1)))
    (composition-recompose! comp)
    (test-equal "F-11a structural equal? skipped child on fresh string/list/vector/float"
                1 child-runs)
    ;; Change string structurally -> child MUST recompose!
    (call-with-mutable-snapshot (lambda () (state-set! str-st "world")))
    (composition-recompose! comp)
    (test-equal "F-11a structural change recomposed child" 2 child-runs)
    (test-equal "F-11a updated string prop"
                "world" (tree-node-prop (car (tree-node-children (composition-root comp))) 's))
    (composition-check-invariants! comp)
    (composition-dispose! comp))

  ;; F-11b: same-mask standalone child restart emits 0 OP_UPDATE_SLOT ops for closed-over params
  (let* ((tick (make-state 0))
         (seen '())
         (comp (make-composition)))
    (define-composable (f11-same-mask-child a b c)
      (let ((t (state-ref tick)))
        (side-effect (set! seen (cons (list a b c t) seen)))))
    (composition-set-content!
     comp
     (lambda ()
       (f11-same-mask-child (list 'deep 1 2) (string-copy "alpha") (vector 'x 'y))))
    (let ((ops-before (assq-ref (composition-stats comp) 'applied-ops-count)))
      (call-with-mutable-snapshot (lambda () (state-set! tick 1)))
      (composition-recompose! comp)
      (let ((ops-delta (- (assq-ref (composition-stats comp) 'applied-ops-count) ops-before)))
        (test-equal "F-11b standalone restart emitted only 1 op (side-effect), 0 OP_UPDATE_SLOT"
                    1 ops-delta)
        (test-equal "F-11b child saw updated tick with unchanged params"
                    '((deep 1 2) "alpha" #(x y) 1) (car seen))))
    (composition-check-invariants! comp)
    (composition-dispose! comp))

  ;; F-11c: call-composable across plain Scheme if branches never skips stale slot updates
  (let* ((use-dyn? (make-state #f))
         (dyn-val  (make-state "dyn-1"))
         (comp (make-composition)))
    (define-composable (f11-branch-leaf txt)
      (emit-node (lambda () (make-tree-node 'bleaf)) (((set-prop! 'txt) txt))))
    (define-composable (f11-branch-root)
      (if (state-ref use-dyn?)
          (call-composable f11-branch-leaf (state-ref dyn-val))
          (call-composable f11-branch-leaf "static-lit")))
    (composition-set-content! comp (lambda () (f11-branch-root)))
    (test-equal "F-11c initial static literal"
                "static-lit" (tree-node-prop (car (tree-node-children (composition-root comp))) 'txt))
    (call-with-mutable-snapshot (lambda () (state-set! use-dyn? #t)))
    (composition-recompose! comp)
    (test-equal "F-11c switched to dynamic value"
                "dyn-1" (tree-node-prop (car (tree-node-children (composition-root comp))) 'txt))
    (call-with-mutable-snapshot (lambda () (state-set! use-dyn? #f)))
    (composition-recompose! comp)
    (test-equal "F-11c switched back to static literal without stale skip"
                "static-lit" (tree-node-prop (car (tree-node-children (composition-root comp))) 'txt))
    (composition-check-invariants! comp)
    (composition-dispose! comp))

  ;; F-11d: >30 parameters uses structural equal?
  (let* ((trigger (make-state 0))
         (last-st (make-state "p31"))
         (runs 0)
         (comp (make-composition)))
    (define-composable (f11-gt30 p00 p01 p02 p03 p04 p05 p06 p07 p08 p09
                                 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
                                 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29
                                 p30 p31)
      (set! runs (+ runs 1))
      (emit-node (lambda () (make-tree-node 'wide))
                 (((set-prop! 'p0) p00)
                  ((set-prop! 'p31) p31))))
    (define-composable (f11-gt30-root)
      (let ((_t (state-ref trigger))
            (lv (state-ref last-st)))
        (f11-gt30 (string-copy "p00") 1 2 3 4 5 6 7 8 9
                  10 11 12 13 14 15 16 17 18 19
                  20 21 22 23 24 25 26 27 28 29
                  30 (string-copy lv))))
    (composition-set-content! comp (lambda () (f11-gt30-root)))
    (test-equal "F-11d gt30 initial runs = 1" 1 runs)
    (call-with-mutable-snapshot (lambda () (state-set! trigger 1)))
    (composition-recompose! comp)
    (test-equal "F-11d gt30 skipped on fresh structurally-equal strings" 1 runs)
    (call-with-mutable-snapshot (lambda () (state-set! last-st "p31-changed")))
    (composition-recompose! comp)
    (test-equal "F-11d gt30 recomposed on p31 structural change" 2 runs)
    (composition-check-invariants! comp)
    (composition-dispose! comp))

  ;; F-12: composer-changed? updates exact sequential user-slot index 0, 1, 2 (P8) & rejects overflow
  (let* ((a-st (make-state "a0"))
         (b-st (make-state "b0"))
         (d-st (make-state "d0"))
         (overflow? #f)
         (last-flags '())
         (comp (make-composition)))
    (define (manual-multi-slot)
      (let ((c (current-composer))
            (a (string-copy (state-ref a-st)))
            (b (string-copy (state-ref b-st)))
            (d (string-copy (state-ref d-st))))
        (let ((start-ni (composer-start-replace-group! c 91200)))
          (let ((ca (composer-changed? c a))
                (cb (composer-changed? c b))
                (cd (composer-changed? c d)))
            (set! last-flags (list ca cb cd))
            (when overflow?
              (composer-changed? c "overflow-extra")))
          (composer-end-replace-group! c start-ni))))
    (composition-set-content! comp manual-multi-slot)
    (test-equal "F-12 initial insert reports all 3 slots changed" '(#t #t #t) last-flags)
    ;; Mutate ONLY slot 0 -> must update slot 0 without clobbering slot 2!
    (call-with-mutable-snapshot (lambda () (state-set! a-st "a1")))
    (composition-recompose! comp)
    (test-equal "F-12 mutating slot 0 reports (#t #f #f)" '(#t #f #f) last-flags)
    ;; Force recompose with identical structural strings -> all 3 slots must report #f!
    (composition-invalidate-all! comp)
    (composition-recompose! comp)
    (test-equal "F-12 slot 0 persisted and slot 2 uncorrupted (#f #f #f)" '(#f #f #f) last-flags)
    ;; Mutate ONLY slot 1, then ONLY slot 2
    (call-with-mutable-snapshot (lambda () (state-set! b-st "b1")))
    (composition-recompose! comp)
    (test-equal "F-12 mutating slot 1 reports (#f #t #f)" '(#f #t #f) last-flags)
    (call-with-mutable-snapshot (lambda () (state-set! d-st "d1")))
    (composition-recompose! comp)
    (test-equal "F-12 mutating slot 2 reports (#f #f #t)" '(#f #f #t) last-flags)
    (composition-invalidate-all! comp)
    (composition-recompose! comp)
    (test-equal "F-12 all 3 slots converged (#f #f #f)" '(#f #f #f) last-flags)
    ;; Verify reading a 4th slot raises assertion error and rolls back cleanly!
    (set! overflow? #t)
    (composition-invalidate-all! comp)
    (test-assert "F-12 composer-changed? past user-slot end raises assertion"
                 (raises-assertion? (lambda () (composition-recompose! comp))))
    (set! overflow? #f)
    (composition-recompose! comp)
    (composition-check-invariants! comp)
    (composition-dispose! comp))

  ;; F-13a: source-less eval-expanded macros outside define-composable get distinct site keys
  (let* ((tick (make-state 0))
         (comp (make-composition))
         (sourceless-fn
          (eval `(lambda ()
                   (let* ((_t (state-ref ,tick))
                          (r1 (remember 'first-val))
                          (r2 (remember 'second-val))
                          (br (composable-if #t 'yes 'no)))
                     (emit-node (lambda () (make-tree-node 'sl))
                                (((set-prop! 'res) (list r1 r2 br))))))
                (current-module))))
    (composition-set-content! comp sourceless-fn)
    (let* ((tbl (composition-slot-table comp))
           ;; Group 0 = root; groups 1 and 2 are the two sibling remember groups.
           (k1 (slot-table-group-key tbl 1))
           (k2 (slot-table-group-key tbl 2)))
      (test-assert "F-13a sourceless remember sites received distinct group keys"
                   (not (= k1 k2)))
      (test-equal "F-13a sourceless remember values preserved on mount"
                  '(first-val second-val yes)
                  (tree-node-prop (car (tree-node-children (composition-root comp))) 'res)))
    (call-with-mutable-snapshot (lambda () (state-set! tick 1)))
    (composition-recompose! comp)
    (test-equal "F-13a sourceless remember values preserved after recompose"
                '(first-val second-val yes)
                (tree-node-prop (car (tree-node-children (composition-root comp))) 'res))
    (composition-check-invariants! comp)
    (composition-dispose! comp))

  ;; F-13b: %applier-contract move! post-removal splice convention (forward/backward, count 1 & 2)
  (let ((move-fn (contract-ref %tree-applier 'move!))
        (ins-fn  (contract-ref %tree-applier 'insert-bottom-up!)))
    (define (test-move from to count)
      (let ((st (make-tree-applier-state)))
        (for-each (lambda (i tag) (ins-fn st i (make-tree-node tag)))
                  '(0 1 2 3 4) '(a b c d e))
        (move-fn st from to count)
        (map tree-node-tag (tree-node-children (tree-applier-root st)))))
    (test-equal "F-13b move! forward count=1 (1 -> 3)" '(a c d b e) (test-move 1 3 1))
    (test-equal "F-13b move! backward count=1 (3 -> 1)" '(a d b c e) (test-move 3 1 1))
    (test-equal "F-13b move! forward count=2 (0 -> 2)" '(c d a b e) (test-move 0 2 2))
    (test-equal "F-13b move! backward count=2 (3 -> 0)" '(d e a b c) (test-move 3 0 2)))

  ;; F-14a: close-slot-writer! normalizes gaps to end (even after mid-table edits & manual unclosed close)
  (let ((tbl (make-slot-table)))
    (call-with-slot-writer
     tbl
     (lambda (w)
       (writer-start-group! w %root-group-key #:aux 'r-aux)
       (writer-start-node-group! w 'n1 #:object-key 'k1)
       (writer-append-slot! w 's1)
       (writer-end-group! w)
       (writer-start-node-group! w 'n2 #:object-key 'k2)
       (writer-append-slot! w 's2)
       (writer-end-group! w)
       (writer-start-node-group! w 'n3 #:object-key 'k3)
       (writer-append-slot! w 's3)
       (writer-end-group! w)
       (writer-end-group! w)))
    ;; Mid-table removal leaves writer gap in the middle until close-slot-writer! normalizes it!
    (call-with-slot-writer
     tbl
     (lambda (w)
       (writer-remove-group! w 2)))
    (test-assert "F-14a invariants (including gap-at-end) hold after mid-table remove"
                 (slot-table-check-invariants! tbl))
    (call-with-slot-reader
     tbl
     (lambda (r)
       (test-equal "F-14a branchless reader reads root aux" 'r-aux (reader-group-aux r 0))
       (test-equal "F-14a branchless reader reads post-removal n3 key & slot"
                   '(k3 n3 s3)
                   (list (reader-group-object-key r 2)
                         (reader-group-node r 2)
                         (reader-user-slot-at r 2 0)))))
    ;; Manual close-slot-writer! with unclosed open group still raises AND normalizes table!
    (let ((w (open-slot-writer tbl)))
      (writer-start-group! w 777)
      (test-assert "F-14a manual close-slot-writer! with open group raises assertion"
                   (raises-assertion? (lambda () (close-slot-writer! w))))
      (test-assert "F-14a table remains invariant-clean with normalized gaps after failed manual close"
                   (slot-table-check-invariants! tbl))))

  ;; F-14a-zero-gap: full-capacity (gl == 0, sgl == 0) gap moves preserve every anchor & slot!
  (let ((tbl (make-slot-table #:initial-groups 4 #:initial-slots 4)))
    (call-with-slot-writer
     tbl
     (lambda (w)
       (writer-start-group! w %root-group-key #:aux 'root-aux) ;; g=0, slot 0
       (writer-start-group! w 10) (writer-append-slot! w 'slot-A) (writer-end-group! w) ;; g=1, slot 1
       (writer-start-group! w 20) (writer-append-slot! w 'slot-B) (writer-end-group! w) ;; g=2, slot 2
       (writer-start-group! w 30) (writer-append-slot! w 'slot-C) (writer-end-group! w) ;; g=3, slot 3
       (writer-end-group! w)))
    ;; Now gc == gcap == 4 (gl == 0) and sc == scap == 4 (sgl == 0)!
    (let ((a0 (slot-table-anchor tbl 0))
          (a1 (slot-table-anchor tbl 1))
          (a2 (slot-table-anchor tbl 2))
          (a3 (slot-table-anchor tbl 3)))
      (call-with-slot-writer
       tbl
       (lambda (w)
         (writer-move-group! w 0 3 1)
         (writer-move-group! w 0 1 4)))
      (test-assert "F-14a zero-gap invariants hold after full-buffer moves"
                   (slot-table-check-invariants! tbl))
      (test-equal "F-14a zero-gap all 4 anchors survived intact"
                  '(0 1 2 3)
                  (map (lambda (a) (slot-anchor->group-index tbl a)) (list a0 a1 a2 a3)))
      (test-equal "F-14a zero-gap all 4 slots survived intact"
                  '(root-aux slot-A slot-B slot-C)
                  (list (slot-table-group-aux tbl 0)
                        (slot-table-group-user-slot-at tbl 1 0)
                        (slot-table-group-user-slot-at tbl 2 0)
                        (slot-table-group-user-slot-at tbl 3 0)))))

  ;; F-14b: ChangeList OP_APPLIER_DOWN / OP_UPS adjacent cancellation
  (let ((cl (make-change-list)))
    (emit-applier-down! cl (make-tree-node 'x))
    (emit-ups! cl 1)
    (test-equal "F-14b down! + up! cancels to 0 ops" 0 (change-list-op-count cl))
    (emit-applier-down! cl (make-tree-node 'a))
    (emit-applier-down! cl (make-tree-node 'b))
    (emit-ups! cl 3)
    (test-equal "F-14b 2x down! + 3x up! simplifies to single (ups 1 0 0)"
                '((ups 1 0 0)) (change-list->ops-summary cl))
    (emit-ups! cl 2)
    (test-equal "F-14b subsequent ups coalesces to (ups 3 0 0)"
                '((ups 3 0 0)) (change-list->ops-summary cl)))

  ;; F-15: composition-check-invariants! lifecycle checks & tamper detection
  (let ((comp (make-composition)))
    (test-assert "F-15 fresh unmounted composition passes invariants"
                 (composition-check-invariants! comp))
    (composition-set-content!
     comp
     (lambda ()
       (emit-node (lambda () (make-tree-node 'box)) ()
         (emit-node (lambda () (make-tree-node 'child)) ()))))
    (test-assert "F-15 mounted composition passes invariants"
                 (composition-check-invariants! comp))
    ;; Intentionally tamper with %tree-applier root children out of band -> must fail!
    (let* ((root (composition-root comp))
           (orig (tree-node-children root)))
      (set-tree-node-children! root '())
      (test-assert "F-15 tampered tree-applier children detected by composition-check-invariants!"
                   (raises-assertion? (lambda () (composition-check-invariants! comp))))
      (set-tree-node-children! root orig)
      (test-assert "F-15 restored children pass invariants again"
                   (composition-check-invariants! comp)))
    (composition-dispose! comp)
    (test-assert "F-15 disposed composition passes invariants"
                 (composition-check-invariants! comp))))

;;; ============================================================================
;;; Group 12: M2C-2 Step 1 — SubcomposeLayout Lifecycle Hooks
;;; ============================================================================

(test-group "m2c2-step1-subcompose-lifecycle-hooks"
  (define (raises-assertion? thunk)
    (let ((caught #f))
      (with-exception-handler
        (lambda (ex) (set! caught (assertion-failure? ex)))
        thunk
        #:unwind? #t)
      caught))

  ;; 1. slot-table-set-group-user-slot-at! bounds, active reader/writer guards & O(1) update
  (let ((tbl (make-slot-table)))
    (call-with-slot-writer
     tbl
     (lambda (w)
       (writer-start-group! w %root-group-key #:aux 'root)
       (writer-append-slot! w 'u0)
       (writer-append-slot! w 'u1)
       (test-assert "set-user-slot rejects active writer"
                    (raises-assertion? (lambda () (slot-table-set-group-user-slot-at! tbl 0 0 'x))))
       (writer-end-group! w)))
    (call-with-slot-reader
     tbl
     (lambda (_r)
       (test-assert "set-user-slot rejects active reader"
                    (raises-assertion? (lambda () (slot-table-set-group-user-slot-at! tbl 0 0 'x))))))
    (test-assert "set-user-slot rejects negative index"
                 (raises-assertion? (lambda () (slot-table-set-group-user-slot-at! tbl 0 -1 'x))))
    (test-assert "set-user-slot rejects out-of-bounds index"
                 (raises-assertion? (lambda () (slot-table-set-group-user-slot-at! tbl 0 2 'x))))
    (slot-table-set-group-user-slot-at! tbl 0 1 'u1-updated)
    (test-equal "set-user-slot updated slot 1 and kept slot 0"
                '(u0 u1-updated)
                (list (slot-table-group-user-slot-at tbl 0 0)
                      (slot-table-group-user-slot-at tbl 0 1)))
    (test-assert "slot-table invariants hold after set-user-slot"
                 (slot-table-check-invariants! tbl)))

  ;; 2. Cross-composition CompositionLocal inheritance (static, dynamic, #f, nested, 2-level)
  (let* ((dyn-theme (make-composition-local (lambda () 'def-theme) #:name 'dyn-theme))
         (stat-mode (make-static-composition-local (lambda () 'def-mode) #:name 'stat-mode))
         (flag-loc  (make-composition-local (lambda () 'def-flag) #:name 'flag-loc))
         (theme-st  (make-state 'dark))
         (mode-st   (make-state 'normal))
         (flag-st   (make-state #f))
         (parent    (make-composition))
         (child     (make-composition))
         (gchild    (make-composition))
         (empty-snap #f)
         (captured-snap #f)
         (gchild-snap #f))
    (composition-set-content!
     parent
     (lambda ()
       (set! empty-snap (composer-capture-locals-snapshot (current-composer)))
       (with-composition-locals ((dyn-theme (state-ref theme-st))
                                 (stat-mode (state-ref mode-st))
                                 (flag-loc  (state-ref flag-st)))
         (set! captured-snap (composer-capture-locals-snapshot (current-composer)))
         (emit-node (lambda () (make-tree-node 'host)) ()))))
    (test-assert "empty locals snapshot is empty <sumtree-map>"
                 (and (sumtree-map? empty-snap) (sumtree-map-empty? empty-snap)))
    (test-assert "parent locals snapshot is non-empty <sumtree-map>"
                 (and (sumtree-map? captured-snap) (= (sumtree-map-size captured-snap) 3)))
    (test-assert "parent-locals initially empty"
                 (sumtree-map-empty? (composition-parent-locals child)))
    (composition-set-parent-locals! child captured-snap)
    (test-assert "set-parent-locals! rejects non-sumtree-map"
                 (raises-assertion? (lambda () (composition-set-parent-locals! child '((a . 1))))))

    (define-composable (step1-child-leaf)
      (emit-node (lambda () (make-tree-node 'cleaf))
                 (((set-prop! 'theme) (current-composition-local dyn-theme))
                  ((set-prop! 'mode)  (current-composition-local stat-mode))
                  ((set-prop! 'flag)  (current-composition-local flag-loc)))))

    (composition-set-content!
     child
     (lambda ()
       (step1-child-leaf)
       (with-composition-locals ((stat-mode 'child-override))
         (set! gchild-snap (composer-capture-locals-snapshot (current-composer)))
         (emit-node (lambda () (make-tree-node 'nested-wrap)) ()
           (step1-child-leaf)))))
    (composition-set-parent-locals! gchild gchild-snap)
    (composition-set-content!
     gchild
     (lambda ()
       (emit-node (lambda () (make-tree-node 'gleaf))
                  (((set-prop! 'theme) (current-composition-local dyn-theme))
                   ((set-prop! 'mode)  (current-composition-local stat-mode))
                   ((set-prop! 'flag)  (current-composition-local flag-loc))))))
    (test-equal "child inherited static, dynamic & #f locals and merged nested override"
                '(root ()
                   ((cleaf ((flag . #f) (mode . normal) (theme . dark)) ())
                    (nested-wrap ()
                      ((cleaf ((flag . #f) (mode . child-override) (theme . dark)) ())))))
                (tree-node->sexp (composition-root child)))
    (test-equal "grandchild inherited merged child locals"
                '(root () ((gleaf ((flag . #f) (mode . child-override) (theme . dark)) ())))
                (tree-node->sexp (composition-root gchild)))

    ;; Mutate dynamic local in parent -> host scope re-captures -> propagates to child & grandchild!
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! theme-st 'solarized)
       (state-set! flag-st #t)))
    (test-assert "parent recomposed on dynamic local change" (composition-recompose! parent))
    (composition-set-parent-locals! child captured-snap)
    (test-assert "child recomposed after parent locals update" (composition-recompose! child))
    (composition-set-parent-locals! gchild gchild-snap)
    (test-assert "grandchild recomposed after child locals update" (composition-recompose! gchild))
    (test-equal "child propagated dynamic update through nested provider"
                '(root ()
                   ((cleaf ((flag . #t) (mode . normal) (theme . solarized)) ())
                    (nested-wrap ()
                      ((cleaf ((flag . #t) (mode . child-override) (theme . solarized)) ())))))
                (tree-node->sexp (composition-root child)))
    (test-equal "grandchild propagated dynamic update"
                '(root () ((gleaf ((flag . #t) (mode . child-override) (theme . solarized)) ())))
                (tree-node->sexp (composition-root gchild)))
    (composition-check-invariants! parent)
    (composition-check-invariants! child)
    (composition-check-invariants! gchild)
    (composition-dispose! gchild)
    (composition-dispose! child)
    (composition-dispose! parent))

  ;; 3. composition-deactivate! lifecycle: LIFO forgets, immunity, idempotence, invariants & dispose
  (let* ((events '())
         (dirty-hits '())
         (count-st (make-state 1))
         (layout-st (make-state 10))
         (draw-st (make-state 100))
         (loc (make-static-composition-local (lambda () 'a) #:name 'deact-loc))
         (comp (make-composition #:on-dirty! (lambda (ph) (set! dirty-hits (cons ph dirty-hits))))))
    (define (log! ev) (set! events (cons ev events)))
    (composition-set-content!
     comp
     (lambda ()
       (let ((_c (state-ref count-st)))
         (remember
          (make-remember-observer
           #:on-remembered! (lambda () (log! 'rem-obs))
           #:on-forgotten!  (lambda () (log! 'fgt-obs))))
         (disposable-effect ()
           (log! 'enter-const)
           (lambda () (log! 'exit-const)))
         (disposable-effect ('k1)
           (log! 'enter-keyed)
           (lambda () (log! 'exit-keyed)))
         (emit-node (lambda () (make-tree-node 'droot)) ()))))
    ;; Register synthetic 'layout and 'draw observations on comp's fobs (mirrors Step 3).
    (let ((fobs (composition-frame-observer comp)))
      (frame-observer-observe-layout! fobs 'lay-scope (lambda () (state-ref layout-st)))
      (frame-observer-observe-draw! fobs 'drw-scope (lambda () (state-ref draw-st))))
    (test-equal "deactivate test initial mount events"
                '(rem-obs enter-const enter-keyed) (reverse events))
    (set! events '())
    (set! dirty-hits '())
    (test-assert "composition starts active" (not (composition-deactivated? comp)))
    (test-assert "first composition-deactivate! returns #t" (composition-deactivate! comp))
    (test-assert "composition-deactivated? is now #t" (composition-deactivated? comp))
    (test-equal "deactivate fires on-forgotten! in reverse LIFO order"
                '(exit-keyed exit-const fgt-obs) (reverse events))
    (test-assert "deactivated composition passes invariants" (composition-check-invariants! comp))

    ;; Immunity to MVCC writes across all 3 phases, manual invalidate, parent-locals & recompose!
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! count-st 2)
       (state-set! layout-st 20)
       (state-set! draw-st 200)))
    (snapshot-send-apply-notifications!)
    (recompose-scope-invalidate! (composition-root-scope comp))
    (composition-set-parent-locals! comp (sumtree-map-insert (make-sumtree-map <) (composition-local-id loc) 'b))
    (test-equal "deactivated composition fired 0 on-dirty! notifications" '() dirty-hits)
    (test-assert "deactivated composition-has-pending-work? is #f"
                 (not (composition-has-pending-work? comp)))
    (test-assert "deactivated composition-peek-pending-work? is #f"
                 (not (composition-peek-pending-work? comp)))
    (test-assert "deactivated composition-recompose! returns #f"
                 (not (composition-recompose! comp)))
    (test-assert "deactivated composition still passes invariants" (composition-check-invariants! comp))

    ;; Idempotence of repeat deactivate! and deactivate! -> dispose! (0 double-forgets!)
    (set! events '())
    (test-assert "repeat composition-deactivate! returns #f" (not (composition-deactivate! comp)))
    (test-equal "repeat deactivate! fires 0 callbacks" '() events)
    (composition-dispose! comp)
    (test-assert "disposed composition is no longer deactivated?" (not (composition-deactivated? comp)))
    (test-equal "dispose after deactivate! fires 0 double-forgets" '() events)
    (test-assert "disposed composition passes invariants" (composition-check-invariants! comp)))

  ;; 3b. Deterministic Fibers LaunchedEffect cancellation on deactivate!
  (call-with-seed-iterations
   "compose-launched-effect-deactivate"
   (lambda (seed _iter)
     (let ((res
            (run-deterministic-fibers
             seed
             (lambda (progress!)
               (let* ((ops-mod (resolve-interface '(fibers operations)))
                      (ch-mod (resolve-interface '(fibers channels)))
                      (perform-op (module-ref ops-mod 'perform-operation))
                      (make-channel (module-ref ch-mod 'make-channel))
                      (put-message (module-ref ch-mod 'put-message))
                      (get-message (module-ref ch-mod 'get-message))
                      (started-ch (make-channel))
                      (cancelled-ch (make-channel))
                      (comp (make-composition)))
                 (composition-set-content!
                  comp
                  (lambda ()
                    (launched-effect ()
                      (lambda (tok)
                        (put-message started-ch 's1)
                        (progress!)
                        (perform-op (effect-cancel-operation tok))
                        (put-message cancelled-ch 'c1)))
                    (emit-node (lambda () (make-tree-node 'le-host)) ())))
                 (let ((s1 (get-message started-ch)))
                   (progress!)
                   (composition-deactivate! comp)
                   (let ((c1 (get-message cancelled-ch)))
                     (composition-dispose! comp)
                     (list s1 c1))))))))
       (test-equal "LaunchedEffect cancelled cleanly on composition-deactivate!"
                   '(s1 c1) res))))

  ;; 4. In-place reactivation & composition-set-content-with-reuse! (eq? node preservation, INV-LAY3)
  (let* ((events '())
         (updater-calls 0)
         (reusing-seen '())
         (dyn-val (make-state 'v1))
         (rem-gen 0)
         (last-rem #f)
         (comp (make-composition)))
    (define (log! ev) (set! events (cons ev events)))
    (define (counting-prop key)
      (lambda (node val)
        (set! updater-calls (+ updater-calls 1))
        (set-tree-node-prop! node key val)))
    (define-composable (reuse-item label)
      (let ((r (remember
                (begin
                  (set! rem-gen (+ rem-gen 1))
                  (cons 'gen rem-gen)))))
        (set! last-rem r)
        (disposable-effect ()
          (log! (list 'enter (cdr r)))
          (lambda () (log! (list 'exit (cdr r)))))
        (emit-node (lambda () (make-tree-node 'item))
                   (((counting-prop 'label) label)
                    ((set-prop! 'dyn) (state-ref dyn-val))))))
    (define-composable (reuse-outer lbl show-extra?)
      (emit-node (lambda () (make-tree-node 'outer)) ()
        (reuse-item lbl)
        (composable-if show-extra?
          (begin
            (disposable-effect ('extra)
              (log! 'enter-extra)
              (lambda () (log! 'exit-extra)))
            (emit-node (lambda () (make-tree-node 'extra-node)) ())))))
    (define* (make-body lbl #:optional (show-extra? #f))
      (lambda ()
        (set! reusing-seen (cons (composer-reusing? (current-composer)) reusing-seen))
        (reuse-outer lbl show-extra?)))

    (composition-set-content! comp (make-body "same-label"))
    (let* ((root (composition-root comp))
           (outer-1 (car (tree-node-children root)))
           (item-1 (car (tree-node-children outer-1)))
           (rem-1 last-rem))
      (test-equal "initial reusing? is #f" '(#f) reusing-seen)
      (test-equal "initial updater-calls = 1" 1 updater-calls)
      (test-equal "initial rem-gen = 1" '(gen . 1) rem-1)

      ;; Deactivate -> reactivate with SAME prop label & SAME composable arg!
      (set! events '())
      (set! reusing-seen '())
      (set! updater-calls 0)
      (composition-deactivate! comp)
      (test-equal "deactivate exit gen 1" '((exit 1)) events)
      (composition-set-content! comp (make-body "same-label"))
      (let* ((outer-2 (car (tree-node-children root)))
             (item-2 (car (tree-node-children outer-2)))
             (rem-2 last-rem))
        (test-assert "reactivation preserved eq? outer <tree-node>" (eq? outer-1 outer-2))
        (test-assert "reactivation preserved eq? item <tree-node>" (eq? item-1 item-2))
        (test-equal "reactivation saw composer-reusing? = #t" '(#t) reusing-seen)
        (test-assert "composer-reusing? is #f when idle" (not (composer-reusing? (composition-composer comp))))
        (test-equal "reactivation re-ran updater even for equal? prop" 1 updater-calls)
        (test-equal "reactivation freshly re-initialized remember" '(gen . 2) rem-2)
        (test-equal "reactivation re-entered ()-keyed disposable-effect" '((enter 2) (exit 1)) events)
        (test-assert "reactivated composition passes invariants" (composition-check-invariants! comp))

        ;; MVCC reactivity is restored after reactivation!
        (call-with-mutable-snapshot (lambda () (state-set! dyn-val 'v2)))
        (test-assert "reactivated composition responds to MVCC writes" (composition-recompose! comp))
        (test-equal "reactivated prop updated by MVCC" 'v2 (tree-node-prop item-2 'dyn))

        ;; Direct active -> reused rebinding via composition-set-content-with-reuse!
        (set! events '())
        (set! reusing-seen '())
        (composition-set-content-with-reuse! comp (make-body "updated-label"))
        (let* ((outer-3 (car (tree-node-children root)))
               (item-3 (car (tree-node-children outer-3))))
          (test-assert "with-reuse! preserved eq? outer" (eq? outer-1 outer-3))
          (test-assert "with-reuse! preserved eq? item" (eq? item-1 item-3))
          (test-equal "with-reuse! saw reusing? = #t" '(#t) reusing-seen)
          (test-equal "with-reuse! updated label" "updated-label" (tree-node-prop item-3 'label))
          (test-equal "with-reuse! ran exit-2 then enter-3" '((exit 2) (enter 3)) (reverse events)))

        ;; Structural reconciliation on reactivation: 1 child -> 2 children -> 1 child (0 double-forgets)
        (set! events '())
        (composition-deactivate! comp)
        (test-equal "deactivate before structural grow exited gen 3" '((exit 3)) events)
        (set! events '())
        (composition-set-content! comp (make-body "first" #t))
        (let* ((outer-4 (car (tree-node-children root)))
               (item-4 (car (tree-node-children outer-4))))
          (test-assert "structural grow reactivation preserved eq? outer" (eq? outer-1 outer-4))
          (test-assert "structural grow reactivation preserved eq? item" (eq? item-1 item-4))
          (test-equal "structural grow tree length = 2" 2 (length (tree-node-children outer-4)))
          (test-assert "structural grow passes invariants" (composition-check-invariants! comp)))
        (set! events '())
        (composition-deactivate! comp)
        (test-equal "deactivate after grow exited extra then gen 4 LIFO"
                    '(exit-extra (exit 4)) (reverse events))
        (set! events '())
        (composition-set-content! comp (make-body "shrunk"))
        (let* ((outer-5 (car (tree-node-children root)))
               (item-5 (car (tree-node-children outer-5))))
          (test-assert "structural shrink reactivation preserved eq? outer" (eq? outer-1 outer-5))
          (test-assert "structural shrink reactivation preserved eq? item" (eq? item-1 item-5))
          (test-equal "structural shrink tree length = 1" 1 (length (tree-node-children outer-5)))
          (test-equal "structural shrink fired only enter 5 (0 double-forgets)"
                      '((enter 5)) events)
          (test-assert "structural shrink passes invariants" (composition-check-invariants! comp)))))
    (composition-dispose! comp))

  ;; 5. Phase-1 exception rollback during reactivation restores valid deactivated state
  (let* ((events '())
         (comp (make-composition)))
    (define (log! ev) (set! events (cons ev events)))
    (define-composable (rollback-body v fail?)
      (if fail?
          (begin
            (remember (make-remember-observer
                       #:on-remembered! (lambda () (log! 'rem-bad-1))
                       #:on-abandoned!  (lambda () (log! 'abn-bad-1))))
            (remember (make-remember-observer
                       #:on-remembered! (lambda () (log! 'rem-bad-2))
                       #:on-abandoned!  (lambda () (log! 'abn-bad-2)))))
          (remember (make-remember-observer #:on-forgotten! (lambda () (log! 'fgt-orig)))))
      (emit-node (lambda () (make-tree-node 'orig-outer)) ()
        (emit-node (lambda () (make-tree-node 'orig-leaf)) (((set-prop! 'v) v)))
        (when fail?
          (error "reactivation phase1 boom"))))
    (composition-set-content! comp (lambda () (rollback-body 1 #f)))
    (let* ((orig-outer (car (tree-node-children (composition-root comp))))
           (orig-leaf (car (tree-node-children orig-outer)))
           (orig-sexp (tree-node->sexp (composition-root comp))))
      (composition-deactivate! comp)
      (test-equal "rollback test deactivated cleanly" '(fgt-orig) events)
      (set! events '())
      (let ((threw? #f))
        (with-exception-handler
          (lambda (_ex) (set! threw? #t))
          (lambda ()
            (composition-set-content! comp (lambda () (rollback-body 2 #t))))
          #:unwind? #t)
        (test-assert "reactivation exception propagated" threw?))
      (test-equal "failed reactivation fired on-abandoned! LIFO"
                  '(abn-bad-2 abn-bad-1) (reverse events))
      (test-assert "failed reactivation rolled back to deactivated?"
                   (composition-deactivated? comp))
      (test-assert "failed reactivation stopped frame-observer"
                   (not (frame-observer-running? (composition-frame-observer comp))))
      (test-assert "failed reactivation left no pending work"
                   (not (composition-has-pending-work? comp)))
      (test-equal "failed reactivation left Applier tree untouched"
                  orig-sexp (tree-node->sexp (composition-root comp)))
      (test-assert "failed reactivation left composition invariant-clean"
                   (composition-check-invariants! comp))

      ;; Subsequent clean reactivation succeeds and still preserves eq? nodes!
      (composition-set-content! comp (lambda () (rollback-body 99 #f)))
      (let* ((new-outer (car (tree-node-children (composition-root comp))))
             (new-leaf (car (tree-node-children new-outer))))
        (test-assert "clean retry preserved eq? outer" (eq? orig-outer new-outer))
        (test-assert "clean retry preserved eq? leaf" (eq? orig-leaf new-leaf))
        (test-equal "clean retry updated prop" 99 (tree-node-prop new-leaf 'v))
        (test-assert "clean retry passes invariants" (composition-check-invariants! comp))))
    (composition-dispose! comp))

  ;; 5b. Post-commit Phase-2 exception during reactivation keeps active committed state
  (let* ((rem-ran? #f)
         (comp (make-composition)))
    (define-composable (p2-react-body boom?)
      (remember (make-remember-observer
                 #:on-remembered! (lambda ()
                                    (set! rem-ran? #t)
                                    (when boom? (error "post-commit boom")))))
      (emit-node (lambda () (make-tree-node 'p2-node)) ()))
    (composition-set-content! comp (lambda () (p2-react-body #f)))
    (let ((orig-node (car (tree-node-children (composition-root comp)))))
      (composition-deactivate! comp)
      (set! rem-ran? #f)
      (let ((threw? #f))
        (with-exception-handler
          (lambda (_ex) (set! threw? #t))
          (lambda () (composition-set-content! comp (lambda () (p2-react-body #t))))
          #:unwind? #t)
        (test-assert "Phase-2 reactivation exception propagated" threw?))
      (test-assert "Phase-2 reactivation ran on-remembered!" rem-ran?)
      (test-assert "Phase-2 reactivation stayed active (not deactivated)"
                   (not (composition-deactivated? comp)))
      (test-assert "Phase-2 reactivation preserved eq? node"
                   (eq? orig-node (car (tree-node-children (composition-root comp)))))
      (test-assert "Phase-2 reactivation passed invariants"
                   (composition-check-invariants! comp)))
    (composition-dispose! comp))

  ;; 6. Invariant checker detects tampered non-empty remember group slot while deactivated
  (let ((comp (make-composition)))
    (composition-set-content!
     comp
     (lambda ()
       (remember 'secret-value)
       (emit-node (lambda () (make-tree-node 't)) ())))
    (composition-deactivate! comp)
    (let ((tbl (composition-slot-table comp)))
      (let lp ((g 0))
        (when (< g (slot-table-group-count tbl))
          (if (and (slot-table-group-has-aux? tbl g)
                   (> (slot-table-group-user-slot-count tbl g) 0)
                   (slot-empty? (slot-table-group-user-slot-at tbl g 0)))
              (begin
                (slot-table-set-group-user-slot-at! tbl g 0 'leaked)
                (test-assert "invariant checker catches non-empty remember slot when deactivated"
                             (raises-assertion? (lambda () (composition-check-invariants! comp))))
                (slot-table-set-group-user-slot-at! tbl g 0 %slot-empty)
                (test-assert "invariant checker passes after re-scrubbing"
                             (composition-check-invariants! comp)))
              (lp (+ g 1))))))
    (composition-dispose! comp))

  ;; 7. F-14e: composition-deactivate! stops fobs BEFORE flushing pending global writes
  (let* ((st (make-state 'v0))
         (dirty-hits '())
         (comp (make-composition #:on-dirty! (lambda (ph) (set! dirty-hits (cons ph dirty-hits))))))
    (composition-set-content!
     comp
     (lambda ()
       (let ((_v (state-ref st)))
         (emit-node (lambda () (make-tree-node 'f14e)) ()))))
    (set! dirty-hits '())
    ;; Bare global write leaves pending notification unflushed until deactivate!
    (state-set! st 'v1)
    (test-assert "F-14e global snapshot has pending change before deactivate!"
                 (snapshot-has-pending-changes? (global-snapshot)))
    (composition-deactivate! comp)
    (test-equal "F-14e composition-deactivate! fired 0 on-dirty! callbacks" '() dirty-hits)
    (composition-dispose! comp)))

(finish-test-suite! "guixmacs-compose-runtime")
