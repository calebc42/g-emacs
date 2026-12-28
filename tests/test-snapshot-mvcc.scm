;;; guixmacs --- SRFI-64 unit, zero-alloc, ddmin oracle & Fibers tests for Snapshot MVCC (M2A)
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
             (guixmacs env)
             (guixmacs image)
             (guixmacs buffer)
             (guixmacs display-map)
             (guixmacs compose snapshot))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-snapshot-mvcc.scm"))
                "/test-support.scm"))

(define (compiled-snapshot-proc? proc)
  (and (program? proc)
       (let ((src (program-source proc 0)))
         (and src
              (let ((file (source:file src)))
                (and (string? file)
                     (string-suffix? "snapshot.scm" file)))))))

(define %snapshot-compiled?
  (and (compiled-snapshot-proc? snapshot-id-set-has?)
       (compiled-snapshot-proc? state-ref)))

(test-begin "guixmacs-snapshot-mvcc")

;;; ============================================================================
;;; Group 1: Zero-Bignum 128-Bit <snapshot-id-set> Boundaries & 0-Alloc Lookup
;;; ============================================================================

(test-group "snapshot-id-set"
  (test-assert "empty set predicate" (snapshot-id-set-empty? %empty-snapshot-id-set))
  (test-equal "empty set lowest is #f" #f (snapshot-id-set-lowest %empty-snapshot-id-set))
  (test-equal "empty set list is ()" '() (snapshot-id-set->list %empty-snapshot-id-set))
  (test-equal "empty set has? 1 is #f" #f (snapshot-id-set-has? %empty-snapshot-id-set 1))
  (test-equal "empty set has? 0 is #f" #f (snapshot-id-set-has? %empty-snapshot-id-set 0))
  (test-assert "set rejects non-positive id"
               (raises-assertion? (lambda () (snapshot-id-set-set %empty-snapshot-id-set 0))))

  ;; Boundary bits across 32/64/96/128/256/1000 triggering upward window slide & below s64vector
  (let* ((bounds '(1 31 32 33 63 64 95 96 127 128 129 255 256 1000))
         (s (fold (lambda (id acc) (snapshot-id-set-set acc id))
                  %empty-snapshot-id-set
                  bounds)))
    (test-equal "all boundary bits preserved in ascending order"
                bounds (snapshot-id-set->list s))
    (test-equal "lowest across below s64vector is 1" 1 (snapshot-id-set-lowest s))
    (for-each (lambda (id)
                (test-assert (format #f "has boundary id ~a" id)
                             (snapshot-id-set-has? s id)))
              bounds)
    (for-each (lambda (id)
                (test-equal (format #f "absent neighbor ~a" id)
                            #f (snapshot-id-set-has? s id)))
              '(2 30 34 62 65 94 97 126 130 254 257 999 1001))
    ;; Idempotent set & clear preserve eq?
    (test-assert "idempotent set returns eq?" (eq? s (snapshot-id-set-set s 128)))
    (test-assert "idempotent clear returns eq?" (eq? s (snapshot-id-set-clear s 777)))
    ;; Insert out-of-order ID below window
    (let ((s2 (snapshot-id-set-set s 17)))
      (test-assert "inserted below-window id 17 present" (snapshot-id-set-has? s2 17))
      (test-equal "lowest still 1" 1 (snapshot-id-set-lowest s2))
      (test-equal "clearing 1 advances lowest to 17"
                  17 (snapshot-id-set-lowest (snapshot-id-set-clear s2 1))))
    ;; Clear all returns canonical empty
    (let ((cleared (fold (lambda (id acc) (snapshot-id-set-clear acc id)) s bounds)))
      (test-assert "cleared set is empty" (snapshot-id-set-empty? cleared))
      (test-equal "cleared set lowest is #f" #f (snapshot-id-set-lowest cleared)))
    ;; Set algebra: or & and-not
    (let* ((a (fold (lambda (id acc) (snapshot-id-set-set acc id))
                    %empty-snapshot-id-set '(3 32 64 200 500)))
           (b (fold (lambda (id acc) (snapshot-id-set-set acc id))
                    %empty-snapshot-id-set '(1 32 95 200 700)))
           (u (snapshot-id-set-or a b))
           (d (snapshot-id-set-and-not a b)))
      (test-equal "or produces exact sorted union" '(1 3 32 64 95 200 500 700)
                  (snapshot-id-set->list u))
      (test-equal "and-not produces exact difference" '(3 64 500)
                  (snapshot-id-set->list d))))

  ;; Compiled 1,000,000-iteration zero-allocation hot-path lookup & lowest check
  (let* ((s (fold (lambda (id acc) (snapshot-id-set-set acc id))
                  %empty-snapshot-id-set '(5 63 64 127 128 240 250)))
         (bench-fn
          (compile
           '(lambda (has-fn lo-fn sidset warmup n)
              (define (run-loop count)
                (let lp ((i 0) (hits 0))
                  (if (= i count)
                      hits
                      (let* ((id (+ 1 (logand i 255)))
                             (h (if (has-fn sidset id) 1 0))
                             (lo (lo-fn sidset)))
                        (lp (+ i 1) (+ hits h (if (= lo 5) 1 0)))))))
              (when (> warmup 0)
                (run-loop warmup))
              (define (measure count)
                (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                       (r  (run-loop count))
                       (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                  (cons r (- x1 x0))))
              (let* ((s1 (measure 1))    (l1 (measure n))
                     (s2 (measure 1))    (l2 (measure n))
                     (s3 (measure 1))    (l3 (measure n))
                     (net (min (abs (- (cdr l1) (cdr s1)))
                               (abs (- (cdr l2) (cdr s2)))
                               (abs (- (cdr l3) (cdr s3))))))
                (cons (car l1) net)))
           #:to 'value
           #:optimization-level 2)))
    (if %snapshot-compiled?
        (let ((res+alloc (bench-fn snapshot-id-set-has? snapshot-id-set-lowest s 5000 1000000)))
          (test-assert "1M sidset lookup produced non-zero hits" (> (car res+alloc) 1000000))
          (test-equal "1M compiled sidset-has? + sidset-lowest allocates 0 bytes"
                      0 (cdr res+alloc)))
        (let ((res+alloc (bench-fn snapshot-id-set-has? snapshot-id-set-lowest s 0 1000)))
          (test-assert "1k interpreted sidset lookup produced non-zero hits" (> (car res+alloc) 1000))
          (test-equal "sidset zero-alloc gate skipped under interpreted tree-eval"
                      #f %snapshot-compiled?)))))

;;; ============================================================================
;;; Group 2: MVCC Isolation, Pooling, Conflicts, Nesting, GC & Prompt-Abort
;;; ============================================================================

(test-group "mvcc-isolation-pooling-and-conflicts"
  ;; Read-only isolation and write rejection (even for equal value)
  (let* ((x (make-state 10))
         (ro (take-snapshot)))
    (test-assert "read-only snapshot rejects write of different value"
                 (raises-assertion?
                  (lambda () (call-with-snapshot ro (lambda () (state-set! x 20))))))
    (test-assert "read-only snapshot rejects write even of equal value"
                 (raises-assertion?
                  (lambda () (call-with-snapshot ro (lambda () (state-set! x 10))))))
    (state-set! x 99)
    (advance-global-snapshot!)
    (test-equal "global sees 99" 99 (state-ref x))
    (test-equal "frozen read-only snapshot still sees 10"
                10 (call-with-snapshot ro (lambda () (state-ref x))))
    (snapshot-dispose! ro)
    (test-assert "disposed snapshot rejects reads"
                 (raises-assertion?
                  (lambda () (call-with-snapshot ro (lambda () (state-ref x)))))))

  ;; Concurrent mutable isolation + uncommitted state visibility
  (let* ((x (make-state 'init))
         (m1 (take-mutable-snapshot))
         (m2 (take-mutable-snapshot))
         (uncommitted-st #f))
    (call-with-snapshot m1
      (lambda ()
        (state-set! x 'from-m1)
        (set! uncommitted-st (make-state 'secret-in-m1))
        (test-equal "m1 sees own write" 'from-m1 (state-ref x))
        (test-equal "m1 sees own newly created state" 'secret-in-m1 (state-ref uncommitted-st))))
    (test-equal "global does not see m1 write" 'init (state-ref x))
    (test-assert "global cannot read uncommitted state created in m1"
                 (raises-assertion? (lambda () (state-ref uncommitted-st))))
    (test-assert "m2 cannot read uncommitted state created in m1"
                 (raises-assertion?
                  (lambda () (call-with-snapshot m2 (lambda () (state-ref uncommitted-st))))))
    (call-with-snapshot m2
      (lambda ()
        (test-equal "m2 still sees 'init" 'init (state-ref x))))
    (test-assert "m1 apply succeeds" (ok? (snapshot-apply! m1)))
    (snapshot-dispose! m1)
    (test-equal "global sees m1 write after apply" 'from-m1 (state-ref x))
    (test-equal "global sees uncommitted-st after m1 apply" 'secret-in-m1 (state-ref uncommitted-st))
    (test-equal "m2 remains isolated after m1 apply"
                'init (call-with-snapshot m2 (lambda () (state-ref x))))
    (snapshot-dispose! m2))

  ;; Multi-object conflict detection & atomic rollback
  (let* ((a (make-state 1))
         (b (make-state 10))
         (m1 (take-mutable-snapshot))
         (m2 (take-mutable-snapshot)))
    (call-with-snapshot m1 (lambda () (state-set! b 20)))
    (call-with-snapshot m2 (lambda () (state-set! a 2) (state-set! b 30)))
    (test-assert "m1 commits b=20" (ok? (snapshot-apply! m1)))
    (snapshot-dispose! m1)
    (let ((res (snapshot-apply! m2)))
      (test-assert "m2 conflicts on b" (err? res))
      (test-assert "conflict payload is <snapshot-apply-failure>"
                   (snapshot-apply-failure? (err-error res)))
      (test-equal "conflict list contains b" (list b)
                  (snapshot-apply-failure-conflicts (err-error res))))
    (snapshot-dispose! m2)
    (test-equal "atomic rollback: a stayed 1" 1 (state-ref a))
    (test-equal "atomic rollback: b stayed 20" 20 (state-ref b)))

  ;; Convergent structural-equality merge + custom 3-way counter merge (incl. out-of-order apply
  ;; and merging boolean state to (ok #f)!)
  (let* ((counter-policy
          (make-merge-policy
           'counter-delta
           =
           (lambda (prev current applied)
             (ok (+ current (- applied prev))))))
         (bool-and-policy
          (make-merge-policy
           'bool-and
           eq?
           (lambda (_prev current applied)
             (ok (and current applied)))))
         (s-struct (make-state '(1 2) #:policy %structural-equality-policy))
         (s-cnt (make-state 100 #:policy counter-policy))
         (s-bool (make-state #t #:policy bool-and-policy))
         ;; Open m1 BEFORE m2, then apply m2 FIRST and m1 SECOND (out-of-order merge test!)
         (m1 (take-mutable-snapshot))
         (m2 (take-mutable-snapshot)))
    (call-with-snapshot m1
      (lambda ()
        (state-set! s-struct (list 3 4))
        (state-set! s-cnt 110)
        (state-set! s-bool #f)))
    (call-with-snapshot m2
      (lambda ()
        (state-set! s-struct (list 3 4))
        (state-set! s-cnt 125)
        (state-set! s-bool #t)))
    (test-assert "m2 applies first" (ok? (snapshot-apply! m2)))
    (snapshot-dispose! m2)
    (test-equal "after m2: s-cnt=125" 125 (state-ref s-cnt))
    (test-assert "m1 applies second via 3-way merges" (ok? (snapshot-apply! m1)))
    (snapshot-dispose! m1)
    (test-equal "convergent structural-equality merged" '(3 4) (state-ref s-struct))
    (test-equal "out-of-order counter delta merged 100+25+10=135" 135 (state-ref s-cnt))
    (test-equal "boolean merge to (ok #f) succeeded" #f (state-ref s-bool)))

  ;; Nested read-only & nested mutable snapshots (commit + abort rollback)
  (let* ((v (make-state 0))
         (parent (take-mutable-snapshot)))
    (call-with-snapshot parent (lambda () (state-set! v 10)))
    (let ((nro (take-nested-snapshot parent))
          (nm-abort (take-nested-mutable-snapshot parent))
          (nm-ok (take-nested-mutable-snapshot parent)))
      (call-with-snapshot parent (lambda () (state-set! v 11)))
      (test-equal "nested read-only isolated from subsequent parent write"
                  10 (call-with-snapshot nro (lambda () (state-ref v))))
      (call-with-snapshot nm-abort (lambda () (state-set! v 999)))
      (snapshot-dispose! nm-abort)
      (test-equal "aborted nested mutable did not affect parent"
                  11 (call-with-snapshot parent (lambda () (state-ref v))))
      (call-with-snapshot nm-ok (lambda () (state-set! v 42)))
      ;; Parent wrote 11 after nm-ok branched from 10 -> conflict under default eq? policy!
      (test-assert "nested mutable detects conflict with parent write"
                   (err? (snapshot-apply! nm-ok)))
      (snapshot-dispose! nm-ok)
      (snapshot-dispose! nro))
    ;; Now take fresh nested mutable when parent does not write concurrently -> commits to parent
    (let ((nm2 (take-nested-mutable-snapshot parent)))
      (call-with-snapshot nm2 (lambda () (state-set! v 77)))
      (test-assert "nested mutable commits into parent" (ok? (snapshot-apply! nm2)))
      (snapshot-dispose! nm2))
    (test-equal "parent sees nested commit 77" 77 (call-with-snapshot parent (lambda () (state-ref v))))
    (test-equal "global still sees 0 before parent applies" 0 (state-ref v))
    (test-equal "parent applies 77 to global" #t (ok? (snapshot-apply! parent)))
    (snapshot-dispose! parent)
    (test-equal "global sees 77 after parent applies" 77 (state-ref v)))

  ;; Nested parent disposal while children remain open (6-op ddmin regression)
  (let* ((v (make-state 0))
         (parent (take-mutable-snapshot)))
    (call-with-snapshot parent (lambda () (state-set! v 184)))
    (let ((nm (take-nested-mutable-snapshot parent))
          (nro (take-nested-snapshot parent)))
      (snapshot-dispose! parent)
      (test-equal "nested-mut retains 184 after uncommitted parent disposed"
                  184 (call-with-snapshot nm (lambda () (state-ref v))))
      (test-equal "nested-ro retains 184 after uncommitted parent disposed"
                  184 (call-with-snapshot nro (lambda () (state-ref v))))
      (test-equal "global remains isolated (0) while children still live"
                  0 (state-ref v))
      (test-assert "nested-mut apply into disposed parent fails cleanly"
                   (err? (snapshot-apply! nm)))
      (snapshot-dispose! nm)
      (test-equal "nested-ro still retains 184 until last child disposes"
                  184 (call-with-snapshot nro (lambda () (state-ref v))))
      (snapshot-dispose! nro)
      (test-equal "global still 0 after all children disposed" 0 (state-ref v))
      (snapshot-check-invariants! (list v) #:quiescent? #t)))

  ;; Record pooling ceiling & dead-value GC scrubbing across 50,000 sequential commits
  (let ((s (make-state 0)))
    (do ((i 1 (+ i 1))) ((> i 50000))
      (call-with-mutable-snapshot (lambda () (state-set! s i))))
    (test-equal "50k commits final value" 50000 (state-ref s))
    (test-assert "record pool stays bounded <= 3 across 50k commits"
                 (<= (state-record-count s) 3))
    (snapshot-check-invariants! (list s) #:quiescent? #t))

  ;; Dead-object scrubbing proof via guardian: aborted & overwritten large values are GC-reclaimable
  (let* ((g (make-guardian))
         (s (make-state #f)))
    (let ((payload (make-vector 256 'dead-payload)))
      (g payload)
      (call-with-mutable-snapshot (lambda () (state-set! s payload))))
    ;; Overwrite in two sequential commits so prior record is compacted & scrubbed
    (call-with-mutable-snapshot (lambda () (state-set! s 'fresh-1)))
    (call-with-mutable-snapshot (lambda () (state-set! s 'fresh-2)))
    (let ((collected? #f))
      (do ((k 0 (+ k 1))) ((or collected? (>= k 8)))
        (gc)
        (when (g) (set! collected? #t)))
      (test-assert "overwritten payload was scrubbed (value -> #f) and GC-collected" collected?))
    (snapshot-check-invariants! (list s) #:quiescent? #t))

  ;; Abandoned un-disposed snapshots recover pins via lock-free guardian pump (INV-F3)
  (let ((s (make-state 0)))
    (do ((i 0 (+ i 1))) ((>= i 50))
      ;; Deliberately drop snapshot without calling snapshot-dispose!
      (let ((abandoned (take-snapshot)))
        (call-with-snapshot abandoned (lambda () (state-ref s)))))
    (do ((k 0 (+ k 1))) ((>= k 8))
      (gc)
      ;; Exercise a commit so orphan pins are drained & lowest-pinned advances
      (call-with-mutable-snapshot (lambda () (state-set! s (+ k 1)))))
    (let ((rc-before (state-record-count s)))
      (do ((j 0 (+ j 1))) ((>= j 200))
        (call-with-mutable-snapshot (lambda () (state-set! s (+ 100 j)))))
      (test-assert "record pool stopped growing after abandoned snapshots GC-unpinned"
                   (<= (state-record-count s) (+ rc-before 2))))
    (snapshot-check-invariants! (list s)))

  ;; M0.5 abort-to-prompt cleanup safety (via %eval-cleanup-box + call-with-eval-cleanup)
  (let* ((s (make-state 'before-abort))
         (tag (make-prompt-tag 'mvcc-abort-test))
         (cbox (make-atomic-box '())))
    (parameterize ((%eval-cleanup-box cbox))
      (call-with-prompt tag
        (lambda ()
          (call-with-mutable-snapshot
           (lambda ()
             (state-set! s 'aborted-write)
             ;; Simulate M0.5 image cancellation: run cleanup stack then abort!
             (for-each (lambda (fn) (fn)) (atomic-box-swap! cbox '()))
             (abort-to-prompt tag 'cancelled))))
        (lambda (_k val) val)))
    (test-equal "aborted mutable snapshot rolled back cleanly" 'before-abort (state-ref s))
    (snapshot-check-invariants! (list s) #:quiescent? #t))

  ;; F-01a: Nested-mutable apply while nested read-only child remains open
  (let* ((x (make-state 'init))
         (p (take-mutable-snapshot))
         (n (take-nested-mutable-snapshot p)))
    (call-with-snapshot n (lambda () (state-set! x 'from-n)))
    (let ((r (take-nested-snapshot n)))
      (test-assert "F-01a: nested-mut apply succeeds while child r is live"
                   (ok? (snapshot-apply! n)))
      (call-with-snapshot p (lambda () (state-set! x 'from-p)))
      (let ((r2 (take-nested-snapshot p)))
        (test-equal "F-01a: parent sees its own write after rotating past n"
                    'from-p (call-with-snapshot p (lambda () (state-ref x))))
        (test-equal "F-01a: r2 sees parent's frozen write"
                    'from-p (call-with-snapshot r2 (lambda () (state-ref x))))
        (test-equal "F-01a: r still sees n's frozen write"
                    'from-n (call-with-snapshot r (lambda () (state-ref x))))
        (snapshot-dispose! r)
        (snapshot-dispose! r2))
      (snapshot-dispose! n)
      (test-assert "F-01a: parent applies cleanly after children dispose"
                   (ok? (snapshot-apply! p)))
      (snapshot-dispose! p))
    (do ((i 0 (+ i 1))) ((>= i 20))
      (call-with-mutable-snapshot (lambda () (state-set! x (+ i 100)))))
    (test-equal "F-01a: final value committed" 119 (state-ref x))
    (test-assert "F-01a: record pool compacts <= 3 after deferred release"
                 (<= (state-record-count x) 3))
    (test-assert "F-01a: active records <= 1 after deferred release"
                 (<= (state-active-record-count x) 1))
    (test-assert "F-01a: global invariants quiescent"
                 (snapshot-check-invariants! (list x) #:quiescent? #t)))

  ;; F-01b: 4-level out-of-order apply cascade Global -> P -> N1 -> N2 -> R
  (let* ((x (make-state 'g0))
         (p (take-mutable-snapshot))
         (n1 (take-nested-mutable-snapshot p))
         (n2 (take-nested-mutable-snapshot n1)))
    (call-with-snapshot n2 (lambda () (state-set! x 'n2-val)))
    (let ((r (take-nested-snapshot n2)))
      (test-assert "F-01b: n2 applies into n1 while r is live" (ok? (snapshot-apply! n2)))
      (snapshot-dispose! n2)
      (test-assert "F-01b: n1 applies into p while r is live" (ok? (snapshot-apply! n1)))
      (snapshot-dispose! n1)
      (test-assert "F-01b: p applies into global while r is live" (ok? (snapshot-apply! p)))
      (snapshot-dispose! p)
      (test-equal "F-01b: global sees n2-val" 'n2-val (state-ref x))
      (test-equal "F-01b: leaf r still sees frozen n2-val"
                  'n2-val (call-with-snapshot r (lambda () (state-ref x))))
      (snapshot-dispose! r))
    (test-assert "F-01b: cascading release reaches full quiescence"
                 (snapshot-check-invariants! (list x) #:quiescent? #t)))

  ;; F-01c: Top-level rotated & 3-way merged apply while nested read-only child remains open
  (let* ((counter-policy
          (make-merge-policy 'f01-counter
                             equal?
                             (lambda (prev cur app)
                               (ok (+ prev (- cur prev) (- app prev))))))
         (x (make-state 'x0))
         (cnt (make-state 0 #:policy counter-policy))
         (m (take-mutable-snapshot))
         (m2 (take-mutable-snapshot)))
    (call-with-snapshot m
      (lambda ()
        (state-set! x '(obsolete-v1))
        (state-set! cnt 10)))
    (let ((r (take-nested-snapshot m)))
      (call-with-snapshot m (lambda () (state-set! x 'v2)))
      (call-with-snapshot m2 (lambda () (state-set! cnt 5)))
      (test-assert "F-01c: sibling m2 applies cnt=5" (ok? (snapshot-apply! m2)))
      (snapshot-dispose! m2)
      (test-assert "F-01c: rotated/merged m applies while r is live" (ok? (snapshot-apply! m)))
      (test-equal "F-01c: r still sees obsolete-v1"
                  '(obsolete-v1) (call-with-snapshot r (lambda () (state-ref x))))
      (test-equal "F-01c: r still sees unmerged cnt=10"
                  10 (call-with-snapshot r (lambda () (state-ref cnt))))
      (test-equal "F-01c: global sees v2" 'v2 (state-ref x))
      (test-equal "F-01c: global sees merged cnt=15" 15 (state-ref cnt))
      (snapshot-dispose! r)
      (snapshot-dispose! m))
    ;; No subsequent writes needed: deferred-scrubs scrubs immediately when last child disposes.
    (test-equal "F-01c: obsolete rotated x record scrubbed immediately on r dispose"
                1 (state-active-record-count x))
    (test-equal "F-01c: obsolete merged cnt record scrubbed immediately on r dispose"
                1 (state-active-record-count cnt))
    (test-assert "F-01c: full quiescence after rotated/merged apply"
                 (snapshot-check-invariants! (list x cnt) #:quiescent? #t)))

  ;; F-01d: Guardian GC recovery on abandoned applied nested chain (INV-F3)
  (let ((x ((lambda ()
              (let* ((s (make-state 'base))
                     (p (take-mutable-snapshot))
                     (n (take-nested-mutable-snapshot p)))
                (call-with-snapshot n (lambda () (state-set! s 'from-abandoned-n)))
                (let ((r (take-nested-snapshot n)))
                  (snapshot-apply! n)
                  ;; Deliberately abandon p, n, r without snapshot-dispose!
                  (call-with-snapshot r (lambda () (state-ref s))))
                s)))))
    (do ((k 0 (+ k 1))) ((>= k 8))
      (gc)
      (advance-global-snapshot!))
    (test-equal "F-01d: abandoned applied nested chain never leaked into global"
                'base (state-ref x))
    (test-assert "F-01d: guardian recovery reaches full quiescence"
                 (snapshot-check-invariants! (list x) #:quiescent? #t))))

;;; ============================================================================
;;; Group 3: <derived-state> Diamond Coalescing, ABA Detection & Cycle Guard
;;; ============================================================================

(test-group "derived-state-coalescing-and-aba"
  ;; High-frequency scroll stream coalesced into boolean with 0 downstream invalidations
  (let* ((scroll (make-state 0))
         (show-shadow? (derived-state-of (lambda () (> (state-ref scroll) 0))))
         (fobs (make-frame-snapshot-observer))
         (invalidations 0))
    (frame-observer-start! fobs)
    (let ((v0 (frame-observer-observe-recompose!
               fobs 'header-scope
               (lambda () (state-ref show-shadow?)))))
      (test-equal "initial show-shadow? #f" #f v0))
    ;; Transition 0 -> 1 flips #f -> #t (1 invalidation)
    (call-with-mutable-snapshot (lambda () (state-set! scroll 1)))
    (let ((dirty1 (frame-observer-drain-recompose! fobs)))
      (test-equal "0->1 invalidated header-scope once" '(header-scope) dirty1))
    ;; Re-observe at scroll=1 (#t), then scroll 2..100 (stays #t -> ZERO invalidations!)
    (frame-observer-observe-recompose! fobs 'header-scope (lambda () (state-ref show-shadow?)))
    (do ((i 2 (+ i 1))) ((> i 100))
      (call-with-mutable-snapshot (lambda () (state-set! scroll i)))
      (when (pair? (frame-observer-drain-recompose! fobs))
        (set! invalidations (+ invalidations 1))))
    (test-equal "scroll 2..100 caused 0 downstream invalidations" 0 invalidations)
    (test-equal "show-shadow? is #t at scroll=100" #t (state-ref show-shadow?))
    ;; Transition 100 -> 0 flips #t -> #f (invalidates again!)
    (call-with-mutable-snapshot (lambda () (state-set! scroll 0)))
    (test-equal "100->0 invalidated header-scope" '(header-scope)
                (frame-observer-drain-recompose! fobs))
    (frame-observer-stop! fobs))

  ;; Diamond dependency A -> (B, C) -> D evaluates D once per read
  (let* ((a (make-state 2))
         (b (derived-state-of (lambda () (+ (state-ref a) 1))))
         (c (derived-state-of (lambda () (* (state-ref a) 10))))
         (d (derived-state-of (lambda () (+ (state-ref b) (state-ref c))))))
    (test-equal "diamond initial (2+1)+(2*10)=23" 23 (state-ref d))
    (let ((r0 (derived-state-recompute-count d)))
      (test-equal "repeated read uses cache" 23 (state-ref d))
      (test-equal "recompute-count unchanged on cache hit" r0 (derived-state-recompute-count d))
      (call-with-mutable-snapshot (lambda () (state-set! a 5)))
      (test-equal "diamond after a=5 is 56" 56 (state-ref d))
      (test-equal "diamond recomputed D exactly once" (+ r0 1) (derived-state-recompute-count d))))

  ;; Same-snapshot in-place write ABA detection
  (let* ((x (make-state 1))
         (d (derived-state-of (lambda () (* (state-ref x) 3)))))
    (call-with-mutable-snapshot
     (lambda ()
       (test-equal "initial inside mut" 3 (state-ref d))
       (state-set! x 2)
       (test-equal "after 1st in-place mut" 6 (state-ref d))
       (state-set! x 5)
       (test-equal "after 2nd in-place mut (ABA stamp)" 15 (state-ref d))
       (state-set! x 1)
       (test-equal "after mutating back to 1" 3 (state-ref d)))))

  ;; Cyclic derived-state detection raises &assertion
  (let ((d1 #f)
        (d2 #f))
    (set! d1 (derived-state-of (lambda () (+ 1 (state-ref d2)))))
    (set! d2 (derived-state-of (lambda () (+ 1 (state-ref d1)))))
    (test-assert "cyclic derived-state raises &assertion"
                 (raises-assertion? (lambda () (state-ref d1))))))

;;; ============================================================================
;;; Group 4: Mosaic 3-Phase <frame-snapshot-observer> Isolation & Branch Pruning
;;; ============================================================================

(test-group "mosaic-three-phase-observer"
  (let* ((text-st (make-state "hello"))
         (width-st (make-state 80))
         (blink-st (make-state #t))
         (mode-st (make-state #t))
         (branch-a (make-state 'a0))
         (branch-b (make-state 'b0))
         (dirty-callbacks '())
         (fobs (make-frame-snapshot-observer
                #:on-dirty! (lambda (ph) (set! dirty-callbacks (cons ph dirty-callbacks))))))
    (frame-observer-start! fobs)
    (frame-observer-observe-recompose! fobs 'root-scope (lambda () (state-ref text-st)))
    (frame-observer-observe-recompose!
     fobs 'cond-scope
     (lambda ()
       (if (state-ref mode-st) (state-ref branch-a) (state-ref branch-b))))
    (frame-observer-observe-layout! fobs 'pane-layout (lambda () (state-ref width-st)))
    (frame-observer-observe-draw!
     fobs 'cursor-draw
     (lambda ()
       ;; without-read-observation reading text-st must NOT subscribe cursor-draw to text-st
       (without-read-observation (lambda () (state-ref text-st)))
       (state-ref blink-st)))

    ;; 1. Cursor blink (draw-only) -> ONLY 'draw dirty! 0 recompose, 0 layout!
    (call-with-mutable-snapshot (lambda () (state-set! blink-st #f)))
    (test-equal "draw-only write dirties only '(draw)" '(draw) (frame-observer-dirty-phases fobs))
    (test-equal "recompose queue empty" '() (frame-observer-drain-recompose! fobs))
    (test-equal "layout queue empty" '() (frame-observer-drain-layout! fobs))
    (test-equal "draw queue has cursor-draw" '(cursor-draw) (frame-observer-drain-draw! fobs))
    (test-equal "on-dirty! notified 'draw" '(draw) dirty-callbacks)

    ;; 2. Layout-only width change -> ONLY 'layout dirty!
    (call-with-mutable-snapshot (lambda () (state-set! width-st 120)))
    (test-equal "layout-only write dirties only '(layout)" '(layout) (frame-observer-dirty-phases fobs))
    (test-equal "layout queue has pane-layout" '(pane-layout) (frame-observer-drain-layout! fobs))

    ;; 3. Text write dirties root-scope in 'recompose, NOT cursor-draw (suppressed read!)
    (call-with-mutable-snapshot (lambda () (state-set! text-st "world")))
    (test-equal "text write dirties only '(recompose)" '(recompose) (frame-observer-dirty-phases fobs))
    (test-equal "recompose queue has root-scope" '(root-scope) (frame-observer-drain-recompose! fobs))

    ;; 4. Conditional branch pruning: flip mode #t -> #f, re-observe, then mutate branch-a
    (call-with-mutable-snapshot (lambda () (state-set! mode-st #f)))
    (test-equal "mode flip dirtied cond-scope" '(cond-scope) (frame-observer-drain-recompose! fobs))
    (frame-observer-observe-recompose!
     fobs 'cond-scope
     (lambda () (if (state-ref mode-st) (state-ref branch-a) (state-ref branch-b))))
    (call-with-mutable-snapshot (lambda () (state-set! branch-a 'a1)))
    (test-equal "dropped branch-a mutation triggers 0 invalidations"
                '() (frame-observer-dirty-phases fobs))
    (call-with-mutable-snapshot (lambda () (state-set! branch-b 'b1)))
    (test-equal "active branch-b mutation triggers cond-scope"
                '(cond-scope) (frame-observer-drain-recompose! fobs))
    (frame-observer-stop! fobs))

  ;; F-02a: 3-level nested parent -> child -> grandchild scope isolation (pre & post reads)
  (let* ((p-pre  (make-state 'p0))
         (p-post (make-state 'p1))
         (c-pre  (make-state 'c0))
         (c-post (make-state 'c1))
         (g-st   (make-state 'g0))
         (fobs   (make-frame-snapshot-observer)))
    (frame-observer-start! fobs)
    (frame-observer-observe-recompose!
     fobs 'parent
     (lambda ()
       (state-ref p-pre)
       (frame-observer-observe-recompose!
        fobs 'child
        (lambda ()
          (state-ref c-pre)
          (frame-observer-observe-recompose!
           fobs 'grandchild
           (lambda () (state-ref g-st)))
          (state-ref c-post)))
       (state-ref p-post)))
    (call-with-mutable-snapshot (lambda () (state-set! g-st 'g1)))
    (test-equal "F-02a: grandchild write dirties ONLY grandchild"
                '(grandchild) (frame-observer-drain-recompose! fobs))
    (call-with-mutable-snapshot (lambda () (state-set! c-pre 'c0-next)))
    (test-equal "F-02a: child pre-read write dirties ONLY child"
                '(child) (frame-observer-drain-recompose! fobs))
    (call-with-mutable-snapshot (lambda () (state-set! c-post 'c1-next)))
    (test-equal "F-02a: child post-read write dirties ONLY child"
                '(child) (frame-observer-drain-recompose! fobs))
    (call-with-mutable-snapshot (lambda () (state-set! p-pre 'p0-next)))
    (test-equal "F-02a: parent pre-read write dirties ONLY parent"
                '(parent) (frame-observer-drain-recompose! fobs))
    (call-with-mutable-snapshot (lambda () (state-set! p-post 'p1-next)))
    (test-equal "F-02a: parent post-read write dirties ONLY parent"
                '(parent) (frame-observer-drain-recompose! fobs))
    (frame-observer-stop! fobs))

  ;; F-02b: Cross-phase 'layout -> 'recompose (SubcomposeLayout) isolation on same observer
  (let* ((l-st1 (make-state 80))
         (l-st2 (make-state 24))
         (r-st  (make-state 'widget-0))
         (fobs  (make-frame-snapshot-observer)))
    (frame-observer-start! fobs)
    (frame-observer-observe-layout!
     fobs 'outer-layout
     (lambda ()
       (state-ref l-st1)
       (frame-observer-observe-recompose!
        fobs 'sub-child
        (lambda () (state-ref r-st)))
       (state-ref l-st2)))
    (call-with-mutable-snapshot (lambda () (state-set! r-st 'widget-1)))
    (test-equal "F-02b: subcomposed write dirties only '(recompose)"
                '(recompose) (frame-observer-dirty-phases fobs))
    (test-equal "F-02b: sub-child queued in recompose"
                '(sub-child) (frame-observer-drain-recompose! fobs))
    (test-equal "F-02b: layout queue stayed empty"
                '() (frame-observer-drain-layout! fobs))
    (call-with-mutable-snapshot (lambda () (state-set! l-st2 40)))
    (test-equal "F-02b: post-subcompose layout read still triggers outer-layout"
                '(layout) (frame-observer-dirty-phases fobs))
    (test-equal "F-02b: outer-layout queued in layout"
                '(outer-layout) (frame-observer-drain-layout! fobs))
    (frame-observer-stop! fobs))

  ;; F-02c: Nested <derived-state> read inside child (uncached & cached) with coalescing
  (let* ((leaf (make-state 1))
         (p-st (make-state 'p))
         (d    (derived-state-of (lambda () (> (state-ref leaf) 0))))
         (fobs (make-frame-snapshot-observer)))
    (frame-observer-start! fobs)
    ;; Uncached initial read of d inside child
    (frame-observer-observe-recompose!
     fobs 'parent
     (lambda ()
       (state-ref p-st)
       (frame-observer-observe-recompose!
        fobs 'child
        (lambda () (state-ref d)))))
    ;; Leaf 1 -> 2 leaves d=#t unchanged -> 0 invalidations
    (call-with-mutable-snapshot (lambda () (state-set! leaf 2)))
    (test-equal "F-02c: coalesced leaf change triggers 0 invalidations"
                '() (frame-observer-dirty-phases fobs))
    ;; Leaf 2 -> -1 flips d=#f -> ONLY child dirty (never parent)
    (call-with-mutable-snapshot (lambda () (state-set! leaf -1)))
    (test-equal "F-02c: derived flip dirties ONLY child (uncached observe)"
                '(child) (frame-observer-drain-recompose! fobs))
    ;; Re-observe cached d inside child
    (frame-observer-observe-recompose!
     fobs 'parent
     (lambda ()
       (state-ref p-st)
       (frame-observer-observe-recompose!
        fobs 'child
        (lambda () (state-ref d)))))
    (call-with-mutable-snapshot (lambda () (state-set! leaf 5)))
    (test-equal "F-02c: derived flip dirties ONLY child (cached observe)"
                '(child) (frame-observer-drain-recompose! fobs))
    (frame-observer-stop! fobs))

  ;; F-02d: Re-entrant same scope, error-boundary recovery, multi-observer & observe-reads
  (let* ((s1 (make-state 'a1))
         (s2 (make-state 'b1))
         (s3 (make-state 'a2))
         (s4 (make-state 'a3))
         (fb (make-state 'fallback-0))
         (bad-st (make-state 'bad-0))
         (fobs1 (make-frame-snapshot-observer))
         (fobs2 (make-frame-snapshot-observer))
         (raw-reads '()))
    (frame-observer-start! fobs1)
    (frame-observer-start! fobs2)
    ;; 1. Re-entrant scope-a -> scope-b -> scope-a
    (frame-observer-observe-recompose!
     fobs1 'scope-a
     (lambda ()
       (state-ref s1)
       (frame-observer-observe-recompose!
        fobs1 'scope-b
        (lambda ()
          (state-ref s2)
          (frame-observer-observe-recompose!
           fobs1 'scope-a
           (lambda () (state-ref s3)))))
       (state-ref s4)))
    (call-with-mutable-snapshot (lambda () (state-set! s3 'a2-next)))
    (test-equal "F-02d: inner re-entrant scope-a read preserved"
                '(scope-a) (frame-observer-drain-recompose! fobs1))
    (call-with-mutable-snapshot (lambda () (state-set! s1 'a1-next)))
    (test-equal "F-02d: outer pre-read of scope-a preserved"
                '(scope-a) (frame-observer-drain-recompose! fobs1))
    (call-with-mutable-snapshot (lambda () (state-set! s4 'a3-next)))
    (test-equal "F-02d: outer post-read of scope-a preserved"
                '(scope-a) (frame-observer-drain-recompose! fobs1))
    (call-with-mutable-snapshot (lambda () (state-set! s2 'b1-next)))
    (test-equal "F-02d: middle scope-b remained isolated"
                '(scope-b) (frame-observer-drain-recompose! fobs1))

    ;; 2. Error-boundary recovery: child throws after reading bad-st, parent catches and reads fb
    (frame-observer-observe-recompose!
     fobs1 'err-parent
     (lambda ()
       (with-exception-handler
         (lambda (_ex) (state-ref fb))
         (lambda ()
           (frame-observer-observe-recompose!
            fobs1 'err-child
            (lambda ()
              (state-ref bad-st)
              (error "boom"))))
         #:unwind? #t)))
    (call-with-mutable-snapshot (lambda () (state-set! bad-st 'bad-1)))
    (test-equal "F-02d: aborted child did not commit partial subscriptions"
                '() (frame-observer-drain-recompose! fobs1))
    (call-with-mutable-snapshot (lambda () (state-set! fb 'fallback-1)))
    (test-equal "F-02d: parent error-boundary resumed and recorded fallback read"
                '(err-parent) (frame-observer-drain-recompose! fobs1))

    ;; 3. Two distinct observers + nested observe-reads inside child without polluting parent
    (frame-observer-observe-recompose!
     fobs1 'p-multi
     (lambda ()
       (frame-observer-observe-recompose!
        fobs2 'other-obs-scope
        (lambda ()
          (frame-observer-observe-recompose!
           fobs1 'c-multi
           (lambda ()
             (observe-reads
              (lambda (o) (set! raw-reads (cons o raw-reads)))
              (lambda () (state-ref s1)))))))))
    (test-equal "F-02d: raw observe-reads captured s1" (list s1) raw-reads)
    (call-with-mutable-snapshot (lambda () (state-set! s1 'a1-multi)))
    (test-equal "F-02d: fobs1 dirtied c-multi (and scope-a), NOT p-multi"
                #f (and (memq 'p-multi (frame-observer-drain-recompose! fobs1)) #t))
    (test-equal "F-02d: independent fobs2 also observed s1"
                '(other-obs-scope) (frame-observer-drain-recompose! fobs2))
    (frame-observer-stop! fobs1)
    (frame-observer-stop! fobs2))

  ;; F-03a: Committing while caller's fluid is pinned ro, applied m, or disposed dead snapshot
  (let* ((x (make-state 1))
         (d (derived-state-of (lambda () (* 10 (state-ref x)))))
         (fobs (make-frame-snapshot-observer)))
    (frame-observer-start! fobs)
    (frame-observer-observe-recompose! fobs 'scope-d (lambda () (state-ref d)))
    (frame-observer-observe-recompose! fobs 'scope-x (lambda () (state-ref x)))
    (let ((ro (take-snapshot)))
      (call-with-snapshot
       ro
       (lambda ()
         (call-with-mutable-snapshot (lambda () (state-set! x 2)))
         (test-equal "F-03a: ro stays isolated at old x" 1 (state-ref x))
         (test-equal "F-03a: ro stays isolated at old d" 10 (state-ref d))))
      (let ((dirty (frame-observer-drain-recompose! fobs)))
        (test-assert "F-03a: scope-d invalidated when committing inside ro"
                     (and (memq 'scope-d dirty) #t))
        (test-assert "F-03a: scope-x invalidated when committing inside ro"
                     (and (memq 'scope-x dirty) #t)))
      (frame-observer-clear-scope! fobs 'scope-x)
      ;; Direct snapshot-apply! while %current-snapshot-fluid is bound to m itself
      (frame-observer-observe-recompose! fobs 'scope-d (lambda () (state-ref d)))
      (let ((m (take-mutable-snapshot)))
        (call-with-snapshot
         m
         (lambda ()
           (state-set! x 3)
           (let ((res (snapshot-apply! m)))
             (test-assert "F-03a: apply inside own mutable fluid succeeded" (ok? res)))))
        (snapshot-dispose! m))
      (test-equal "F-03a: scope-d invalidated when applying inside m itself"
                  '(scope-d) (frame-observer-drain-recompose! fobs))
      ;; Direct snapshot-apply! while %current-snapshot-fluid holds an already-disposed snapshot
      (frame-observer-observe-recompose! fobs 'scope-d (lambda () (state-ref d)))
      (let ((dead (take-snapshot))
            (m2 (take-mutable-snapshot)))
        (call-with-snapshot m2 (lambda () (state-set! x 4)))
        (let ((res (call-with-snapshot
                    dead
                    (lambda ()
                      (snapshot-dispose! dead)
                      (snapshot-apply! m2)))))
          (test-assert "F-03a: apply inside disposed caller fluid succeeded without crash"
                       (ok? res)))
        (snapshot-dispose! m2))
      (test-equal "F-03a: scope-d invalidated when applying inside disposed caller fluid"
                  '(scope-d) (frame-observer-drain-recompose! fobs))
      (snapshot-dispose! ro))
    (frame-observer-stop! fobs))

  ;; F-03b: Custom apply & global-write observer context + read-observer/derived-stack isolation
  (let* ((x (make-state 1))
         (d (derived-state-of (lambda () (* 10 (state-ref x)))))
         (fobs (make-frame-snapshot-observer))
         (apply-log '())
         (gwrite-log '())
         (outer-reads '())
         (unsub-apply (register-apply-observer!
                       (lambda (_mods snap)
                         (set! apply-log
                               (cons (list (snapshot-kind snap)
                                           (snapshot-kind (current-snapshot))
                                           (state-ref x)
                                           (state-ref d))
                                     apply-log)))))
         (unsub-gwrite (register-global-write-observer!
                        (lambda (_obj)
                          (set! gwrite-log
                                (cons (list (snapshot-kind (current-snapshot))
                                            (state-ref x)
                                            (state-ref d))
                                      gwrite-log)))))
         (ro (take-snapshot)))
    (frame-observer-start! fobs)
    ;; 1. snapshot-apply! inside ro + observe-reads + frame-observer-observe-recompose!
    (call-with-snapshot
     ro
     (lambda ()
       (observe-reads
        (lambda (o) (set! outer-reads (cons o outer-reads)))
        (lambda ()
          (frame-observer-observe-recompose!
           fobs 'caller-scope
           (lambda ()
             (let ((m (take-mutable-snapshot)))
               (call-with-snapshot m (lambda () (state-set! x 2)))
               (snapshot-apply! m)
               (snapshot-dispose! m))))))))
    ;; 2. Global write + advance-global-snapshot! inside ro + observe-reads + caller-scope
    (state-set! x 3)
    (call-with-snapshot
     ro
     (lambda ()
       (observe-reads
        (lambda (o) (set! outer-reads (cons o outer-reads)))
        (lambda ()
          (frame-observer-observe-recompose!
           fobs 'caller-scope
           (lambda ()
             (advance-global-snapshot!)))))))
    ;; 3. Global write + take-snapshot inside ro + observe-reads
    (state-set! x 4)
    (let ((s3 #f))
      (call-with-snapshot
       ro
       (lambda ()
         (observe-reads
          (lambda (o) (set! outer-reads (cons o outer-reads)))
          (lambda ()
            (set! s3 (take-snapshot))))))
      (snapshot-dispose! s3))
    ;; 4. Global write + take-mutable-snapshot inside ro + observe-reads
    (state-set! x 5)
    (let ((m4 #f))
      (call-with-snapshot
       ro
       (lambda ()
         (observe-reads
          (lambda (o) (set! outer-reads (cons o outer-reads)))
          (lambda ()
            (set! m4 (take-mutable-snapshot))))))
      (snapshot-dispose! m4))
    (test-equal "F-03b: apply observer saw committed global context across all 4 entry points"
                '((mutable global 2 20)
                  (global global 3 30)
                  (global global 4 40)
                  (global global 5 50))
                (reverse apply-log))
    (test-equal "F-03b: global-write observer saw committed global values"
                '((global 3 30) (global 4 40) (global 5 50))
                (reverse gwrite-log))
    (test-equal "F-03b: zero observer reads leaked into outer observe-reads"
                '() outer-reads)
    (frame-observer-drain-recompose! fobs)
    (call-with-mutable-snapshot (lambda () (state-set! x 6)))
    (test-equal "F-03b: zero observer reads leaked into caller-scope"
                '() (frame-observer-drain-recompose! fobs))
    ;; 5. Pending global write flushed by take-snapshot inside a <derived-state> thunk
    (let* ((d-cyc-probe #f)
           (trigger (make-state 0)))
      (set! d-cyc-probe
            (derived-state-of
             (lambda ()
               (let ((v (state-ref trigger)))
                 (when (= v 1)
                   (let ((tmp (take-snapshot)))
                     (snapshot-dispose! tmp)))
                 v))))
      (frame-observer-observe-recompose! fobs 'cyc-scope (lambda () (state-ref d-cyc-probe)))
      (state-set! trigger 1)
      (test-equal "F-03b: take-snapshot inside derived thunk did not trigger false cycle"
                  1 (state-ref d-cyc-probe)))
    (unsub-apply)
    (unsub-gwrite)
    (snapshot-dispose! ro)
    (frame-observer-stop! fobs))

  ;; F-03c: Conditional <derived-state> branch switch while inside ro + derived-state-dependencies
  (let* ((flag (make-state #t))
         (a (make-state 10))
         (b (make-state 20))
         (d (derived-state-of (lambda () (if (state-ref flag) (state-ref a) (state-ref b)))))
         (fobs (make-frame-snapshot-observer)))
    (frame-observer-start! fobs)
    (frame-observer-observe-recompose! fobs 'scope-branch (lambda () (state-ref d)))
    (let ((ro (take-snapshot)))
      (call-with-snapshot
       ro
       (lambda ()
         ;; Switch branch flag #t -> #f with b = 10 so d coalesces (10 == 10)
         (call-with-mutable-snapshot
          (lambda ()
            (state-set! flag #f)
            (state-set! b 10)))
         (test-equal "F-03c: coalesced branch switch emits 0 invalidations"
                     '() (frame-observer-drain-recompose! fobs))
         ;; Mutate newly active branch b still inside ro
         (call-with-mutable-snapshot (lambda () (state-set! b 77)))
         (test-equal "F-03c: mutating new branch leaf invalidates scope-branch"
                     '(scope-branch) (frame-observer-drain-recompose! fobs))
         (test-equal "F-03c: derived-state-dependencies inside ro returns (flag a)"
                     (list flag a) (derived-state-dependencies d))))
      (test-equal "F-03c: derived-state-dependencies on global returns (flag b)"
                  (list flag b) (derived-state-dependencies d))
      (snapshot-dispose! ro))
    (frame-observer-stop! fobs))

  ;; F-03d: Observing inside older pinned ro or aborted mutable snapshot preserves global leaves
  (let* ((flag (make-state #t))
         (a (make-state 10))
         (b (make-state 15))
         (c (make-state 0))
         (d (derived-state-of
             (lambda ()
               (if (state-ref flag)
                   (state-ref a)
                   (+ (state-ref b) (* 0 (state-ref c)))))))
         (fobs (make-frame-snapshot-observer))
         (ro (take-snapshot)))
    (frame-observer-start! fobs)
    ;; Advance global to flag=#f, b=20, c=0 -> d=20, global leaves {flag, b, c}
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! flag #f)
       (state-set! b 20)))
    (frame-observer-observe-recompose! fobs 'scope-global (lambda () (state-ref d)))
    (call-with-snapshot
     ro
     (lambda ()
       (frame-observer-observe-recompose! fobs 'scope-ro (lambda () (state-ref d)))))
    ;; Mutate c on global: d stays 20 on global -> scope-global coalesces, scope-ro invalidates (10 -> 20)
    (call-with-mutable-snapshot (lambda () (state-set! c 1)))
    (test-equal "F-03d: ro observe preserved global leaves; scope-ro invalidated while scope-global coalesced"
                '(scope-ro) (frame-observer-drain-recompose! fobs))
    ;; Observe inside an uncommitted mutable snapshot that flips flag back to #t and aborts
    (let ((m (take-mutable-snapshot)))
      (call-with-snapshot
       m
       (lambda ()
         (state-set! flag #t)
         (frame-observer-observe-recompose! fobs 'scope-global (lambda () (state-ref d)))))
      (snapshot-dispose! m))
    ;; Global branch still depends on b -> global commit to b must still invalidate scope-global
    (call-with-mutable-snapshot (lambda () (state-set! b 99)))
    (let ((dirty (frame-observer-drain-recompose! fobs)))
      (test-assert "F-03d: aborted mutable observe did not clobber global leaf b"
                   (and (memq 'scope-global dirty) #t)))
    (snapshot-dispose! ro)
    (frame-observer-stop! fobs)))

;;; ============================================================================
;;; Group 5: Compiled 100,000-Iteration Zero-Allocation Hot-Path Gate
;;; ============================================================================

(test-group "compiled-zero-allocation-gate"
  (let* ((s1 (make-state 7))
         (s2 (make-state 13))
         (d  (derived-state-of (lambda () (+ (state-ref s1) (state-ref s2)))))
         (hot-loop
          (compile
           '(lambda (ref-fn a b derived warmup n)
              (define (run-loop count)
                (let lp ((i 0) (acc 0))
                  (if (= i count)
                      acc
                      (lp (+ i 1)
                          (+ acc (ref-fn a) (ref-fn b) (ref-fn derived))))))
              (when (> warmup 0)
                (run-loop warmup))
              (define (measure count)
                (let* ((x0 (assq-ref (gc-stats) 'heap-total-allocated))
                       (r  (run-loop count))
                       (x1 (assq-ref (gc-stats) 'heap-total-allocated)))
                  (cons r (- x1 x0))))
              (let* ((s1 (measure 1))    (l1 (measure n))
                     (s2 (measure 1))    (l2 (measure n))
                     (s3 (measure 1))    (l3 (measure n))
                     (net (min (abs (- (cdr l1) (cdr s1)))
                               (abs (- (cdr l2) (cdr s2)))
                               (abs (- (cdr l3) (cdr s3))))))
                (cons (car l1) net)))
           #:to 'value
           #:optimization-level 2)))
    (if %snapshot-compiled?
        (begin
          (let ((g (hot-loop state-ref s1 s2 d 5000 100000)))
            (test-equal "100k global hot-loop sum" (* 100000 40) (car g))
            (test-equal "100k compiled global state-ref + derived cache-hit allocates 0 bytes"
                        0 (cdr g)))
          (call-with-snapshot
           (lambda ()
             (let ((p (hot-loop state-ref s1 s2 d 5000 100000)))
               (test-equal "100k pinned hot-loop sum" (* 100000 40) (car p))
               (test-equal "100k compiled pinned state-ref + derived cache-hit allocates 0 bytes"
                           0 (cdr p))))))
        (begin
          (let ((g (hot-loop state-ref s1 s2 d 0 500)))
            (test-equal "500 interpreted global hot-loop sum" (* 500 40) (car g))
            (test-equal "global zero-alloc gate skipped under interpreted tree-eval"
                        #f %snapshot-compiled?))
          (call-with-snapshot
           (lambda ()
             (let ((p (hot-loop state-ref s1 s2 d 0 500)))
               (test-equal "500 interpreted pinned hot-loop sum" (* 500 40) (car p))
               (test-equal "pinned zero-alloc gate skipped under interpreted tree-eval"
                           #f %snapshot-compiled?))))))))

;;; ============================================================================
;;; Group 6: M1 Buffer/DisplayMap Integration & M0.5 Hot-Reload Continuity
;;; ============================================================================

(test-group "m1-integration-and-m05-hot-reload"
  ;; Reactive cursor <display-point> projection over M1 <buffer> + <display-map> + <anchor>
  (let* ((buf (make-buffer "alpha\nbeta\ngamma" #:name "mvcc-m1.txt"))
         (dmap (make-display-map buf #:wrap-width 20))
         (cursor-anc (buffer-anchor-at buf 8 'right))
         (buf-snap-st (make-state (buffer-snapshot buf)))
         (dm-snap-st (make-state (display-map-snapshot dmap)))
         (cursor-dp (derived-state-of
                     (lambda ()
                       (let* ((bs (state-ref buf-snap-st))
                              (ds (state-ref dm-snap-st))
                              (off (snapshot-resolve-anchor bs cursor-anc)))
                         (buffer-byte->display-point ds off)))
                     #:policy %structural-equality-policy))
         (fobs (make-frame-snapshot-observer)))
    (frame-observer-start! fobs)
    (let ((dp0 (frame-observer-observe-draw! fobs 'caret (lambda () (state-ref cursor-dp)))))
      (test-equal "initial cursor row" 1 (display-point-row dp0))
      (test-equal "initial cursor col" 2 (display-point-col dp0)))
    ;; Edit AFTER cursor (at EOF) -> cursor <display-point> unchanged -> 0 caret draw invalidations!
    (buffer-insert! buf (buffer-byte-length buf) "\ndelta")
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! buf-snap-st (buffer-snapshot buf))
       (state-set! dm-snap-st (display-map-snapshot dmap))))
    (test-equal "EOF edit leaves cursor display-point unchanged -> 0 caret invalidations"
                '() (frame-observer-drain-draw! fobs))
    ;; Edit BEFORE cursor (insert line at BOF) -> cursor moves from row 1 to row 2 -> dirties 'draw!
    (buffer-insert! buf 0 "header\n")
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! buf-snap-st (buffer-snapshot buf))
       (state-set! dm-snap-st (display-map-snapshot dmap))))
    (test-equal "BOF insert moves cursor and dirties caret draw"
                '(caret) (frame-observer-drain-draw! fobs))
    (test-equal "cursor moved to row 2" 2 (display-point-row (state-ref cursor-dp)))
    ;; Undo restores row 1
    (buffer-undo! buf)
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! buf-snap-st (buffer-snapshot buf))
       (state-set! dm-snap-st (display-map-snapshot dmap))))
    (test-equal "undo restored cursor to row 1" 1 (display-point-row (state-ref cursor-dp)))
    (frame-observer-stop! fobs))

  ;; M0.5 live image hot-reload continuity: reloading (guixmacs compose snapshot) preserves live state
  (let* ((img (make-live-image))
         (scm-dir (string-append (getcwd) "/scm"))
         (old-lp %load-path)
         (pre-state (make-state 'survived-reload))
         (pre-derived (derived-state-of (lambda () (list 'wrapped (state-ref pre-state))))))
    (test-equal "pre-reload derived" '(wrapped survived-reload) (state-ref pre-derived))
    (with-exception-handler
      (lambda (ex)
        (set! %load-path old-lp)
        (raise-exception ex))
      (lambda ()
        (set! %load-path (cons scm-dir old-lp))
        (let ((rep (image-reload-module! img '(guixmacs compose snapshot))))
          (test-assert "image-reload-module! on (guixmacs compose snapshot) succeeded" (ok? rep))
          (test-assert "pre-reload <state-object> still satisfies state-object?"
                       (state-object? pre-state))
          (test-assert "pre-reload <derived-state> still satisfies derived-state?"
                       (derived-state? pre-derived))
          (test-equal "pre-reload value preserved" 'survived-reload (state-ref pre-state))
          (call-with-mutable-snapshot (lambda () (state-set! pre-state 'post-reload-val)))
          (test-equal "post-reload transaction commits cleanly" 'post-reload-val (state-ref pre-state))
          (test-equal "post-reload derived updates cleanly"
                      '(wrapped post-reload-val) (state-ref pre-derived))
          (snapshot-check-invariants! (list pre-state pre-derived) #:quiescent? #t)))
      #:unwind? #t)
    (set! %load-path old-lp)))

;;; ============================================================================
;;; Group 7: Seeded MVCC Oracle Fuzz (ddmin) & Deterministic 4-Fiber Stress (G8)
;;; ============================================================================

;; Pure immutable reference model for multi-snapshot MVCC verification:
;; Each snapshot slot in our model holds (kind parent-idx base-vec cur-vec mod-set disposed? applied?).
(define (generate-mvcc-fuzz-ops seed n-ops)
  (let ((rng (make-prng seed))
        (n-vars 6))
    (let loop ((i 0) (acc '()))
      (if (>= i n-ops)
          (reverse acc)
          (let ((choice (rng 100)))
            (loop
             (+ i 1)
             (cons
              (cond
               ((< choice 12) (list 'open-ro))
               ((< choice 26) (list 'open-mut))
               ((< choice 36) (list 'open-nested-mut (rng 6)))
               ((< choice 44) (list 'open-nested-ro (rng 6)))
               ((< choice 62) (list 'write (rng 7) (rng n-vars) (rng 200)))
               ((< choice 76) (list 'read (rng 7) (rng n-vars)))
               ((< choice 82) (list 'read-derived (rng 7)))
               ((< choice 91) (list 'apply (rng 6)))
               ((< choice 98) (list 'dispose (rng 6)))
               (else (list 'gc)))
              acc)))))))

(define (run-mvcc-oracle-trace ops)
  ;; Returns #f if all ops match the reference oracle, or an error description string on mismatch.
  (let* ((n-vars 6)
         (states (let ((v (make-vector n-vars)))
                   (do ((i 0 (+ i 1))) ((>= i n-vars) v)
                     (vector-set! v i (make-state i)))))
         (derived-sum (derived-state-of
                       (lambda ()
                         (+ (state-ref (vector-ref states 0))
                            (state-ref (vector-ref states 1))
                            (state-ref (vector-ref states 2))))))
         (g-model (vector 0 1 2 3 4 5))
         ;; Up to 6 active slots: each slot is #f or #(snap kind parent-entry base-vec cur-vec mod-list live?)
         (slots (make-vector 6 #f))
         (fail-msg #f))
    (define (cleanup!)
      (do ((i 0 (+ i 1))) ((>= i 6))
        (let ((e (vector-ref slots i)))
          (when e
            (vector-set! e 6 #f)
            (false-if-exception (snapshot-dispose! (vector-ref e 0)))
            (vector-set! slots i #f)))))
    (define (vec-copy v)
      (let* ((n (vector-length v))
             (out (make-vector n)))
        (do ((i 0 (+ i 1))) ((>= i n) out)
          (vector-set! out i (vector-ref v i)))))
    (define (find-free-slot)
      (let lp ((i 0))
        (cond ((>= i 6) #f)
              ((not (vector-ref slots i)) i)
              (else (lp (+ i 1))))))
    (define (slot-live? idx)
      (and (< idx 6) (vector-ref slots idx)))
    (with-exception-handler
      (lambda (ex)
        (cleanup!)
        (format #f "unexpected exception: ~a" ex))
      (lambda ()
        (let step ((rest ops) (step-idx 0))
          (unless (or (null? rest) fail-msg)
            (let ((op (car rest)))
              (case (car op)
                ((open-ro)
                 (let ((idx (find-free-slot)))
                   (when idx
                     (let ((s (take-snapshot)))
                       (vector-set! slots idx (vector s 'ro #f (vec-copy g-model) (vec-copy g-model) '() #t))))))
                ((open-mut)
                 (let ((idx (find-free-slot)))
                   (when idx
                     (let ((s (take-mutable-snapshot)))
                       (vector-set! slots idx (vector s 'mut #f (vec-copy g-model) (vec-copy g-model) '() #t))))))
                ((open-nested-mut)
                 (let ((pidx (cadr op))
                       (idx (find-free-slot)))
                   (when (and idx (slot-live? pidx))
                     (let ((pe (vector-ref slots pidx)))
                       (when (memq (vector-ref pe 1) '(mut nested-mut))
                         (let ((s (take-nested-mutable-snapshot (vector-ref pe 0))))
                           (vector-set! slots idx
                                        (vector s 'nested-mut pe
                                                (vec-copy (vector-ref pe 4))
                                                (vec-copy (vector-ref pe 4))
                                                '() #t))))))))
                ((open-nested-ro)
                 (let ((pidx (cadr op))
                       (idx (find-free-slot)))
                   (when (and idx (slot-live? pidx))
                     (let* ((pe (vector-ref slots pidx))
                            (s (take-nested-snapshot (vector-ref pe 0))))
                       (vector-set! slots idx
                                    (vector s 'ro #f
                                            (vec-copy (vector-ref pe 4))
                                            (vec-copy (vector-ref pe 4))
                                            '() #t))))))
                ((write)
                 (let ((target (cadr op))
                       (var-i (caddr op))
                       (val (cadddr op)))
                   (if (= target 6)
                       ;; Global write
                       (begin
                         (state-set! (vector-ref states var-i) val)
                         (vector-set! g-model var-i val))
                       (when (slot-live? target)
                         (let ((e (vector-ref slots target)))
                           (when (memq (vector-ref e 1) '(mut nested-mut))
                             (call-with-snapshot (vector-ref e 0)
                               (lambda ()
                                 (state-set! (vector-ref states var-i) val)))
                             (unless (eq? (vector-ref (vector-ref e 4) var-i) val)
                               (vector-set! (vector-ref e 4) var-i val)
                               (unless (memv var-i (vector-ref e 5))
                                 (vector-set! e 5 (cons var-i (vector-ref e 5)))))))))))
                ((read)
                 (let ((target (cadr op))
                       (var-i (caddr op)))
                   (if (= target 6)
                       (let ((got (state-ref (vector-ref states var-i)))
                             (exp (vector-ref g-model var-i)))
                         (unless (equal? got exp)
                           (set! fail-msg (format #f "step ~a global read v~a got ~s exp ~s"
                                                  step-idx var-i got exp))))
                       (when (slot-live? target)
                         (let* ((e (vector-ref slots target))
                                (got (call-with-snapshot (vector-ref e 0)
                                       (lambda () (state-ref (vector-ref states var-i)))))
                                (exp (vector-ref (vector-ref e 4) var-i)))
                           (unless (equal? got exp)
                             (set! fail-msg (format #f "step ~a slot ~a read v~a got ~s exp ~s"
                                                    step-idx target var-i got exp))))))))
                ((read-derived)
                 (let ((target (cadr op)))
                   (if (= target 6)
                       (let ((got (state-ref derived-sum))
                             (exp (+ (vector-ref g-model 0)
                                     (vector-ref g-model 1)
                                     (vector-ref g-model 2))))
                         (unless (equal? got exp)
                           (set! fail-msg (format #f "step ~a global derived got ~s exp ~s"
                                                  step-idx got exp))))
                       (when (slot-live? target)
                         (let* ((e (vector-ref slots target))
                                (cv (vector-ref e 4))
                                (got (call-with-snapshot (vector-ref e 0)
                                       (lambda () (state-ref derived-sum))))
                                (exp (+ (vector-ref cv 0) (vector-ref cv 1) (vector-ref cv 2))))
                           (unless (equal? got exp)
                             (set! fail-msg (format #f "step ~a slot ~a derived got ~s exp ~s"
                                                    step-idx target got exp))))))))
                ((apply)
                 (let ((idx (cadr op)))
                   (when (slot-live? idx)
                     (let ((e (vector-ref slots idx)))
                       (when (memq (vector-ref e 1) '(mut nested-mut))
                         (let* ((snap (vector-ref e 0))
                                (kind (vector-ref e 1))
                                (pe (vector-ref e 2))
                                (base (vector-ref e 3))
                                (cur  (vector-ref e 4))
                                (mods (vector-ref e 5))
                                (parent-live? (and pe (vector-ref pe 6)))
                                (target-vec (if (eq? kind 'mut) g-model (and parent-live? (vector-ref pe 4))))
                                (expected-ok?
                                 (and target-vec
                                      (every (lambda (vi)
                                               (or (eq? (vector-ref base vi) (vector-ref target-vec vi))
                                                   (eq? (vector-ref target-vec vi) (vector-ref cur vi))))
                                             mods)))
                                (res (snapshot-apply! snap)))
                           (cond
                            ((and expected-ok? (not (ok? res)))
                             (set! fail-msg (format #f "step ~a slot ~a expected ok apply, got err"
                                                    step-idx idx)))
                            ((and (not expected-ok?) (ok? res))
                             (set! fail-msg (format #f "step ~a slot ~a expected conflict, got ok"
                                                    step-idx idx)))
                            (expected-ok?
                             (for-each (lambda (vi)
                                         (let ((new-v (vector-ref cur vi)))
                                           (when (and parent-live?
                                                      (not (eq? (vector-ref target-vec vi) new-v))
                                                      (not (memv vi (vector-ref pe 5))))
                                             (vector-set! pe 5 (cons vi (vector-ref pe 5))))
                                           (vector-set! target-vec vi new-v)))
                                       mods)))
                           (vector-set! e 6 #f)
                           (snapshot-dispose! snap)
                           (vector-set! slots idx #f)))))))
                ((dispose)
                 (let ((idx (cadr op)))
                   (when (slot-live? idx)
                     (let ((e (vector-ref slots idx)))
                       (vector-set! e 6 #f)
                       (snapshot-dispose! (vector-ref e 0))
                       (vector-set! slots idx #f)))))
                ((gc)
                 (gc)))
              (when (and (not fail-msg) (= (modulo step-idx 50) 0))
                (snapshot-check-invariants! (cons derived-sum (vector->list states))))
              (step (cdr rest) (+ step-idx 1)))))
        (cleanup!)
        (unless fail-msg
          (snapshot-check-invariants! (cons derived-sum (vector->list states)) #:quiescent? #t))
        fail-msg)
      #:unwind? #t)))

(test-group "seeded-mvcc-oracle-fuzz-and-deterministic-fibers"
  ;; 1,500-op seeded oracle fuzzer with ddmin shrinking
  (call-with-seed-iterations
   "mvcc-oracle-fuzz"
   (lambda (seed _iter)
     (let* ((n-ops (test-operations 1500))
            (ops (generate-mvcc-fuzz-ops seed n-ops))
            (err-msg (run-mvcc-oracle-trace ops)))
       (when err-msg
         (let ((shrunk (shrink-failing-ops ops (lambda (cand) (and (run-mvcc-oracle-trace cand) #t)))))
           (report-shrunk-ops! "mvcc-oracle-fuzz" seed (length ops) shrunk)))
       (test-equal "MVCC oracle trace matched 100%" #f err-msg))))

  ;; 4-Fiber concurrent MVCC sum-conservation & observer stress under run-deterministic-fibers (G8)
  (call-with-seed-iterations
   "mvcc-deterministic-fibers"
   (lambda (seed _iter)
     (let ((a (make-state 1000))
           (b (make-state 1000))
           (c (make-state 1000))
           (sum-d #f)
           (fobs (make-frame-snapshot-observer)))
       (set! sum-d (derived-state-of
                    (lambda () (+ (state-ref a) (state-ref b) (state-ref c)))))
       (frame-observer-start! fobs)
       (let ((res
              (run-deterministic-fibers
               seed
               (lambda (progress!)
                 (let* ((fibers-mod (resolve-interface '(fibers)))
                        (ch-mod (resolve-interface '(fibers channels)))
                        (sched-mod (resolve-interface '(fibers scheduler)))
                        (spawn-fiber (module-ref fibers-mod 'spawn-fiber))
                        (make-channel (module-ref ch-mod 'make-channel))
                        (put-message (module-ref ch-mod 'put-message))
                        (get-message (module-ref ch-mod 'get-message))
                        (yield-current-task (module-ref sched-mod 'yield-current-task))
                        (done-ch (make-channel))
                        (writers-done (make-atomic-box 0))
                        (bad-sum (make-atomic-box #f))
                        (transfers-per-writer 100))
                   (define (spawn-transfer-writer! wid)
                     (spawn-fiber
                      (lambda ()
                        (let ((rng (make-prng (derive-seed seed wid))))
                          (let loop ((k 0))
                            (if (>= k transfers-per-writer)
                                (begin
                                  (atomic-next-id! writers-done)
                                  (put-message done-ch wid))
                                (let* ((delta (+ 1 (rng 7)))
                                       (pair-choice (rng 3))
                                       (r (try-with-mutable-snapshot
                                           (lambda ()
                                             (case pair-choice
                                               ((0) (state-update! a (lambda (x) (- x delta)))
                                                    (state-update! b (lambda (x) (+ x delta))))
                                               ((1) (state-update! b (lambda (x) (- x delta)))
                                                    (state-update! c (lambda (x) (+ x delta))))
                                               (else (state-update! c (lambda (x) (- x delta)))
                                                     (state-update! a (lambda (x) (+ x delta)))))))))
                                  (progress!)
                                  (yield-current-task)
                                  (if (ok? r)
                                      (loop (+ k 1))
                                      ;; Retry on optimistic conflict
                                      (loop k)))))))))
                   ;; Writer 1 & Writer 2
                   (spawn-transfer-writer! 1)
                   (spawn-transfer-writer! 2)
                   ;; Reader Fiber: continuously asserts a + b + c == 3000 inside pinned snapshots
                   (spawn-fiber
                    (lambda ()
                      (let loop ()
                        (call-with-snapshot
                         (lambda ()
                           (let ((s (+ (state-ref a) (state-ref b) (state-ref c)))
                                 (ds (state-ref sum-d)))
                             (unless (and (= s 3000) (= ds 3000))
                               (atomic-box-set! bad-sum (cons s ds))))))
                        (progress!)
                        (yield-current-task)
                        (if (< (atomic-box-ref writers-done) 2)
                            (loop)
                            (put-message done-ch 'reader)))))
                   ;; Observer drainer Fiber: observes sum-d (invariant 3000) and a (changes)
                   (spawn-fiber
                    (lambda ()
                      (let loop ((drains 0))
                        (frame-observer-observe-recompose! fobs 'sum-scope (lambda () (state-ref sum-d)))
                        (frame-observer-observe-draw! fobs 'a-scope (lambda () (state-ref a)))
                        (frame-observer-drain-recompose! fobs)
                        (frame-observer-drain-draw! fobs)
                        (progress!)
                        (yield-current-task)
                        (if (< (atomic-box-ref writers-done) 2)
                            (loop (+ drains 1))
                            (put-message done-ch 'observer)))))
                   ;; Wait for all 4 Fibers
                   (do ((i 0 (+ i 1))) ((>= i 4))
                     (get-message done-ch))
                   (list (atomic-box-ref bad-sum)
                         (+ (state-ref a) (state-ref b) (state-ref c))
                         (state-ref sum-d)))))))
         (frame-observer-stop! fobs)
         (test-equal "concurrent 4-Fiber conservation never observed torn sum" #f (car res))
         (test-equal "final sum a+b+c == 3000" 3000 (cadr res))
         (test-equal "final derived sum == 3000" 3000 (caddr res))
         (snapshot-check-invariants! (list a b c sum-d) #:quiescent? #t)))))

  ;; F-04a: Multi-pthread TOCTOU ghost-write, nested-branch, & apply/dispose races
  (let* ((thr-mod (resolve-interface '(ice-9 threads)))
         (spawn-thread (module-ref thr-mod 'call-with-new-thread))
         (join-thr (module-ref thr-mod 'join-thread))
         (shared (make-state 'clean))
         (d (derived-state-of (lambda () (list 'val (state-ref shared)))))
         (leaked? #f)
         (double-apply-bug? #f))
    ;; 1. 200 trials racing state-set!/make-state/state-ref/take-nested-* against snapshot-dispose!
    (do ((i 0 (+ i 1))) ((>= i 200))
      (let* ((m (take-mutable-snapshot))
             (go (make-atomic-box #f))
             (t-writer
              (spawn-thread
               (lambda ()
                 (let spin () (unless (atomic-box-ref go) (spin)))
                 (false-if-exception
                  (call-with-snapshot
                   m
                   (lambda ()
                     (false-if-exception (state-set! shared 'GHOST-LEAK))
                     (false-if-exception (make-state 'ghost-child))
                     (false-if-exception (state-ref d))
                     (let ((nr (false-if-exception (take-nested-snapshot m))))
                       (when nr (false-if-exception (snapshot-dispose! nr))))
                     (let ((nm (false-if-exception (take-nested-mutable-snapshot m))))
                       (when nm (false-if-exception (snapshot-dispose! nm))))))))))
             (t-disposer
              (spawn-thread
               (lambda ()
                 (atomic-box-set! go #t)
                 (false-if-exception (snapshot-dispose! m))))))
        (join-thr t-writer)
        (join-thr t-disposer)
        (false-if-exception (snapshot-dispose! m))
        (when (eq? (state-ref shared) 'GHOST-LEAK)
          (set! leaked? #t))))
    ;; 2. 100 trials racing snapshot-apply! vs snapshot-dispose!
    (do ((i 0 (+ i 1))) ((>= i 100))
      (let* ((m (take-mutable-snapshot))
             (go (make-atomic-box #f)))
        (call-with-snapshot m (lambda () (state-set! shared (cons 'apply-race i))))
        (let ((t1 (spawn-thread
                   (lambda ()
                     (let spin () (unless (atomic-box-ref go) (spin)))
                     (false-if-exception (snapshot-apply! m)))))
              (t2 (spawn-thread
                   (lambda ()
                     (atomic-box-set! go #t)
                     (false-if-exception (snapshot-dispose! m))))))
          (join-thr t1)
          (join-thr t2)
          (false-if-exception (snapshot-dispose! m)))))
    ;; 3. 100 trials racing double snapshot-apply! vs snapshot-apply!
    (do ((i 0 (+ i 1))) ((>= i 100))
      (let* ((m (take-mutable-snapshot))
             (go (make-atomic-box #f)))
        (call-with-snapshot m (lambda () (state-set! shared (cons 'double-apply i))))
        (let* ((t1 (spawn-thread
                    (lambda ()
                      (let spin () (unless (atomic-box-ref go) (spin)))
                      (let ((r (false-if-exception (snapshot-apply! m))))
                        (and r (ok? r))))))
               (t2 (spawn-thread
                    (lambda ()
                      (atomic-box-set! go #t)
                      (let ((r (false-if-exception (snapshot-apply! m))))
                        (and r (ok? r))))))
               (ok1 (join-thr t1))
               (ok2 (join-thr t2)))
          (false-if-exception (snapshot-dispose! m))
          (when (and ok1 ok2)
            (set! double-apply-bug? #t)))))
    (test-equal "F-04a: 2-pthread TOCTOU dispose race never leaked GHOST-LEAK" #f leaked?)
    (test-equal "F-04a: racing double snapshot-apply! succeeded at most once" #f double-apply-bug?)
    (test-assert "F-04a: quiescent MVCC invariants intact after 400 pthread races"
                 (snapshot-check-invariants! (list shared) #:quiescent? #t)))

  ;; F-04b: Post-lock <state-record> scrub/recycle read race (deterministic + 2-pthread hammer)
  (let* ((x (make-state 'alpha))
         (fired? #f)
         (uncommitted-m #f)
         (val
          (observe-reads
           (lambda (_obj)
             (unless fired?
               (set! fired? #t)
               ;; Advance and compact 'alpha record (sid -> 0, val -> #f), then recycle it in-place
               (call-with-mutable-snapshot (lambda () (state-set! x 'beta)))
               (call-with-mutable-snapshot (lambda () (state-set! x 'gamma)))
               (set! uncommitted-m (take-mutable-snapshot))
               (call-with-snapshot uncommitted-m
                                   (lambda () (state-set! x 'UNCOMMITTED-SECRET)))))
           (lambda () (state-ref x)))))
    (test-equal "F-04b: state-ref captured 'alpha before releasing lock & notifying observer"
                'alpha val)
    (when uncommitted-m (snapshot-dispose! uncommitted-m))
    (test-equal "F-04b: global settled at 'gamma after disposing uncommitted snapshot"
                'gamma (state-ref x))
    ;; 2-pthread unpinned global read/compact/recycle hammer
    (let* ((thr-mod (resolve-interface '(ice-9 threads)))
           (spawn-thread (module-ref thr-mod 'call-with-new-thread))
           (join-thr (module-ref thr-mod 'join-thread))
           (y (make-state (cons 'committed 0)))
           (dy (derived-state-of (lambda () (cdr (state-ref y)))))
           (done-box (make-atomic-box #f))
           (corrupt-box (make-atomic-box #f))
           (writer
            (spawn-thread
             (lambda ()
               (do ((i 1 (+ i 1))) ((> i 400))
                 (call-with-mutable-snapshot (lambda () (state-set! y (cons 'committed i))))
                 (when (= (modulo i 4) 0)
                   (let ((m (take-mutable-snapshot)))
                     (call-with-snapshot m (lambda () (state-set! y 'UNCOMMITTED-SECRET)))
                     (snapshot-dispose! m))))
               (atomic-box-set! done-box #t))))
           (reader
            (spawn-thread
             (lambda ()
               (let loop ((n 0))
                 (when (or (< n 2000) (not (atomic-box-ref done-box)))
                   (let ((v (state-ref y))
                         (dv (state-ref dy)))
                     (unless (and (pair? v)
                                  (eq? (car v) 'committed)
                                  (integer? (cdr v))
                                  (integer? dv))
                       (atomic-box-set! corrupt-box (list v dv))))
                   (when (< n 50000)
                     (loop (+ n 1)))))))))
      (join-thr writer)
      (join-thr reader)
      (test-equal "F-04b: 2-pthread unpinned global reads saw 0 scrubbed/uncommitted values"
                  #f (atomic-box-ref corrupt-box))
      (test-assert "F-04b: quiescent invariants intact after 2-pthread read/recycle hammer"
                   (snapshot-check-invariants! (list x y) #:quiescent? #t))))

  ;; F-04c: <derived-state> mid-compute disposal, applied make-state, & global-advance torn-cache defense
  (let* ((s-box (make-atomic-box #f))
         (d-disp (derived-state-of
                  (lambda ()
                    (let ((s (atomic-box-ref s-box)))
                      (when s (snapshot-dispose! s)))
                    'ghost-derived)))
         (ro (take-snapshot)))
    (atomic-box-set! s-box ro)
    (test-assert "F-04c: mid-compute snapshot disposal raises assertion error"
                 (raises-assertion?
                  (lambda ()
                    (call-with-snapshot ro (lambda () (state-ref d-disp))))))
    (snapshot-dispose! ro)
    ;; make-state inside an already-applied mutable snapshot must fail
    (let ((m (take-mutable-snapshot))
          (st (make-state 0)))
      (call-with-snapshot m (lambda () (state-set! st 1)))
      (test-assert "F-04c: snapshot-apply! succeeded" (ok? (snapshot-apply! m)))
      (test-assert "F-04c: make-state rejects already-applied mutable snapshot"
                   (raises-assertion?
                    (lambda ()
                      (call-with-snapshot m (lambda () (make-state 'late))))))
      (snapshot-dispose! m))
    ;; Unpinned global advance mid-derived-compute must NOT poison cache with torn sum
    (let* ((a (make-state 10))
           (b (make-state 10))
           (hook-armed? (make-atomic-box #t))
           (d-sum (derived-state-of
                   (lambda ()
                     (let ((va (state-ref a)))
                       (when (eq? (atomic-box-compare-and-swap! hook-armed? #t #f) #t)
                         (call-with-mutable-snapshot
                          (lambda ()
                            (state-set! a 20)
                            (state-set! b 20))))
                       (+ va (state-ref b)))))))
      (test-equal "F-04c: in-flight unpinned read returned 30" 30 (state-ref d-sum))
      (test-equal "F-04c: torn 30 was NOT cached at new global sid; settled read returns 40"
                  40 (state-ref d-sum))
      (test-assert "F-04c: quiescent invariants intact"
                   (snapshot-check-invariants! (list a b) #:quiescent? #t))))

  ;; F-04d: with-fast-lock M0.5 :cancel async interrupt resilience
  (let* ((fibers-mod (resolve-interface '(fibers)))
         (timers-mod (resolve-interface '(fibers timers)))
         (run-fibs (module-ref fibers-mod 'run-fibers))
         (f-sleep (module-ref timers-mod 'sleep))
         (st (make-state 1))
         (ds (derived-state-of (lambda () (+ 1 (state-ref st)))))
         (all-interrupted? #t))
    (run-fibs
     (lambda ()
       (let ((img (make-live-image))
             (eval-mod (make-module)))
         (beautify-user-module! eval-mod)
         (module-use! eval-mod (resolve-interface '(guixmacs compose snapshot)))
         (module-define! eval-mod 'st st)
         (module-define! eval-mod 'ds ds)
         (do ((round 0 (+ round 1))) ((>= round 6))
           (let ((h (image-eval-async
                     img
                     "(let loop ((n 0))\n  (state-ref st)\n  (state-ref ds)\n  (state-record-count st)\n  (snapshot-has-pending-changes? (global-snapshot))\n  (loop (+ n 1)))\n"
                     #:module eval-mod)))
             (f-sleep 0.015)
             (eval-handle-interrupt! h)
             (let ((res (eval-handle-await h)))
               (f-sleep 0.05)
               (unless (and (err? res)
                            (eq? (eval-error-kind (err-error res)) 'interrupted))
                 (set! all-interrupted? #f)))))))
     #:parallelism 2 #:hz 100)
    (test-equal "F-04d: all 6 preemptive :cancel rounds interrupted cleanly" #t all-interrupted?)
    (call-with-mutable-snapshot (lambda () (state-set! st 42)))
    (test-equal "F-04d: %snapshot-lock not wedged after :cancel interrupts" 43 (state-ref ds))
    (test-assert "F-04d: quiescent invariants intact after :cancel stress"
                 (snapshot-check-invariants! (list st ds) #:quiescent? #t))))

;;; ============================================================================
;;; Group 8: M2A High-Severity Hardening Regressions (F-05 through F-09)
;;; ============================================================================

(test-group "m2a-high-severity-regressions"
  ;; F-05a: Uncommitted 'nested-read-only derived evaluation must NOT corrupt baseline sid=1
  (let* ((x (make-state 1))
         (d (derived-state-of (lambda () (* 10 (state-ref x)))))
         (m (take-mutable-snapshot)))
    (call-with-snapshot m (lambda () (state-set! x 999)))
    (let ((nro (take-nested-snapshot m)))
      (test-equal "F-05a: nested-read-only sees uncommitted derived 9990"
                  9990 (call-with-snapshot nro (lambda () (state-ref d))))
      (snapshot-dispose! nro))
    (snapshot-dispose! m)
    (test-equal "F-05a: global derived is NOT polluted after abort"
                #f (derived-state-cached? d))
    (test-equal "F-05a: global derived evaluates cleanly to 10"
                10 (state-ref d))
    (test-assert "F-05a: quiescent invariants intact"
                 (snapshot-check-invariants! (list x d) #:quiescent? #t)))

  ;; F-05b: <derived-state> scrubs aborted records & compacts obscured records
  (let* ((x (make-state 0))
         (d (derived-state-of (lambda () (* 2 (state-ref x)))))
         (_ (state-ref d))
         (ro (take-snapshot)))
    ;; 50 aborted mutable snapshots while ro is pinned
    (do ((i 1 (+ i 1))) ((> i 50))
      (let ((m (take-mutable-snapshot)))
        (call-with-snapshot m
                            (lambda ()
                              (state-set! x i)
                              (state-ref d)))
        (snapshot-dispose! m)))
    ;; 20 nested-mutable snapshots applied into aborted parent
    (do ((i 100 (+ i 1))) ((>= i 120))
      (let ((parent (take-mutable-snapshot)))
        (call-with-snapshot
         parent
         (lambda ()
           (let ((child (take-nested-mutable-snapshot parent)))
             (call-with-snapshot child
                                 (lambda ()
                                   (state-set! x i)
                                   (state-ref d)))
             (snapshot-apply! child)
             (snapshot-dispose! child))))
        (snapshot-dispose! parent)))
    (test-assert "F-05b: derived record chain bounded across 70 aborts (<= 3)"
                 (<= (state-record-count d) 3))
    (test-equal "F-05b: derived active record count stayed 1 across aborts"
                1 (state-active-record-count d))
    (snapshot-dispose! ro)
    ;; 50 committed global advances must compact obscured derived records
    (do ((i 1 (+ i 1))) ((> i 50))
      (call-with-mutable-snapshot (lambda () (state-set! x i)))
      (state-ref d))
    (test-assert "F-05b: derived record chain compacts across 50 commits (<= 2)"
                 (<= (state-record-count d) 2))
    (test-assert "F-05b: quiescent invariants intact"
                 (snapshot-check-invariants! (list x d) #:quiescent? #t)))

  ;; F-06a: Custom <merge-policy> reading MVCC state inside equivalent? without deadlock
  (let* ((eps (make-state 5))
         (eps-d (derived-state-of (lambda () (state-ref eps))))
         (approx-policy (make-merge-policy
                         'approx
                         (lambda (a b) (<= (abs (- a b)) (state-ref eps-d)))
                         #f))
         (s (make-state 10 #:policy approx-policy))
         (ds (derived-state-of (lambda () (state-ref s)) #:policy approx-policy))
         (observed '()))
    (observe-reads
     (lambda (obj) (set! observed (cons obj observed)))
     (lambda ()
       (state-set! s 13)
       (test-equal "F-06a: approx state-set! within eps coalesced (no deadlock)"
                   10 (state-ref s))
       (call-with-mutable-snapshot (lambda () (state-set! s 20)))
       (test-equal "F-06a: approx state-set! beyond eps committed"
                   20 (state-ref s))
       (test-equal "F-06a: approx derived-state evaluated cleanly"
                   20 (state-ref ds))))
    (test-equal "F-06a: custom policy reads did not leak into outer observe-reads"
                #f (and (memq eps observed) #t))
    (test-equal "F-06a: custom policy derived reads did not leak into outer observe-reads"
                #f (and (memq eps-d observed) #t))
    (call-with-mutable-snapshot (lambda () (state-set! s 23)))
    (test-equal "F-06a: approx derived-state coalesced 23 -> 20"
                20 (state-ref ds))
    (test-assert "F-06a: quiescent invariants intact"
                 (snapshot-check-invariants! (list eps eps-d s ds) #:quiescent? #t)))

  ;; F-06b: Custom <merge-policy> reading MVCC state inside merge (top-level, nested, 2-pthread retry)
  (let* ((mode (make-state 'sum))
         (delta-policy (make-merge-policy
                        'delta
                        equal?
                        (lambda (prev cur app)
                          (if (eq? (state-ref mode) 'sum)
                              (ok (+ cur (- app prev)))
                              #f))))
         (cnt (make-state 10 #:policy delta-policy)))
    ;; Top-level concurrent conflict merge
    (let ((m1 (take-mutable-snapshot))
          (m2 (take-mutable-snapshot)))
      (call-with-snapshot m1 (lambda () (state-set! cnt 15)))
      (call-with-snapshot m2 (lambda () (state-set! cnt 17)))
      (test-assert "F-06b: top m1 apply ok" (ok? (snapshot-apply! m1)))
      (test-assert "F-06b: top m2 custom merge reading global ok" (ok? (snapshot-apply! m2)))
      (snapshot-dispose! m1)
      (snapshot-dispose! m2)
      (test-equal "F-06b: top custom merge summed deltas to 22" 22 (state-ref cnt)))
    ;; Nested concurrent conflict merge
    (let ((parent (take-mutable-snapshot)))
      (call-with-snapshot
       parent
       (lambda ()
         (let ((child (take-nested-mutable-snapshot parent)))
           (state-set! cnt 25)
           (call-with-snapshot child (lambda () (state-set! cnt 30)))
           (test-assert "F-06b: nested custom merge ok" (ok? (snapshot-apply! child)))
           (snapshot-dispose! child))))
      (test-assert "F-06b: parent apply ok" (ok? (snapshot-apply! parent)))
      (snapshot-dispose! parent)
      (test-equal "F-06b: nested custom merge summed deltas to 33" 33 (state-ref cnt)))
    ;; 2-pthread concurrent commit stress with custom merge policy (40 increments per thread)
    (let* ((thr-mod (resolve-interface '(ice-9 threads)))
           (spawn-thread (module-ref thr-mod 'call-with-new-thread))
           (join-thr (module-ref thr-mod 'join-thread))
           (p-cnt (make-state 0 #:policy delta-policy))
           (run-worker
            (lambda ()
              (do ((k 0 (+ k 1))) ((>= k 40))
                (call-with-mutable-snapshot
                 (lambda () (state-update! p-cnt (lambda (v) (+ v 1))))))))
           (t1 (spawn-thread run-worker))
           (t2 (spawn-thread run-worker)))
      (join-thr t1)
      (join-thr t2)
      (test-equal "F-06b: 2-pthread custom merge conserved all 80 increments"
                  80 (state-ref p-cnt))
      (test-assert "F-06b: quiescent invariants intact"
                   (snapshot-check-invariants! (list mode cnt p-cnt) #:quiescent? #t))))

  ;; F-07a: Apply-observer exception or prompt-abort leaves zero leaked pins/open IDs
  (let* ((g (make-state 0))
         (tag (make-prompt-tag 'f07-abort))
         (mode-box (make-atomic-box 'throw))
         (unsub (register-apply-observer!
                 (lambda (_mods _snap)
                   (case (atomic-box-ref mode-box)
                     ((throw) (error "observer boom"))
                     ((abort) (abort-to-prompt tag 'aborted)))))))
    (for-each
     (lambda (mode)
       (atomic-box-set! mode-box mode)
       (for-each
        (lambda (thunk)
          (state-set! g (+ (state-ref g) 1))
          (call-with-prompt
           tag
           (lambda () (false-if-exception (thunk)))
           (lambda (_k _v) #f))
          (test-assert (format #f "F-07a: quiescent immediately after ~a" mode)
                       (snapshot-check-invariants! (list g) #:quiescent? #t)))
        (list (lambda () (take-snapshot))
              (lambda () (take-mutable-snapshot))
              (lambda () (call-with-snapshot (lambda () 'ok)))
              (lambda () (call-with-mutable-snapshot (lambda () 'ok))))))
     '(throw abort))
    (unsub))

  ;; F-07b: %test-yield-hook exception & M0.5-style :cancel abort inside take-*/call-with-* leaks zero pins
  (let* ((g (make-state 0))
         (tag (make-prompt-tag 'f07-yield)))
    (for-each
     (lambda (mode)
       (for-each
        (lambda (thunk)
          (let ((cbox (make-atomic-box '())))
            (call-with-prompt
             tag
             (lambda ()
               (parameterize ((%eval-cleanup-box cbox)
                              (%test-yield-hook
                               (lambda ()
                                 (case mode
                                   ((throw) (error "yield boom"))
                                   ((cancel)
                                    (for-each (lambda (fn) (fn))
                                              (atomic-box-swap! cbox '()))
                                    (abort-to-prompt tag 'yield-abort))))))
                 (false-if-exception (thunk))))
             (lambda (_k _v) #f)))
          (test-assert (format #f "F-07b: quiescent immediately after yield-hook ~a" mode)
                       (snapshot-check-invariants! (list g) #:quiescent? #t)))
        (list (lambda () (take-snapshot))
              (lambda () (take-mutable-snapshot))
              (lambda () (call-with-snapshot (lambda () 'ok)))
              (lambda () (call-with-mutable-snapshot (lambda () 'ok))))))
     '(throw cancel)))

  ;; F-08a: <frame-snapshot-observer> commits all phases/scopes before firing on-dirty!
  (let* ((sr (make-state 0))
         (sl (make-state 0))
         (sd (make-state 0))
         (first-seen-phases #f)
         (dirty-calls '())
         (fobs #f))
    (set! fobs
          (make-frame-snapshot-observer
           #:on-dirty! (lambda (ph)
                         (set! dirty-calls (cons ph dirty-calls))
                         (unless first-seen-phases
                           (set! first-seen-phases (frame-observer-dirty-phases fobs))))))
    (frame-observer-start! fobs)
    (frame-observer-observe-recompose! fobs 'r1 (lambda () (state-ref sr)))
    (frame-observer-observe-recompose! fobs 'r2 (lambda () (state-ref sr)))
    (frame-observer-observe-layout! fobs 'l1 (lambda () (state-ref sl)))
    (frame-observer-observe-layout! fobs 'l2 (lambda () (state-ref sl)))
    (frame-observer-observe-draw! fobs 'd1 (lambda () (state-ref sd)))
    (frame-observer-observe-draw! fobs 'd2 (lambda () (state-ref sd)))
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! sr 1)
       (state-set! sl 1)
       (state-set! sd 1)))
    (test-equal "F-08a: first on-dirty! already sees all 3 dirty phases"
                '(recompose layout draw) first-seen-phases)
    (test-equal "F-08a: on-dirty! fired once per newly dirtied phase"
                '(recompose layout draw) (reverse dirty-calls))
    (let ((rq (frame-observer-drain-recompose! fobs))
          (lq (frame-observer-drain-layout! fobs))
          (dq (frame-observer-drain-draw! fobs)))
      (test-assert "F-08a: recompose queue holds both r1 and r2"
                   (and (= (length rq) 2) (memq 'r1 rq) (memq 'r2 rq) #t))
      (test-assert "F-08a: layout queue holds both l1 and l2"
                   (and (= (length lq) 2) (memq 'l1 lq) (memq 'l2 lq) #t))
      (test-assert "F-08a: draw queue holds both d1 and d2"
                   (and (= (length dq) 2) (memq 'd1 dq) (memq 'd2 dq) #t)))
    (frame-observer-stop! fobs))

  ;; F-08b: 4-worker Fibers concurrent atomic commit vs drain sees 0 torn frames
  (let* ((fibers-mod (resolve-interface '(fibers)))
         (ch-mod (resolve-interface '(fibers channels)))
         (run-fibs (module-ref fibers-mod 'run-fibers))
         (spawn-fiber (module-ref fibers-mod 'spawn-fiber))
         (make-channel (module-ref ch-mod 'make-channel))
         (put-message (module-ref ch-mod 'put-message))
         (get-message (module-ref ch-mod 'get-message))
         (s-a (make-state 0))
         (s-b (make-state 0))
         (torn-box (make-atomic-box #f))
         (n-commits 150))
    (run-fibs
     (lambda ()
       (let* ((wake-ch (make-channel))
              (done-ch (make-channel))
              (fobs (make-frame-snapshot-observer
                     #:on-dirty! (lambda (ph)
                                   (when (eq? ph 'recompose)
                                     (put-message wake-ch 'dirty))))))
         (frame-observer-start! fobs)
         (frame-observer-observe-recompose! fobs 'scope-a (lambda () (state-ref s-a)))
         (frame-observer-observe-recompose! fobs 'scope-b (lambda () (state-ref s-b)))
         (spawn-fiber
          (lambda ()
            (let loop ()
              (let ((msg (get-message wake-ch)))
                (if (eq? msg 'stop)
                    (put-message done-ch 'consumer-done)
                    (let ((items (frame-observer-drain-recompose! fobs)))
                      (when (pair? items)
                        (unless (and (memq 'scope-a items) (memq 'scope-b items))
                          (atomic-box-set! torn-box items)))
                      (loop)))))))
         (spawn-fiber
          (lambda ()
            (do ((i 1 (+ i 1))) ((> i n-commits))
              (call-with-mutable-snapshot
               (lambda ()
                 (state-set! s-a i)
                 (state-set! s-b i))))
            (put-message wake-ch 'stop)
            (put-message done-ch 'producer-done)))
         (get-message done-ch)
         (get-message done-ch)
         (frame-observer-stop! fobs)))
     #:parallelism 4 #:hz 100)
    (test-equal "F-08b: 4-worker Fibers observed 0 torn frames across 150 atomic commits"
                #f (atomic-box-ref torn-box)))

  ;; F-09a: without-read-observation suppresses snapshot-read-observer across derived & observe-reads
  (let* ((x (make-state 5))
         (d (derived-state-of (lambda () (* 2 (state-ref x)))))
         (spy-reads '())
         (inner-reads '())
         (inner-spy-reads '())
         (ro (take-snapshot #:read-observer (lambda (o) (set! spy-reads (cons o spy-reads))))))
    (call-with-snapshot
     ro
     (lambda ()
       (without-read-observation
        (lambda ()
          (test-equal "F-09a: derived evaluated cleanly inside without-read-observation"
                      10 (state-ref d))
          (observe-reads
           (lambda (o) (set! inner-reads (cons o inner-reads)))
           (lambda () (state-ref x)))
          (let ((inner-ro (take-snapshot
                           #:read-observer (lambda (o)
                                             (set! inner-spy-reads (cons o inner-spy-reads))))))
            (call-with-snapshot inner-ro (lambda () (state-ref x)))
            (snapshot-dispose! inner-ro))))))
    (snapshot-dispose! ro)
    (test-equal "F-09a: enclosing snapshot-read-observer saw 0 reads" '() spy-reads)
    (test-equal "F-09a: explicit inner observe-reads still captured x" (list x) inner-reads)
    (test-equal "F-09a: explicit inner snapshot-read-observer still captured x"
                (list x) inner-spy-reads))

  ;; F-09b: Non-evaluating derived-state-cached?, derived-state-peek-cached, derived-state-cached-dependencies
  (let* ((src (make-state 10))
         (flag (make-state #f))
         (d-num (derived-state-of (lambda () (+ 5 (state-ref src)))))
         (d-false (derived-state-of (lambda () (state-ref flag))))
         (ro (take-snapshot)))
    (test-equal "F-09b: unevaluated cached? is #f" #f (derived-state-cached? d-num))
    (test-equal "F-09b: unevaluated peek-cached returns default"
                'miss (derived-state-peek-cached d-num 'miss))
    (test-equal "F-09b: unevaluated cached-dependencies is ()"
                '() (derived-state-cached-dependencies d-num))
    (test-equal "F-09b: zero recomputes after unevaluated queries"
                0 (derived-state-recompute-count d-num))
    (test-equal "F-09b: evaluate d-num" 15 (state-ref d-num))
    (test-equal "F-09b: evaluated cached? is #t" #t (derived-state-cached? d-num))
    (test-equal "F-09b: evaluated peek-cached returns 15"
                15 (derived-state-peek-cached d-num 'miss))
    (test-equal "F-09b: evaluated cached-dependencies returns (src)"
                (list src) (derived-state-cached-dependencies d-num))
    ;; #f cached value must NOT be confused with cache miss
    (test-equal "F-09b: evaluate d-false" #f (state-ref d-false))
    (test-equal "F-09b: d-false cached? is #t" #t (derived-state-cached? d-false))
    (test-equal "F-09b: d-false peek-cached returns #f, NOT fallback 'miss"
                #f (derived-state-peek-cached d-false 'miss))
    ;; Mutate src -> d-num becomes stale without recomputing
    (call-with-mutable-snapshot (lambda () (state-set! src 20)))
    (test-equal "F-09b: stale cached? is #f" #f (derived-state-cached? d-num))
    (test-equal "F-09b: stale peek-cached returns fallback 'miss"
                'miss (derived-state-peek-cached d-num 'miss))
    (test-equal "F-09b: stale queries did not bump recompute-count"
                1 (derived-state-recompute-count d-num))
    ;; Disposed snapshot rejects all three helpers
    (snapshot-dispose! ro)
    (test-assert "F-09b: disposed cached? raises assertion"
                 (raises-assertion? (lambda () (call-with-snapshot ro (lambda () (derived-state-cached? d-num))))))
    (test-assert "F-09b: disposed peek-cached raises assertion"
                 (raises-assertion? (lambda () (call-with-snapshot ro (lambda () (derived-state-peek-cached d-num))))))
    (test-assert "F-09b: disposed cached-dependencies raises assertion"
                 (raises-assertion? (lambda () (call-with-snapshot ro (lambda () (derived-state-cached-dependencies d-num))))))))

;;; ============================================================================
;;; Group 9: M2A Medium-Severity Hardening Regressions (F-10 through F-12)
;;; ============================================================================

(test-group "m2a-medium-severity-regressions"
  ;; F-10a: Top-level & nested A -> B -> A net no-op commit pruning
  (let* ((x (make-state 10))
         (y (make-state 100))
         (d (derived-state-of (lambda () (* 3 (state-ref x)))))
         (fobs (make-frame-snapshot-observer))
         (apply-count 0)
         (unsub (register-apply-observer!
                 (lambda (_mods _snap)
                   (set! apply-count (+ apply-count 1))))))
    (test-equal "F-10a: prime derived-state d = 30" 30 (state-ref d))
    (test-equal "F-10a: initial recompute count is 1" 1 (derived-state-recompute-count d))
    (frame-observer-start! fobs)
    (frame-observer-observe-recompose! fobs 'x-scope (lambda () (state-ref x)))
    (frame-observer-observe-recompose! fobs 'y-scope (lambda () (state-ref y)))
    ;; Top-level A -> B -> A net no-op
    (let ((m (take-mutable-snapshot)))
      (call-with-snapshot m (lambda ()
                              (state-set! x 20)
                              (state-set! x 10)))
      (let ((res (snapshot-apply! m)))
        (snapshot-dispose! m)
        (test-equal "F-10a: top-level no-op apply returns (ok ())" (ok '()) res)
        (test-equal "F-10a: top-level no-op fired 0 apply-observers" 0 apply-count)
        (test-equal "F-10a: top-level no-op dirtied 0 frame phases"
                    '() (frame-observer-dirty-phases fobs))
        (test-equal "F-10a: derived-state stayed 30 with 0 extra recomputes"
                    '(30 1) (list (state-ref d) (derived-state-recompute-count d)))))
    ;; Newly make-state'd object inside mutable snapshot still commits (base-rec=#f, cur-rec=#f)
    (let ((m2 (take-mutable-snapshot))
          (fresh #f))
      (call-with-snapshot m2 (lambda () (set! fresh (make-state 'brand-new))))
      (let ((res (snapshot-apply! m2)))
        (snapshot-dispose! m2)
        (test-equal "F-10a: newly created state object still commits" (ok (list fresh)) res)
        (test-equal "F-10a: newly created state object readable globally"
                    'brand-new (state-ref fresh))))
    ;; Reset counters before mixed commit
    (set! apply-count 0)
    (frame-observer-drain-recompose! fobs)
    ;; Mixed transaction: x does A -> B -> A (no-op), y changes 100 -> 200
    (let ((m3 (take-mutable-snapshot)))
      (call-with-snapshot m3 (lambda ()
                              (state-set! x 20)
                              (state-set! x 10)
                              (state-set! y 200)))
      (let ((res (snapshot-apply! m3)))
        (snapshot-dispose! m3)
        (test-equal "F-10a: mixed apply returns only (ok (y))" (ok (list y)) res)
        (test-equal "F-10a: mixed apply fired 1 apply-observer" 1 apply-count)
        (test-equal "F-10a: mixed apply dirtied only y-scope"
                    '(y-scope) (frame-observer-drain-recompose! fobs))
        (test-equal "F-10a: mixed apply left derived-state d recompute count at 1"
                    1 (derived-state-recompute-count d))))
    ;; Nested-mutable A -> B -> A net no-op must NOT dirty parent or cause false conflict
    (let ((parent (take-mutable-snapshot)))
      (call-with-snapshot
       parent
       (lambda ()
         (let ((nm (take-nested-mutable-snapshot parent)))
           (call-with-snapshot nm (lambda ()
                                    (state-set! x 50)
                                    (state-set! x 10)))
           (let ((res (snapshot-apply! nm)))
             (snapshot-dispose! nm)
             (test-equal "F-10a: nested no-op apply returns (ok ())" (ok '()) res)
             (test-equal "F-10a: nested no-op leaves parent modified list empty"
                         '() (snapshot-modified parent))))))
      ;; Concurrent global write to x must succeed cleanly against unmodified parent
      (call-with-mutable-snapshot (lambda () (state-set! x 77)))
      (let ((pres (snapshot-apply! parent)))
        (snapshot-dispose! parent)
        (test-equal "F-10a: parent applies cleanly without false conflict" (ok '()) pres)
        (test-equal "F-10a: global x preserved concurrent write 77" 77 (state-ref x))))
    (unsub)
    (frame-observer-stop! fobs)
    (test-assert "F-10a: quiescent invariants intact"
                 (snapshot-check-invariants! (list x y d) #:quiescent? #t)))

  ;; F-10b: A -> B -> A with live rotated nested-read-only child & custom <merge-policy>
  (let* ((sx (make-state "hello" #:policy %structural-equality-policy))
         (m (take-mutable-snapshot)))
    (call-with-snapshot m (lambda () (state-set! sx "world")))
    (let ((nro (take-nested-snapshot m)))
      (call-with-snapshot m (lambda () (state-set! sx (string-copy "hello"))))
      (let ((res (snapshot-apply! m)))
        (snapshot-dispose! m)
        (test-equal "F-10b: rotated no-op apply returns (ok ())" (ok '()) res)
        (test-equal "F-10b: global sees reverted hello while nro is live"
                    "hello" (state-ref sx))
        (test-equal "F-10b: live rotated nro still sees world"
                    "world" (call-with-snapshot nro (lambda () (state-ref sx)))))
      (snapshot-dispose! nro)
      (test-equal "F-10b: global still sees hello after nro disposed"
                  "hello" (state-ref sx))
      (test-assert "F-10b: quiescent invariants intact after rotated no-op"
                   (snapshot-check-invariants! (list sx) #:quiescent? #t))))
  (let* ((eps (make-state 5))
         (approx-policy (make-merge-policy
                         'approx-noop
                         (lambda (a b) (<= (abs (- a b)) (state-ref eps)))
                         #f))
         (s (make-state 10 #:policy approx-policy))
         (apply-count 0)
         (unsub (register-apply-observer!
                 (lambda (_mods _snap)
                   (set! apply-count (+ apply-count 1)))))
         (m (take-mutable-snapshot)))
    (call-with-snapshot m (lambda ()
                            (state-set! s 30)
                            (state-set! s 12)))
    (let ((res (snapshot-apply! m)))
      (snapshot-dispose! m)
      (unsub)
      (test-equal "F-10b: custom policy no-op apply returns (ok ()) without deadlock"
                  (ok '()) res)
      (test-equal "F-10b: custom policy no-op fired 0 apply-observers" 0 apply-count)
      (test-equal "F-10b: custom policy no-op kept s at 10" 10 (state-ref s))
      (test-assert "F-10b: quiescent invariants intact after custom no-op"
                   (snapshot-check-invariants! (list eps s) #:quiescent? #t))))

  ;; F-11a: <snapshot-id-set> 60-bit fixnum boundary & s64vector spill safety
  (let* ((max-id #x0fffffffffffffff)
         (s0 (snapshot-id-set-set %empty-snapshot-id-set 1))
         (s1 (snapshot-id-set-set s0 200))
         (s2 (snapshot-id-set-set s1 max-id))
         (cleared (snapshot-id-set-clear
                   (snapshot-id-set-clear
                    (snapshot-id-set-clear s2 max-id) 200) 1)))
    (test-equal "F-11a: 60-bit max-id, 200, and 1 all present after spill"
                '(#t #t #t)
                (list (snapshot-id-set-has? s2 1)
                      (snapshot-id-set-has? s2 200)
                      (snapshot-id-set-has? s2 max-id)))
    (test-equal "F-11a: lowest across spilled s64vector is 1" 1 (snapshot-id-set-lowest s2))
    (test-equal "F-11a: sorted list preserves 60-bit boundary"
                (list 1 200 max-id) (snapshot-id-set->list s2))
    (test-equal "F-11a: clearing all three returns canonical empty set"
                #t (snapshot-id-set-empty? cleared))
    (test-assert "F-11a: set rejects max-id + 1"
                 (raises-assertion?
                  (lambda () (snapshot-id-set-set %empty-snapshot-id-set (+ max-id 1)))))
    (test-assert "F-11a: set rejects (ash 1 70)"
                 (raises-assertion?
                  (lambda () (snapshot-id-set-set %empty-snapshot-id-set (ash 1 70)))))
    (test-equal "F-11a: has? returns #f for max-id + 1 and (ash 1 70)"
                '(#f #f)
                (list (snapshot-id-set-has? s2 (+ max-id 1))
                      (snapshot-id-set-has? s2 (ash 1 70))))
    (test-assert "F-11a: clear ignores out-of-range exact integers without s64vector error"
                 (and (eq? s2 (snapshot-id-set-clear s2 0))
                      (eq? s2 (snapshot-id-set-clear s2 -5))
                      (eq? s2 (snapshot-id-set-clear s2 (+ max-id 1)))
                      (eq? s2 (snapshot-id-set-clear s2 (ash 1 70))))))

  ;; F-11b: Non-zero 60-bit record stamp wraparound & applied nested-mutable make-state rejection
  (let ((next-stamp-fn (@@ (guixmacs compose snapshot) next-record-stamp))
        (max-stamp (@@ (guixmacs compose snapshot) %max-stamp)))
    (test-equal "F-11b: next-record-stamp increments 1 -> 2" 2 (next-stamp-fn 1))
    (test-equal "F-11b: next-record-stamp wraps %max-stamp -> 1 (never 0)"
                1 (next-stamp-fn max-stamp)))
  (let* ((parent (take-mutable-snapshot))
         (nm (take-nested-mutable-snapshot parent)))
    (test-assert "F-11b: nested-mutable applies cleanly" (ok? (snapshot-apply! nm)))
    (test-assert "F-11b: make-state inside applied nested-mutable raises assertion"
                 (raises-assertion?
                  (lambda () (call-with-snapshot nm (lambda () (make-state 'nope))))))
    (snapshot-dispose! nm)
    (snapshot-dispose! parent))

  ;; F-12a: snapshot-check-invariants! validates <derived-state> and rejects invalid objects
  (test-assert "F-12a: non-state object rejected by snapshot-check-invariants!"
               (raises-assertion?
                (lambda () (snapshot-check-invariants! (list 'not-a-state)))))
  (let* ((x (make-state 5))
         (d (derived-state-of (lambda () (+ (state-ref x) 1)))))
    (test-equal "F-12a: initial derived value" 6 (state-ref d))
    (call-with-mutable-snapshot (lambda () (state-set! x 10)))
    (test-equal "F-12a: updated derived value" 11 (state-ref d))
    (test-assert "F-12a: snapshot-check-invariants! accepts <state-object> and <derived-state>"
                 (snapshot-check-invariants! (list x d) #:quiescent? #t))))

(finish-test-suite! "guixmacs-snapshot-mvcc")
