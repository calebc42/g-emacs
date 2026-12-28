;;; guixmacs --- Dual-Gap SlotTable (5 x int32 Groups + #() Slots) & Anchors (M2B)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Implements Jetpack Compose-style contiguous gap-buffered SlotTable:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports
;;;   - INV-F1: Zero dynamic-wind barriers (uses call-with-eval-cleanup)
;;;   - INV-CMP1: 5 x int32 s32vector groups + #() slots dual-gap buffer with
;;;               O(1) parallel <slot-anchor> table and %slot-empty GC scrubbing
;;;   - INV-CMP4: Zero-allocation <slot-reader> (uses PARENT/SIZE directly, no cons stack)
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs compose slot-table)
  #:use-module (srfi srfi-4)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (guixmacs result)
  #:use-module (guixmacs util)
  #:export (;; Sentinels & constants
            %slot-empty
            slot-empty?
            %root-group-key
            %node-group-key
            %movable-group-key
            %provider-group-key
            %reuse-group-key
            ;; Table & metadata
            <slot-table>
            slot-table?
            make-slot-table
            slot-table-empty?
            slot-table-group-count
            slot-table-slot-count
            slot-table-version
            slot-table-active-readers
            slot-table-has-writer?
            slot-table-reset!
            ;; Anchors
            <slot-anchor>
            slot-anchor?
            slot-table-anchor
            slot-anchor-valid?
            slot-anchor->group-index
            ;; Zero-allocation SlotReader
            <slot-reader>
            slot-reader?
            open-slot-reader
            close-slot-reader!
            call-with-slot-reader
            reader-table
            reader-current-group
            reader-current-end
            reader-parent
            reader-group-key
            reader-group-is-node?
            reader-group-node-count
            reader-group-raw-node-count
            reader-group-size
            reader-group-has-object-key?
            reader-group-object-key
            reader-group-has-aux?
            reader-group-aux
            reader-group-node
            reader-group-has-mark?
            reader-at-group-end?
            reader-start-group!
            reader-end-group!
            reader-skip-group!
            reader-reposition!
            reader-next-slot!
            reader-current-user-slot-offset
            reader-slot-at
            reader-user-slot-count
            reader-user-slot-at
            ;; Mutating SlotWriter
            <slot-writer>
            slot-writer?
            open-slot-writer
            close-slot-writer!
            call-with-slot-writer
            writer-table
            writer-current-group
            writer-parent
            writer-advance!
            writer-seek-to-anchor!
            writer-start-group!
            writer-start-node-group!
            writer-end-group!
            writer-skip-group!
            writer-update-slot!
            writer-update-user-slot-at!
            writer-append-slot!
            writer-update-aux!
            writer-update-aux-at!
            writer-update-node!
            writer-update-node-at!
            writer-mark-ancestors!
            writer-clear-mark!
            writer-remove-group!
            writer-move-group!
            writer-move-from!
            writer-insert-from-table!
            writer-ensure-started!
            ;; Direct non-mutating table queries & invariant checker
            slot-table-group-key
            slot-table-group-parent
            slot-table-group-size
            slot-table-group-is-node?
            slot-table-group-raw-node-count
            slot-table-group-effective-node-count
            slot-table-group-node
            slot-table-set-group-node-raw!
            slot-table-group-has-object-key?
            slot-table-group-object-key
            slot-table-group-has-aux?
            slot-table-group-aux
            slot-table-group-user-slot-count
            slot-table-group-user-slot-at
            slot-table-set-group-user-slot-at!
            slot-table-collect-slots-in-group
            slot-table-find-ancestor-aux
            slot-table-applier-context
            slot-table-summary-tree
            slot-table-check-invariants!))

;;; ============================================================================
;;; 1. Constants, Bit-Field Masks & Hot Record Types
;;; ============================================================================

(define-once %slot-empty (list 'gm-slot-empty))
(define-once %next-slot-table-id-box (make-atomic-box 0))

(define-inlinable (slot-empty? x)
  (eq? x %slot-empty))

;; Reserved negative group keys (positive keys [1, #x7fffffff] are user/macro keys).
(define %root-group-key     -1)
(define %node-group-key     -125)
(define %movable-group-key  -127)
(define %provider-group-key -202)
(define %reuse-group-key    -207)

;; 5 x int32 group record layout in s32vector:
;;   +0: KEY         (int32)
;;   +1: INFO        (int32 in [0, #x7fffffff])
;;   +2: PARENT      (gap-relative int32; -1 = no parent; >=0 pre-gap; <=-2 post-gap)
;;   +3: SIZE        (int32 >= 1; subtree group count)
;;   +4: DATA_ANCHOR (gap-relative int32 into slots vector; >=0 pre-gap; <=-1 post-gap)
(define %group-stride 5)

(define %info-is-node-bit     #x40000000)
(define %info-has-objkey-bit  #x20000000)
(define %info-has-aux-bit     #x10000000)
(define %info-has-mark-bit    #x08000000)
(define %info-node-count-mask #x03ffffff)
(define %info-flags-mask      #x7c000000)

(define-hot-record-type <slot-table>
  (%make-slot-table id groups groups-cap groups-gap-start groups-gap-len
                    slots slots-cap slots-gap-start slots-gap-len
                    anchors readers writer? version)
  slot-table?
  (id               st-id)
  (groups           st-groups           set-st-groups!)
  (groups-cap       st-groups-cap       set-st-groups-cap!)
  (groups-gap-start st-groups-gap-start set-st-groups-gap-start!)
  (groups-gap-len   st-groups-gap-len   set-st-groups-gap-len!)
  (slots            st-slots            set-st-slots!)
  (slots-cap        st-slots-cap        set-st-slots-cap!)
  (slots-gap-start  st-slots-gap-start  set-st-slots-gap-start!)
  (slots-gap-len    st-slots-gap-len    set-st-slots-gap-len!)
  (anchors          st-anchors          set-st-anchors!)
  (readers          st-readers          set-st-readers!)
  (writer?          st-writer?          set-st-writer?!)
  (version          st-version          set-st-version!))

(define-hot-record-type <slot-anchor>
  (%make-slot-anchor table-id loc)
  slot-anchor?
  (table-id anchor-table-id set-anchor-table-id!)
  (loc      anchor-loc      set-anchor-loc!))

(define-hot-record-type <slot-reader>
  (%make-slot-reader table closed? current-group current-end parent
                     current-slot current-slot-end)
  slot-reader?
  (table            sr-table)
  (closed?          sr-closed?          set-sr-closed?!)
  (current-group    sr-current-group    set-sr-current-group!)
  (current-end      sr-current-end      set-sr-current-end!)
  (parent           sr-parent           set-sr-parent!)
  (current-slot     sr-current-slot     set-sr-current-slot!)
  (current-slot-end sr-current-slot-end set-sr-current-slot-end!))

(define-hot-record-type <slot-writer>
  (%make-slot-writer table closed? current-group parent open-stack)
  slot-writer?
  (table         sw-table)
  (closed?       sw-closed?       set-sw-closed?!)
  (current-group sw-current-group set-sw-current-group!)
  (parent        sw-parent        set-sw-parent!)
  (open-stack    sw-open-stack    set-sw-open-stack!))

(define (assert-slot-table who x)
  (unless (slot-table? x)
    (raise-assertion-error who (format #f "expected <slot-table>, got ~s" x))))

(define (assert-slot-reader who x)
  (unless (slot-reader? x)
    (raise-assertion-error who (format #f "expected <slot-reader>, got ~s" x)))
  (when (sr-closed? x)
    (raise-assertion-error who "slot reader is already closed")))

(define (assert-slot-writer who x)
  (unless (slot-writer? x)
    (raise-assertion-error who (format #f "expected <slot-writer>, got ~s" x)))
  (when (sw-closed? x)
    (raise-assertion-error who "slot writer is already closed")))

(define* (make-slot-table #:key (initial-groups 16) (initial-slots 32))
  (unless (and (exact-pos-int? initial-groups) (exact-pos-int? initial-slots))
    (raise-assertion-error 'make-slot-table "initial capacities must be positive exact integers"))
  (%make-slot-table
   (atomic-next-id! %next-slot-table-id-box)
   (make-s32vector (* initial-groups %group-stride) 0)
   initial-groups 0 initial-groups
   (make-vector initial-slots %slot-empty)
   initial-slots 0 initial-slots
   (make-vector initial-groups #f)
   0 #f 0))

;;; ============================================================================
;;; 2. Low-Level Gap Addressing & Accessors
;;; ============================================================================

(define-inlinable (st-group-count tbl)
  (- (st-groups-cap tbl) (st-groups-gap-len tbl)))

(define-inlinable (st-slot-count tbl)
  (- (st-slots-cap tbl) (st-slots-gap-len tbl)))

(define-inlinable (phys-group-idx tbl g)
  (let ((gs (st-groups-gap-start tbl)))
    (if (< g gs) g (+ g (st-groups-gap-len tbl)))))

(define-inlinable (phys-group-word tbl g)
  (* (phys-group-idx tbl g) %group-stride))

(define-inlinable (phys-slot-idx tbl si)
  (let ((sgs (st-slots-gap-start tbl)))
    (if (< si sgs) si (+ si (st-slots-gap-len tbl)))))

(define-inlinable (encode-parent-loc p gs gcount)
  (cond
   ((< p 0) -1)
   ((< p gs) p)
   (else (- (- p gcount) 1))))

(define-inlinable (decode-parent-loc raw gcount)
  (cond
   ((= raw -1) -1)
   ((>= raw 0) raw)
   (else (+ gcount raw 1))))

(define-inlinable (encode-anchor-loc g gs gcount)
  (if (< g gs) g (- (- g gcount) 1)))

(define-inlinable (decode-anchor-loc loc gcount)
  (if (>= loc 0) loc (+ gcount loc 1)))

(define-inlinable (encode-slot-loc si pre-gap? scount)
  (if pre-gap? si (- (- si scount) 1)))

(define-inlinable (decode-slot-loc raw scount)
  (if (>= raw 0) raw (+ scount raw 1)))

(define-inlinable (info-is-node? info)
  (not (= (logand info %info-is-node-bit) 0)))

(define-inlinable (info-has-objkey? info)
  (not (= (logand info %info-has-objkey-bit) 0)))

(define-inlinable (info-has-aux? info)
  (not (= (logand info %info-has-aux-bit) 0)))

(define-inlinable (info-has-mark? info)
  (not (= (logand info %info-has-mark-bit) 0)))

(define-inlinable (info-raw-node-count info)
  (logand info %info-node-count-mask))

(define-inlinable (info-with-node-count info n)
  (logior (logand info %info-flags-mask) (logand n %info-node-count-mask)))

(define-inlinable (info-meta-slot-count info)
  (+ (if (info-is-node? info) 1 0)
     (if (info-has-objkey? info) 1 0)
     (if (info-has-aux? info) 1 0)))

(define-inlinable (grp-key tbl g)
  (s32vector-ref (st-groups tbl) (phys-group-word tbl g)))

(define-inlinable (grp-info tbl g)
  (s32vector-ref (st-groups tbl) (+ (phys-group-word tbl g) 1)))

(define-inlinable (set-grp-info! tbl g info)
  (s32vector-set! (st-groups tbl) (+ (phys-group-word tbl g) 1) info))

(define-inlinable (grp-parent tbl g)
  (decode-parent-loc
   (s32vector-ref (st-groups tbl) (+ (phys-group-word tbl g) 2))
   (st-group-count tbl)))

(define-inlinable (set-grp-parent-raw! tbl g raw)
  (s32vector-set! (st-groups tbl) (+ (phys-group-word tbl g) 2) raw))

(define-inlinable (grp-size tbl g)
  (s32vector-ref (st-groups tbl) (+ (phys-group-word tbl g) 3)))

(define-inlinable (assert-valid-group-index! who tbl g)
  (let ((gc (st-group-count tbl)))
    (unless (and (integer? g) (exact? g) (>= g 0) (< g gc))
      (raise-assertion-error who
                             (format #f "group index ~s out of range [0, ~a)" g gc)))))

(define-inlinable (assert-no-open-groups! who w)
  (when (pair? (sw-open-stack w))
    (raise-assertion-error who
                           "operation not permitted while groups are open on slot writer")))

(define (assert-valid-child-boundary! who tbl parent-idx before-idx)
  (let ((gc (st-group-count tbl)))
    (unless (and (integer? parent-idx) (exact? parent-idx)
                 (>= parent-idx -1) (< parent-idx gc))
      (raise-assertion-error who
                             (format #f "parent-idx ~s out of range [-1, ~a)" parent-idx gc)))
    (let ((p-start (if (< parent-idx 0) 0 (+ parent-idx 1)))
          (p-end   (if (< parent-idx 0) gc (+ parent-idx (grp-size tbl parent-idx)))))
      (unless (and (integer? before-idx) (exact? before-idx)
                   (>= before-idx p-start) (<= before-idx p-end)
                   (or (= before-idx p-end)
                       (= (grp-parent tbl before-idx) parent-idx)))
        (raise-assertion-error who
                               (format #f "before-idx ~s is not a direct child boundary of parent ~s"
                                       before-idx parent-idx))))))

(define-inlinable (set-grp-size! tbl g sz)
  (s32vector-set! (st-groups tbl) (+ (phys-group-word tbl g) 3) sz))

(define-inlinable (grp-slot-start tbl g)
  (decode-slot-loc
   (s32vector-ref (st-groups tbl) (+ (phys-group-word tbl g) 4))
   (st-slot-count tbl)))

(define-inlinable (grp-slot-end tbl g)
  (let ((next (+ g 1))
        (gc (st-group-count tbl)))
    (if (< next gc)
        (grp-slot-start tbl next)
        (st-slot-count tbl))))

(define-inlinable (grp-subtree-slot-end tbl g)
  (let ((end-g (+ g (grp-size tbl g)))
        (gc (st-group-count tbl)))
    (if (< end-g gc)
        (grp-slot-start tbl end-g)
        (st-slot-count tbl))))

(define-inlinable (grp-effective-nodes tbl g)
  (let ((info (grp-info tbl g)))
    (if (info-is-node? info) 1 (info-raw-node-count info))))

(define-inlinable (grp-meta-offset-node info)
  (if (info-is-node? info) 0 -1))

(define-inlinable (grp-meta-offset-objkey info)
  (if (info-has-objkey? info)
      (if (info-is-node? info) 1 0)
      -1))

(define-inlinable (grp-meta-offset-aux info)
  (if (info-has-aux? info)
      (+ (if (info-is-node? info) 1 0)
         (if (info-has-objkey? info) 1 0))
      -1))

(define-inlinable (slot-ref-logical tbl si)
  (vector-ref (st-slots tbl) (phys-slot-idx tbl si)))

(define-inlinable (slot-set-logical! tbl si val)
  (vector-set! (st-slots tbl) (phys-slot-idx tbl si) val))

;;; --- Public table metadata accessors ---

(define (slot-table-empty? tbl)
  (assert-slot-table 'slot-table-empty? tbl)
  (= (st-group-count tbl) 0))

(define (slot-table-group-count tbl)
  (assert-slot-table 'slot-table-group-count tbl)
  (st-group-count tbl))

(define (slot-table-slot-count tbl)
  (assert-slot-table 'slot-table-slot-count tbl)
  (st-slot-count tbl))

(define (slot-table-version tbl)
  (assert-slot-table 'slot-table-version tbl)
  (st-version tbl))

(define (slot-table-active-readers tbl)
  (assert-slot-table 'slot-table-active-readers tbl)
  (st-readers tbl))

(define (slot-table-has-writer? tbl)
  (assert-slot-table 'slot-table-has-writer? tbl)
  (st-writer? tbl))

(define (slot-table-reset! tbl)
  (assert-slot-table 'slot-table-reset! tbl)
  (when (or (> (st-readers tbl) 0) (st-writer? tbl))
    (raise-assertion-error 'slot-table-reset! "cannot reset slot table with active readers or writer"))
  (let ((gcap (st-groups-cap tbl))
        (scap (st-slots-cap tbl))
        (slots (st-slots tbl))
        (ancs (st-anchors tbl)))
    (do ((i 0 (+ i 1))) ((>= i gcap))
      (let ((a (vector-ref ancs i)))
        (when a
          (set-anchor-loc! a #f)
          (vector-set! ancs i #f))))
    (do ((i 0 (+ i 1))) ((>= i scap))
      (vector-set! slots i %slot-empty))
    (set-st-groups-gap-start! tbl 0)
    (set-st-groups-gap-len! tbl gcap)
    (set-st-slots-gap-start! tbl 0)
    (set-st-slots-gap-len! tbl scap)
    (set-st-version! tbl (+ (st-version tbl) 1))
    #t))

;;; ============================================================================
;;; 3. O(1) Parallel <slot-anchor> API
;;; ============================================================================

(define (slot-table-anchor tbl g)
  (assert-slot-table 'slot-table-anchor tbl)
  (let ((gc (st-group-count tbl)))
    (unless (and (integer? g) (exact? g) (>= g 0) (< g gc))
      (raise-assertion-error 'slot-table-anchor
                             (format #f "group index ~s out of range [0, ~a)" g gc)))
    (let* ((phys (phys-group-idx tbl g))
           (ancs (st-anchors tbl))
           (existing (vector-ref ancs phys)))
      (or existing
          (let ((a (%make-slot-anchor (st-id tbl)
                                      (encode-anchor-loc g (st-groups-gap-start tbl) gc))))
            (vector-set! ancs phys a)
            a)))))

(define (slot-anchor-valid? tbl a)
  (assert-slot-table 'slot-anchor-valid? tbl)
  (and (slot-anchor? a)
       (= (anchor-table-id a) (st-id tbl))
       (integer? (anchor-loc a))))

(define (slot-anchor->group-index tbl a)
  (assert-slot-table 'slot-anchor->group-index tbl)
  (unless (slot-anchor-valid? tbl a)
    (raise-assertion-error 'slot-anchor->group-index
                           (format #f "invalid or detached <slot-anchor>: ~s" a)))
  (decode-anchor-loc (anchor-loc a) (st-group-count tbl)))

;;; ============================================================================
;;; 4. Gap Movement & Dynamic Buffer Growth
;;; ============================================================================

(define (ensure-group-gap! tbl needed)
  (let ((gl (st-groups-gap-len tbl)))
    (when (< gl needed)
      (let* ((old-cap (st-groups-cap tbl))
             (gc (- old-cap gl))
             (gs (st-groups-gap-start tbl))
             (min-cap (+ gc needed))
             (new-cap (let lp ((c (max 16 (* old-cap 2))))
                        (if (>= c min-cap) c (lp (* c 2)))))
             (new-gl (- new-cap gc))
             (old-g (st-groups tbl))
             (new-g (make-s32vector (* new-cap %group-stride) 0))
             (old-a (st-anchors tbl))
             (new-a (make-vector new-cap #f))
             (after-count (- gc gs)))
        ;; Copy pre-gap groups & anchors [0 .. gs)
        (let ((pre-words (* gs %group-stride)))
          (do ((w 0 (+ w 1))) ((>= w pre-words))
            (s32vector-set! new-g w (s32vector-ref old-g w))))
        (do ((i 0 (+ i 1))) ((>= i gs))
          (vector-set! new-a i (vector-ref old-a i)))
        ;; Copy post-gap groups & anchors [gs+gl .. old-cap) -> [gs+new-gl .. new-cap)
        (let ((old-after-word (* (+ gs gl) %group-stride))
              (new-after-word (* (+ gs new-gl) %group-stride))
              (after-words (* after-count %group-stride)))
          (do ((w 0 (+ w 1))) ((>= w after-words))
            (s32vector-set! new-g (+ new-after-word w)
                            (s32vector-ref old-g (+ old-after-word w)))))
        (let ((old-after (+ gs gl))
              (new-after (+ gs new-gl)))
          (do ((i 0 (+ i 1))) ((>= i after-count))
            (vector-set! new-a (+ new-after i) (vector-ref old-a (+ old-after i)))))
        (set-st-groups! tbl new-g)
        (set-st-groups-cap! tbl new-cap)
        (set-st-groups-gap-len! tbl new-gl)
        (set-st-anchors! tbl new-a)))))

(define (ensure-slot-gap! tbl needed)
  (let ((sgl (st-slots-gap-len tbl)))
    (when (< sgl needed)
      (let* ((old-cap (st-slots-cap tbl))
             (sc (- old-cap sgl))
             (sgs (st-slots-gap-start tbl))
             (min-cap (+ sc needed))
             (new-cap (let lp ((c (max 32 (* old-cap 2))))
                        (if (>= c min-cap) c (lp (* c 2)))))
             (new-sgl (- new-cap sc))
             (old-s (st-slots tbl))
             (new-s (make-vector new-cap %slot-empty))
             (after-count (- sc sgs)))
        (do ((i 0 (+ i 1))) ((>= i sgs))
          (vector-set! new-s i (vector-ref old-s i)))
        (let ((old-after (+ sgs sgl))
              (new-after (+ sgs new-sgl)))
          (do ((i 0 (+ i 1))) ((>= i after-count))
            (vector-set! new-s (+ new-after i) (vector-ref old-s (+ old-after i)))))
        (set-st-slots! tbl new-s)
        (set-st-slots-cap! tbl new-cap)
        (set-st-slots-gap-len! tbl new-sgl)))))

(define (move-slots-gap-to! tbl target-si)
  (let* ((sgs (st-slots-gap-start tbl))
         (sgl (st-slots-gap-len tbl))
         (slots (st-slots tbl)))
    (cond
     ((= target-si sgs) #t)
     ((= sgl 0)
      ;; Zero-length slot gap: physical slot positions are unchanged; only gap cursor moves.
      (set-st-slots-gap-start! tbl target-si))
     ((< sgs target-si)
      ;; Slide gap right: move [sgs+sgl .. target-si+sgl) down to [sgs .. target-si),
      ;; scrubbing vacated tail slots in [target-si .. target-si+sgl) to %slot-empty.
      (let ((count (- target-si sgs)))
        (do ((i 0 (+ i 1))) ((>= i count))
          (let ((src (+ sgs sgl i))
                (dst (+ sgs i)))
            (vector-set! slots dst (vector-ref slots src))
            (vector-set! slots src %slot-empty)))
        (set-st-slots-gap-start! tbl target-si)))
     (else
      ;; Slide gap left: move [target-si .. sgs) up to [target-si+sgl .. sgs+sgl),
      ;; working backwards so overlapping moves are safe, scrubbing vacated slots.
      (let ((count (- sgs target-si)))
        (do ((i (- count 1) (- i 1))) ((< i 0))
          (let ((src (+ target-si i))
                (dst (+ target-si sgl i)))
            (vector-set! slots dst (vector-ref slots src))
            (vector-set! slots src %slot-empty)))
        (set-st-slots-gap-start! tbl target-si))))))

(define (update-direct-children-parent-raw! tbl parent-g new-parent-raw)
  ;; Walk only direct children of parent-g using O(degree) SIZE hops.
  (let* ((gc (st-group-count tbl))
         (end-g (min gc (+ parent-g (grp-size tbl parent-g)))))
    (let loop ((c (+ parent-g 1)))
      (when (< c end-g)
        (set-grp-parent-raw! tbl c new-parent-raw)
        (loop (+ c (grp-size tbl c)))))))

(define (move-gap-to! tbl target-g)
  ;; Synchronously slides both groups-gap-start -> target-g and
  ;; slots-gap-start -> slot-start(target-g).
  (let* ((gc (st-group-count tbl))
         (sc (st-slot-count tbl))
         (target-si (if (= target-g gc) sc (grp-slot-start tbl target-g)))
         (gs (st-groups-gap-start tbl))
         (gl (st-groups-gap-len tbl))
         (gvec (st-groups tbl))
         (ancs (st-anchors tbl)))
    (cond
     ((< gs target-g)
      ;; Move groups [gs .. target-g) from after-gap to before-gap.
      (let loop ((g gs))
        (when (< g target-g)
          (let* ((src-phys (+ g gl))
                 (dst-phys g)
                 (src-w (* src-phys %group-stride))
                 (dst-w (* dst-phys %group-stride))
                 (si (decode-slot-loc (s32vector-ref gvec (+ src-w 4)) sc))
                 (a (vector-ref ancs src-phys)))
            (when (> gl 0)
              (s32vector-set! gvec dst-w       (s32vector-ref gvec src-w))
              (s32vector-set! gvec (+ dst-w 1) (s32vector-ref gvec (+ src-w 1)))
              (s32vector-set! gvec (+ dst-w 2) (s32vector-ref gvec (+ src-w 2)))
              (s32vector-set! gvec (+ dst-w 3) (s32vector-ref gvec (+ src-w 3))))
            ;; Now pre-gap: non-negative DATA_ANCHOR.
            (s32vector-set! gvec (+ dst-w 4) si)
            (when a
              (when (> gl 0)
                (vector-set! ancs dst-phys a)
                (vector-set! ancs src-phys #f))
              (set-anchor-loc! a g))
            (set-st-groups-gap-start! tbl (+ g 1))
            ;; Direct children of g now see g as pre-gap (>= 0).
            (update-direct-children-parent-raw! tbl g g))
          (loop (+ g 1)))))
     ((> gs target-g)
      ;; Move groups [target-g .. gs) from before-gap to after-gap (right-to-left).
      (let loop ((g (- gs 1)))
        (when (>= g target-g)
          (let* ((src-phys g)
                 (dst-phys (+ g gl))
                 (src-w (* src-phys %group-stride))
                 (dst-w (* dst-phys %group-stride))
                 (si (decode-slot-loc (s32vector-ref gvec (+ src-w 4)) sc))
                 (a (vector-ref ancs src-phys))
                 (neg-loc (- (- g gc) 1)))
            (when (> gl 0)
              (s32vector-set! gvec dst-w       (s32vector-ref gvec src-w))
              (s32vector-set! gvec (+ dst-w 1) (s32vector-ref gvec (+ src-w 1)))
              (s32vector-set! gvec (+ dst-w 2) (s32vector-ref gvec (+ src-w 2)))
              (s32vector-set! gvec (+ dst-w 3) (s32vector-ref gvec (+ src-w 3))))
            ;; Now post-gap: negative DATA_ANCHOR.
            (s32vector-set! gvec (+ dst-w 4) (encode-slot-loc si #f sc))
            (when a
              (when (> gl 0)
                (vector-set! ancs dst-phys a)
                (vector-set! ancs src-phys #f))
              (set-anchor-loc! a neg-loc))
            (set-st-groups-gap-start! tbl g)
            ;; Direct children of g now see g as post-gap (<= -2).
            (update-direct-children-parent-raw! tbl g neg-loc))
          (loop (- g 1))))))
    (move-slots-gap-to! tbl target-si)))

;;; ============================================================================
;;; 5. Zero-Allocation <slot-reader>
;;; ============================================================================

(define (open-slot-reader tbl)
  (assert-slot-table 'open-slot-reader tbl)
  (when (st-writer? tbl)
    (raise-assertion-error 'open-slot-reader "cannot open reader while writer is active"))
  (set-st-readers! tbl (+ (st-readers tbl) 1))
  (%make-slot-reader tbl #f 0 (st-group-count tbl) -1 0 0))

(define (close-slot-reader! r)
  (unless (slot-reader? r)
    (raise-assertion-error 'close-slot-reader!
                           (format #f "expected <slot-reader>, got ~s" r)))
  (unless (sr-closed? r)
    (set-sr-closed?! r #t)
    (let ((tbl (sr-table r)))
      (set-st-readers! tbl (max 0 (- (st-readers tbl) 1)))))
  #t)

(define (call-with-slot-reader tbl proc)
  (assert-slot-table 'call-with-slot-reader tbl)
  (unless (procedure? proc)
    (raise-assertion-error 'call-with-slot-reader
                           (format #f "expected procedure, got ~s" proc)))
  (let ((r (open-slot-reader tbl)))
    (call-with-eval-cleanup
      (lambda () (close-slot-reader! r))
      (lambda () (proc r)))))

(define (reader-table r)
  (assert-slot-reader 'reader-table r)
  (sr-table r))

(define-inlinable (reader-current-group r) (sr-current-group r))
(define-inlinable (reader-current-end r)   (sr-current-end r))
(define-inlinable (reader-parent r)        (sr-parent r))

(define-inlinable (reader-at-group-end? r)
  (>= (sr-current-group r) (sr-current-end r)))

;; Resting SlotTables always normalize group & slot gaps to table end on writer close (F-14),
;; so <slot-reader> accesses groups and slots directly with zero gap or sign-decode branches.
(define-inlinable (rdr-grp-word g)
  (* g %group-stride))

(define-inlinable (rdr-grp-key tbl g)
  (s32vector-ref (st-groups tbl) (rdr-grp-word g)))

(define-inlinable (rdr-grp-info tbl g)
  (s32vector-ref (st-groups tbl) (+ (rdr-grp-word g) 1)))

(define-inlinable (rdr-grp-parent tbl g)
  (s32vector-ref (st-groups tbl) (+ (rdr-grp-word g) 2)))

(define-inlinable (rdr-grp-size tbl g)
  (s32vector-ref (st-groups tbl) (+ (rdr-grp-word g) 3)))

(define-inlinable (rdr-grp-effective-nodes tbl g)
  (let ((info (rdr-grp-info tbl g)))
    (if (info-is-node? info) 1 (info-raw-node-count info))))

(define-inlinable (rdr-grp-slot-start tbl g)
  (s32vector-ref (st-groups tbl) (+ (rdr-grp-word g) 4)))

(define-inlinable (rdr-grp-slot-end tbl g)
  (let ((next (+ g 1))
        (gc (st-group-count tbl)))
    (if (< next gc)
        (rdr-grp-slot-start tbl next)
        (st-slot-count tbl))))

(define-inlinable (rdr-slot-ref tbl si)
  (vector-ref (st-slots tbl) si))

(define* (reader-group-key r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-key r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-key tbl g)
    (rdr-grp-key tbl g)))

(define* (reader-group-is-node? r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-is-node? r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-is-node? tbl g)
    (info-is-node? (rdr-grp-info tbl g))))

(define* (reader-group-raw-node-count r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-raw-node-count r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-raw-node-count tbl g)
    (info-raw-node-count (rdr-grp-info tbl g))))

(define* (reader-group-node-count r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-node-count r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-node-count tbl g)
    (rdr-grp-effective-nodes tbl g)))

(define* (reader-group-size r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-size r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-size tbl g)
    (rdr-grp-size tbl g)))

(define* (reader-group-has-object-key? r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-has-object-key? r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-has-object-key? tbl g)
    (info-has-objkey? (rdr-grp-info tbl g))))

(define* (reader-group-object-key r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-object-key r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-object-key tbl g)
    (let* ((info (rdr-grp-info tbl g))
           (off (grp-meta-offset-objkey info)))
      (if (< off 0)
          %slot-empty
          (rdr-slot-ref tbl (+ (rdr-grp-slot-start tbl g) off))))))

(define* (reader-group-has-aux? r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-has-aux? r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-has-aux? tbl g)
    (info-has-aux? (rdr-grp-info tbl g))))

(define* (reader-group-aux r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-aux r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-aux tbl g)
    (let* ((info (rdr-grp-info tbl g))
           (off (grp-meta-offset-aux info)))
      (if (< off 0)
          %slot-empty
          (rdr-slot-ref tbl (+ (rdr-grp-slot-start tbl g) off))))))

(define* (reader-group-node r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-node r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-node tbl g)
    (let ((info (rdr-grp-info tbl g)))
      (if (info-is-node? info)
          (rdr-slot-ref tbl (rdr-grp-slot-start tbl g))
          %slot-empty))))

(define* (reader-group-has-mark? r #:optional (g (sr-current-group r)))
  (assert-slot-reader 'reader-group-has-mark? r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-group-has-mark? tbl g)
    (info-has-mark? (rdr-grp-info tbl g))))

(define (reader-start-group! r)
  ;; Zero-allocation descent into current-group (no cons stack).
  (assert-slot-reader 'reader-start-group! r)
  (let ((g (sr-current-group r)))
    (when (>= g (sr-current-end r))
      (raise-assertion-error 'reader-start-group!
                             "cannot start group at or past current parent group end"))
    (let* ((tbl (sr-table r))
           (info (rdr-grp-info tbl g))
           (sz (rdr-grp-size tbl g))
           (sstart (+ (rdr-grp-slot-start tbl g) (info-meta-slot-count info)))
           (send (rdr-grp-slot-end tbl g)))
      (set-sr-parent! r g)
      (set-sr-current-group! r (+ g 1))
      (set-sr-current-end! r (+ g sz))
      (set-sr-current-slot! r sstart)
      (set-sr-current-slot-end! r send)
      g)))

(define (reader-end-group! r)
  ;; Zero-allocation ascent from current parent using PARENT & SIZE in s32vector.
  (assert-slot-reader 'reader-end-group! r)
  (let* ((tbl (sr-table r))
         (p (sr-parent r)))
    (when (>= p 0)
      (let* ((gc (st-group-count tbl))
             (next-g (+ p (rdr-grp-size tbl p)))
             (outer-p (rdr-grp-parent tbl p))
             (outer-end (if (< outer-p 0) gc (+ outer-p (rdr-grp-size tbl outer-p)))))
        (set-sr-parent! r outer-p)
        (set-sr-current-group! r next-g)
        (set-sr-current-end! r outer-end)
        (if (< outer-p 0)
            (begin
              (set-sr-current-slot! r 0)
              (set-sr-current-slot-end! r 0))
            (let ((se (rdr-grp-slot-end tbl outer-p)))
              (set-sr-current-slot! r se)
              (set-sr-current-slot-end! r se)))))
    (sr-current-group r)))

(define (reader-skip-group! r)
  ;; Skips current-group without descending; returns effective node count skipped.
  (assert-slot-reader 'reader-skip-group! r)
  (let ((g (sr-current-group r)))
    (when (>= g (sr-current-end r))
      (raise-assertion-error 'reader-skip-group!
                             "cannot skip group at or past current parent group end"))
    (let* ((tbl (sr-table r))
           (sz (rdr-grp-size tbl g))
           (nodes (rdr-grp-effective-nodes tbl g)))
      (set-sr-current-group! r (+ g sz))
      nodes)))

(define (reader-reposition! r g)
  ;; Repositions reader to group g (setting parent/current-end to g's enclosing parent).
  (assert-slot-reader 'reader-reposition! r)
  (let* ((tbl (sr-table r))
         (gc (st-group-count tbl)))
    (unless (and (integer? g) (exact? g) (>= g 0) (<= g gc))
      (raise-assertion-error 'reader-reposition!
                             (format #f "group index ~s out of range [0, ~a]" g gc)))
    (if (= g gc)
        (begin
          (set-sr-parent! r -1)
          (set-sr-current-group! r gc)
          (set-sr-current-end! r gc)
          (set-sr-current-slot! r 0)
          (set-sr-current-slot-end! r 0))
        (let* ((p (rdr-grp-parent tbl g))
               (pend (if (< p 0) gc (+ p (rdr-grp-size tbl p)))))
          (set-sr-parent! r p)
          (set-sr-current-group! r g)
          (set-sr-current-end! r pend)
          (if (< p 0)
              (begin
                (set-sr-current-slot! r 0)
                (set-sr-current-slot-end! r 0))
              (let ((se (rdr-grp-slot-end tbl p)))
                (set-sr-current-slot! r se)
                (set-sr-current-slot-end! r se)))))
    g))

(define (reader-next-slot! r)
  (assert-slot-reader 'reader-next-slot! r)
  (let ((si (sr-current-slot r))
        (se (sr-current-slot-end r)))
    (if (< si se)
        (let ((val (rdr-slot-ref (sr-table r) si)))
          (set-sr-current-slot! r (+ si 1))
          val)
        %slot-empty)))

(define (reader-current-user-slot-offset r)
  ;; Returns 0-based user-slot index that the next `reader-next-slot!` will read
  ;; in the currently open parent group, or -1 if no user slot remains (F-12).
  (assert-slot-reader 'reader-current-user-slot-offset r)
  (let ((g (sr-parent r))
        (si (sr-current-slot r))
        (se (sr-current-slot-end r)))
    (if (and (>= g 0) (< si se))
        (let* ((tbl (sr-table r))
               (ustart (+ (rdr-grp-slot-start tbl g)
                          (info-meta-slot-count (rdr-grp-info tbl g)))))
          (- si ustart))
        -1)))

(define (reader-slot-at r g idx)
  (assert-slot-reader 'reader-slot-at r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-slot-at tbl g)
    (let* ((sstart (rdr-grp-slot-start tbl g))
           (send (rdr-grp-slot-end tbl g))
           (si (+ sstart idx)))
      (if (and (>= idx 0) (< si send))
          (rdr-slot-ref tbl si)
          %slot-empty))))

(define (reader-user-slot-count r g)
  (assert-slot-reader 'reader-user-slot-count r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-user-slot-count tbl g)
    (let* ((info (rdr-grp-info tbl g))
           (ustart (+ (rdr-grp-slot-start tbl g) (info-meta-slot-count info)))
           (send (rdr-grp-slot-end tbl g)))
      (max 0 (- send ustart)))))

(define (reader-user-slot-at r g user-idx)
  (assert-slot-reader 'reader-user-slot-at r)
  (let ((tbl (sr-table r)))
    (assert-valid-group-index! 'reader-user-slot-at tbl g)
    (let* ((info (rdr-grp-info tbl g))
           (ustart (+ (rdr-grp-slot-start tbl g) (info-meta-slot-count info)))
           (send (rdr-grp-slot-end tbl g))
           (si (+ ustart user-idx)))
      (if (and (>= user-idx 0) (< si send))
          (rdr-slot-ref tbl si)
          %slot-empty))))

;;; ============================================================================
;;; 6. Mutating <slot-writer>
;;; ============================================================================

(define (open-slot-writer tbl)
  (assert-slot-table 'open-slot-writer tbl)
  (when (> (st-readers tbl) 0)
    (raise-assertion-error 'open-slot-writer "cannot open writer while readers are active"))
  (when (st-writer? tbl)
    (raise-assertion-error 'open-slot-writer "cannot open second writer on slot table"))
  (set-st-writer?! tbl #t)
  (%make-slot-writer tbl #f 0 -1 '()))

(define (close-slot-writer! w)
  (unless (slot-writer? w)
    (raise-assertion-error 'close-slot-writer!
                           (format #f "expected <slot-writer>, got ~s" w)))
  (unless (sw-closed? w)
    (let ((unclosed? (pair? (sw-open-stack w)))
          (tbl (sw-table w)))
      (when unclosed?
        ;; Finalize any open groups before normalizing gaps so table invariants hold (F-10/F-14).
        (let unwind-open ()
          (when (pair? (sw-open-stack w))
            (let* ((top (car (sw-open-stack w)))
                   (g (vector-ref top 0)))
              (when (<= (sw-current-group w) g)
                (set-sw-current-group! w (+ g 1)))
              (writer-end-group! w)
              (unwind-open)))))
      ;; Normalize both gaps to end of table so <slot-reader> is branchless (F-14).
      (move-gap-to! tbl (st-group-count tbl))
      (set-sw-closed?! w #t)
      (set-st-version! tbl (+ (st-version tbl) 1))
      (set-st-writer?! tbl #f)
      (when unclosed?
        (raise-assertion-error 'close-slot-writer!
                               "slot writer closed with unclosed open groups"))))
  #t)

(define (call-with-slot-writer tbl proc)
  (assert-slot-table 'call-with-slot-writer tbl)
  (unless (procedure? proc)
    (raise-assertion-error 'call-with-slot-writer
                           (format #f "expected procedure, got ~s" proc)))
  (let ((w (open-slot-writer tbl))
        (normal? #f))
    (call-with-eval-cleanup
      (lambda ()
        (unless (sw-closed? w)
          (if normal?
              (close-slot-writer! w)
              ;; Abnormal unwind: finalize any open groups so table invariants hold,
              ;; then release writer lock without masking the original exception (F-10).
              (begin
                (let unwind-open ()
                  (when (pair? (sw-open-stack w))
                    (let* ((top (car (sw-open-stack w)))
                           (g (vector-ref top 0)))
                      (when (<= (sw-current-group w) g)
                        (set-sw-current-group! w (+ g 1)))
                      (writer-end-group! w)
                      (unwind-open))))
                (close-slot-writer! w)))))
      (lambda ()
        (let ((res (proc w)))
          (set! normal? #t)
          (close-slot-writer! w)
          res)))))

(define (writer-table w)
  (assert-slot-writer 'writer-table w)
  (sw-table w))

(define (writer-current-group w)
  (assert-slot-writer 'writer-current-group w)
  (sw-current-group w))

(define (writer-parent w)
  (assert-slot-writer 'writer-parent w)
  (sw-parent w))

(define (writer-advance! w delta)
  (assert-slot-writer 'writer-advance! w)
  (assert-no-open-groups! 'writer-advance! w)
  (let* ((tbl (sw-table w))
         (gc (st-group-count tbl))
         (next (+ (sw-current-group w) delta)))
    (unless (and (integer? delta) (exact? delta) (>= next 0) (<= next gc))
      (raise-assertion-error 'writer-advance!
                             (format #f "advance out of bounds: cur=~a delta=~a count=~a"
                                     (sw-current-group w) delta gc)))
    (set-sw-current-group! w next)
    next))

(define (writer-seek-to-anchor! w anchor)
  (assert-slot-writer 'writer-seek-to-anchor! w)
  (assert-no-open-groups! 'writer-seek-to-anchor! w)
  (let* ((tbl (sw-table w))
         (g (slot-anchor->group-index tbl anchor)))
    (set-sw-current-group! w g)
    (set-sw-parent! w (grp-parent tbl g))
    g))

(define (writer-skip-group! w)
  (assert-slot-writer 'writer-skip-group! w)
  (assert-no-open-groups! 'writer-skip-group! w)
  (let* ((tbl (sw-table w))
         (g (sw-current-group w)))
    (assert-valid-group-index! 'writer-skip-group! tbl g)
    (let ((sz (grp-size tbl g)))
      (set-sw-current-group! w (+ g sz))
      sz)))

(define (writer-ensure-started! w anchor-or-g)
  (assert-slot-writer 'writer-ensure-started! w)
  (assert-no-open-groups! 'writer-ensure-started! w)
  (let* ((tbl (sw-table w))
         (g (if (slot-anchor? anchor-or-g)
                (slot-anchor->group-index tbl anchor-or-g)
                (begin
                  (assert-valid-group-index! 'writer-ensure-started! tbl anchor-or-g)
                  anchor-or-g))))
    (set-sw-parent! w g)
    (set-sw-current-group! w (+ g (grp-size tbl g)))
    g))

(define (propagate-ancestor-deltas! tbl start-parent size-delta node-delta)
  ;; Propagate size-delta up all ancestors and node-delta up to & including the
  ;; nearest is-node? ancestor (since an is-node? ancestor always contributes 1 to its parent).
  (let loop ((p start-parent) (nd node-delta))
    (when (>= p 0)
      (when (not (= size-delta 0))
        (set-grp-size! tbl p (+ (grp-size tbl p) size-delta)))
      (let* ((info (grp-info tbl p))
             (next-nd (if (= nd 0)
                          0
                          (begin
                            (set-grp-info! tbl p
                                           (info-with-node-count
                                            info (max 0 (+ (info-raw-node-count info) nd))))
                            (if (info-is-node? info) 0 nd)))))
        (loop (grp-parent tbl p) next-nd)))))

(define* (writer-start-group-internal! w key is-node? node-val has-objkey? objkey has-aux? aux-val)
  (assert-slot-writer 'writer-start-group! w)
  (unless (and (integer? key) (exact? key) (>= key -2147483648) (<= key 2147483647))
    (raise-assertion-error 'writer-start-group!
                           (format #f "group key must be int32, got ~s" key)))
  (let* ((tbl (sw-table w))
         (ins-g (sw-current-group w))
         (p (sw-parent w))
         (meta-n (+ (if is-node? 1 0) (if has-objkey? 1 0) (if has-aux? 1 0)))
         (info (logior (if is-node? %info-is-node-bit 0)
                       (if has-objkey? %info-has-objkey-bit 0)
                       (if has-aux? %info-has-aux-bit 0))))
    (move-gap-to! tbl ins-g)
    (ensure-group-gap! tbl 1)
    (when (> meta-n 0)
      (ensure-slot-gap! tbl meta-n))
    (let* ((gvec (st-groups tbl))
           (svec (st-slots tbl))
           (sgs (st-slots-gap-start tbl))
           (w0 (* ins-g %group-stride)))
      (s32vector-set! gvec w0 key)
      (s32vector-set! gvec (+ w0 1) info)
      ;; Parent p is always < ins-g == groups-gap-start (or -1), so pre-gap encoding is p itself.
      (s32vector-set! gvec (+ w0 2) p)
      (s32vector-set! gvec (+ w0 3) 1)
      (s32vector-set! gvec (+ w0 4) sgs)
      (vector-set! (st-anchors tbl) ins-g #f)
      ;; Write metadata slots in fixed bit order: node -> object-key -> aux.
      (let ((si sgs))
        (when is-node?
          (vector-set! svec si node-val)
          (set! si (+ si 1)))
        (when has-objkey?
          (vector-set! svec si objkey)
          (set! si (+ si 1)))
        (when has-aux?
          (vector-set! svec si aux-val)
          (set! si (+ si 1))))
      (set-st-groups-gap-start! tbl (+ ins-g 1))
      (set-st-groups-gap-len! tbl (- (st-groups-gap-len tbl) 1))
      (set-st-slots-gap-start! tbl (+ sgs meta-n))
      (set-st-slots-gap-len! tbl (- (st-slots-gap-len tbl) meta-n))
      ;; Record newly opened group on open-stack; ancestor SIZE/nodes finalized on end-group!
      ;; Wait: if inserting into an already-closed parent (not on open-stack), propagate immediately!
      (let ((parent-open? (and (pair? (sw-open-stack w))
                               (= (vector-ref (car (sw-open-stack w)) 0) p))))
        (unless parent-open?
          (propagate-ancestor-deltas! tbl p 1 (if is-node? 1 0)))
        (set-sw-open-stack! w (cons (vector ins-g p parent-open? is-node?) (sw-open-stack w)))
        (set-sw-parent! w ins-g)
        (set-sw-current-group! w (+ ins-g 1))
        ins-g))))

(define* (writer-start-group! w key
                              #:key
                              (object-key %slot-empty)
                              (aux %slot-empty))
  (writer-start-group-internal! w key #f %slot-empty
                                (not (slot-empty? object-key)) object-key
                                (not (slot-empty? aux)) aux))

(define* (writer-start-node-group! w node
                                   #:key
                                   (key %node-group-key)
                                   (object-key %slot-empty)
                                   (aux %slot-empty))
  (writer-start-group-internal! w key #t node
                                (not (slot-empty? object-key)) object-key
                                (not (slot-empty? aux)) aux))

(define (writer-append-slot! w val)
  ;; Appends one user slot to the currently open parent group (must be called
  ;; before opening any child groups under that parent).
  (assert-slot-writer 'writer-append-slot! w)
  (let* ((tbl (sw-table w))
         (p (sw-parent w)))
    (when (< p 0)
      (raise-assertion-error 'writer-append-slot! "cannot append slot with no open parent group"))
    (let ((ins-g (+ p 1)))
      (unless (= (sw-current-group w) ins-g)
        (raise-assertion-error 'writer-append-slot!
                               "cannot append slot to parent group after child groups have been added"))
      (move-gap-to! tbl ins-g)
      (ensure-slot-gap! tbl 1)
      (let ((sgs (st-slots-gap-start tbl)))
        (vector-set! (st-slots tbl) sgs val)
        (set-st-slots-gap-start! tbl (+ sgs 1))
        (set-st-slots-gap-len! tbl (- (st-slots-gap-len tbl) 1))
        sgs))))

(define (writer-end-group! w)
  (assert-slot-writer 'writer-end-group! w)
  (let ((st (sw-open-stack w)))
    (when (null? st)
      (raise-assertion-error 'writer-end-group! "no open group to end"))
    (let* ((tbl (sw-table w))
           (frame (car st))
           (g (vector-ref frame 0))
           (outer-p (vector-ref frame 1))
           (outer-open? (vector-ref frame 2))
           (is-node? (vector-ref frame 3))
           (end-g (sw-current-group w))
           (new-sz (- end-g g))
           ;; Compute raw-node-count directly from direct children of g.
           (raw-nodes
            (let loop ((c (+ g 1)) (acc 0))
              (if (>= c end-g)
                  acc
                  (loop (+ c (grp-size tbl c))
                        (+ acc (grp-effective-nodes tbl c))))))
           (old-sz (grp-size tbl g))
           (old-eff (if is-node? 1 (info-raw-node-count (grp-info tbl g))))
           (new-eff (if is-node? 1 raw-nodes)))
      (set-grp-size! tbl g new-sz)
      (set-grp-info! tbl g (info-with-node-count (grp-info tbl g) raw-nodes))
      (set-sw-open-stack! w (cdr st))
      (set-sw-parent! w outer-p)
      ;; If outer parent was ALREADY closed (not on open-stack), propagate delta now.
      (unless outer-open?
        (propagate-ancestor-deltas! tbl outer-p (- new-sz old-sz) (- new-eff old-eff)))
      new-eff)))

(define (writer-update-user-slot-at! w g user-idx new-val)
  (assert-slot-writer 'writer-update-user-slot-at! w)
  (let ((tbl (sw-table w)))
    (assert-valid-group-index! 'writer-update-user-slot-at! tbl g)
    (let* ((info (grp-info tbl g))
           (ustart (+ (grp-slot-start tbl g) (info-meta-slot-count info)))
           (send (grp-slot-end tbl g))
           (si (+ ustart user-idx)))
      (unless (and (integer? user-idx) (exact? user-idx) (>= user-idx 0) (< si send))
        (raise-assertion-error 'writer-update-user-slot-at!
                               (format #f "user slot index ~s out of range for group ~a" user-idx g)))
      (let ((old (slot-ref-logical tbl si)))
        (slot-set-logical! tbl si new-val)
        old))))

(define (writer-update-slot! w idx new-val)
  ;; Updates user slot `idx` of current group (or open parent if at parent's slot insertion point).
  (assert-slot-writer 'writer-update-slot! w)
  (let ((g (if (and (>= (sw-parent w) 0)
                    (= (sw-current-group w) (+ (sw-parent w) 1)))
               (sw-parent w)
               (sw-current-group w))))
    (writer-update-user-slot-at! w g idx new-val)))

(define (writer-update-aux-at! w g new-aux)
  (assert-slot-writer 'writer-update-aux-at! w)
  (let ((tbl (sw-table w)))
    (assert-valid-group-index! 'writer-update-aux-at! tbl g)
    (let* ((info (grp-info tbl g))
           (off (grp-meta-offset-aux info)))
      (when (< off 0)
        (raise-assertion-error 'writer-update-aux-at!
                               (format #f "group ~a does not have an aux slot" g)))
      (let* ((si (+ (grp-slot-start tbl g) off))
             (old (slot-ref-logical tbl si)))
        (slot-set-logical! tbl si new-aux)
        old))))

(define (writer-update-aux! w new-aux)
  (assert-slot-writer 'writer-update-aux! w)
  (let ((g (if (>= (sw-parent w) 0) (sw-parent w) (sw-current-group w))))
    (writer-update-aux-at! w g new-aux)))

(define (writer-update-node-at! w g new-node)
  (assert-slot-writer 'writer-update-node-at! w)
  (let ((tbl (sw-table w)))
    (assert-valid-group-index! 'writer-update-node-at! tbl g)
    (let ((info (grp-info tbl g)))
      (unless (info-is-node? info)
        (raise-assertion-error 'writer-update-node-at!
                               (format #f "group ~a is not a node group" g)))
      (let* ((si (grp-slot-start tbl g))
             (old (slot-ref-logical tbl si)))
        (slot-set-logical! tbl si new-node)
        old))))

(define (writer-update-node! w new-node)
  (assert-slot-writer 'writer-update-node! w)
  (let ((g (if (>= (sw-parent w) 0) (sw-parent w) (sw-current-group w))))
    (writer-update-node-at! w g new-node)))

(define (writer-mark-ancestors! w g)
  (assert-slot-writer 'writer-mark-ancestors! w)
  (let ((tbl (sw-table w)))
    (assert-valid-group-index! 'writer-mark-ancestors! tbl g)
    (let loop ((cur g))
      (when (>= cur 0)
        (let ((info (grp-info tbl cur)))
          (when (= (logand info %info-has-mark-bit) 0)
            (set-grp-info! tbl cur (logior info %info-has-mark-bit))
            (loop (grp-parent tbl cur))))))))

(define (writer-clear-mark! w g)
  (assert-slot-writer 'writer-clear-mark! w)
  (let ((tbl (sw-table w)))
    (assert-valid-group-index! 'writer-clear-mark! tbl g)
    (let ((info (grp-info tbl g)))
      (set-grp-info! tbl g (logand info (lognot %info-has-mark-bit))))))

(define (writer-remove-group! w g)
  ;; Removes group g and its entire subtree, scrubbing slots to %slot-empty,
  ;; invalidating all anchors inside [g, g+size), and updating ancestor SIZE & node counts.
  (assert-slot-writer 'writer-remove-group! w)
  (assert-no-open-groups! 'writer-remove-group! w)
  (let* ((tbl (sw-table w))
         (gc (st-group-count tbl)))
    (unless (and (integer? g) (exact? g) (>= g 0) (< g gc))
      (raise-assertion-error 'writer-remove-group!
                             (format #f "group index ~s out of range [0, ~a)" g gc)))
    (let* ((sz (grp-size tbl g))
           (p (grp-parent tbl g))
           (eff-nodes (grp-effective-nodes tbl g))
           (s-start (grp-slot-start tbl g))
           (s-end (grp-subtree-slot-end tbl g))
           (s-count (- s-end s-start)))
      ;; Position both gaps right before g.
      (move-gap-to! tbl g)
      ;; Now groups [g .. g+sz) sit at physical [g+gl .. g+gl+sz),
      ;; and slots [s-start .. s-end) sit at physical [s-start+sgl .. s-start+sgl+s-count).
      (let ((gl (st-groups-gap-len tbl))
            (ancs (st-anchors tbl))
            (sgl (st-slots-gap-len tbl))
            (svec (st-slots tbl)))
        (do ((i 0 (+ i 1))) ((>= i sz))
          (let* ((phys (+ g gl i))
                 (a (vector-ref ancs phys)))
            (when a
              (set-anchor-loc! a #f)
              (vector-set! ancs phys #f))))
        (do ((i 0 (+ i 1))) ((>= i s-count))
          (vector-set! svec (+ s-start sgl i) %slot-empty))
        ;; Expand gaps to absorb the removed range.
        (set-st-groups-gap-len! tbl (+ gl sz))
        (set-st-slots-gap-len! tbl (+ sgl s-count)))
      ;; Update ancestors' SIZE and raw-node-count.
      (propagate-ancestor-deltas! tbl p (- sz) (- eff-nodes))
      (set-sw-current-group! w g)
      eff-nodes)))

(define (writer-insert-from-table! w parent-idx before-idx src-table src-group-idx)
  ;; Splices closed subtree [src-group-idx, src-group-idx + src-sz) from src-table
  ;; into writer's table at before-idx under parent-idx (-1 for root).
  ;; Reparents any <slot-anchor>s on src-table into destination table in place!
  (assert-slot-writer 'writer-insert-from-table! w)
  (assert-no-open-groups! 'writer-insert-from-table! w)
  (assert-slot-table 'writer-insert-from-table! src-table)
  (when (eq? (sw-table w) src-table)
    (raise-assertion-error 'writer-insert-from-table! "cannot insert table into itself"))
  (when (st-writer? src-table)
    (raise-assertion-error 'writer-insert-from-table! "source slot table still has an active writer"))
  (let* ((dst (sw-table w))
         (src-gc (st-group-count src-table)))
    (unless (and (integer? src-group-idx) (exact? src-group-idx)
                 (>= src-group-idx 0) (< src-group-idx src-gc))
      (raise-assertion-error 'writer-insert-from-table!
                             (format #f "src-group-idx ~s out of range [0, ~a)" src-group-idx src-gc)))
    (assert-valid-child-boundary! 'writer-insert-from-table! dst parent-idx before-idx)
    (let* ((sz (grp-size src-table src-group-idx))
           (eff-nodes (grp-effective-nodes src-table src-group-idx))
           (s-start (grp-slot-start src-table src-group-idx))
           (s-end (grp-subtree-slot-end src-table src-group-idx))
           (s-count (- s-end s-start))
           (dst-id (st-id dst)))
      (move-gap-to! dst before-idx)
      (ensure-group-gap! dst sz)
      (when (> s-count 0)
        (ensure-slot-gap! dst s-count))
      (let ((dst-gvec (st-groups dst))
            (dst-svec (st-slots dst))
            (dst-ancs (st-anchors dst))
            (src-ancs (st-anchors src-table))
            (dst-sgs (st-slots-gap-start dst)))
        ;; Copy contiguous slots into dst gap [dst-sgs .. dst-sgs + s-count).
        (do ((i 0 (+ i 1))) ((>= i s-count))
          (vector-set! dst-svec (+ dst-sgs i)
                       (slot-ref-logical src-table (+ s-start i))))
        ;; Copy groups and reparent anchors into dst gap [before-idx .. before-idx + sz).
        (do ((i 0 (+ i 1))) ((>= i sz))
          (let* ((sg (+ src-group-idx i))
                 (dg (+ before-idx i))
                 (dw (* dg %group-stride))
                 (sp (grp-parent src-table sg))
                 (dp (if (= i 0) parent-idx (+ before-idx (- sp src-group-idx))))
                 (rel-si (- (grp-slot-start src-table sg) s-start))
                 (sphys (phys-group-idx src-table sg))
                 (a (vector-ref src-ancs sphys)))
            (s32vector-set! dst-gvec dw       (grp-key src-table sg))
            (s32vector-set! dst-gvec (+ dw 1) (grp-info src-table sg))
            ;; All newly inserted groups & parent-idx are strictly < new groups-gap-start!
            (s32vector-set! dst-gvec (+ dw 2) dp)
            (s32vector-set! dst-gvec (+ dw 3) (grp-size src-table sg))
            (s32vector-set! dst-gvec (+ dw 4) (+ dst-sgs rel-si))
            (if a
                (begin
                  (set-anchor-table-id! a dst-id)
                  (set-anchor-loc! a dg)
                  (vector-set! dst-ancs dg a)
                  (vector-set! src-ancs sphys #f))
                (vector-set! dst-ancs dg #f))))
        (set-st-groups-gap-start! dst (+ before-idx sz))
        (set-st-groups-gap-len! dst (- (st-groups-gap-len dst) sz))
        (set-st-slots-gap-start! dst (+ dst-sgs s-count))
        (set-st-slots-gap-len! dst (- (st-slots-gap-len dst) s-count)))
      (propagate-ancestor-deltas! dst parent-idx sz eff-nodes)
      (set-sw-current-group! w (+ before-idx sz))
      before-idx)))

(define (writer-move-from! w src-table src-group-idx)
  ;; Convenience alias splicing from src-table at writer's current position under writer-parent.
  (writer-insert-from-table! w (sw-parent w) (sw-current-group w) src-table src-group-idx))

(define (writer-move-group! w parent-idx src-group-idx before-group-idx)
  ;; Relocates direct child src-group-idx of parent-idx to immediately before before-group-idx
  ;; (which may be another direct child of parent-idx or parent's end index),
  ;; preserving every <slot-anchor> identity inside the moved subtree!
  (assert-slot-writer 'writer-move-group! w)
  (assert-no-open-groups! 'writer-move-group! w)
  (let* ((tbl (sw-table w))
         (gc (st-group-count tbl)))
    (unless (and (integer? src-group-idx) (exact? src-group-idx)
                 (>= src-group-idx 0) (< src-group-idx gc))
      (raise-assertion-error 'writer-move-group!
                             (format #f "src-group-idx ~s out of range" src-group-idx)))
    (unless (= (grp-parent tbl src-group-idx) parent-idx)
      (raise-assertion-error 'writer-move-group!
                             (format #f "group ~a is not a direct child of parent ~a"
                                     src-group-idx parent-idx)))
    (assert-valid-child-boundary! 'writer-move-group! tbl parent-idx before-group-idx)
    (let* ((sz (grp-size tbl src-group-idx))
           (src-end (+ src-group-idx sz)))
      (cond
       ((or (= before-group-idx src-group-idx) (= before-group-idx src-end))
        ;; Already in target position: exact no-op.
        src-group-idx)
       ((and (> before-group-idx src-group-idx) (< before-group-idx src-end))
        (raise-assertion-error 'writer-move-group!
                               "cannot move a group inside its own subtree"))
       (else
        (let* ((s-start (grp-slot-start tbl src-group-idx))
               (s-end (grp-subtree-slot-end tbl src-group-idx))
               (s-count (- s-end s-start))
               ;; 1. Snapshot moved subtree's words, slots, and live <slot-anchor>s.
               (saved-g (make-s32vector (* sz %group-stride) 0))
               (saved-s (make-vector s-count %slot-empty))
               (saved-a (make-vector sz #f))
               (ancs (st-anchors tbl)))
          (do ((i 0 (+ i 1))) ((>= i s-count))
            (vector-set! saved-s i (slot-ref-logical tbl (+ s-start i))))
          (do ((i 0 (+ i 1))) ((>= i sz))
            (let* ((g (+ src-group-idx i))
                   (w0 (* i %group-stride))
                   (rel-p (if (= i 0) -1 (- (grp-parent tbl g) src-group-idx)))
                   (rel-si (- (grp-slot-start tbl g) s-start))
                   (phys (phys-group-idx tbl g))
                   (a (vector-ref ancs phys)))
              (s32vector-set! saved-g w0       (grp-key tbl g))
              (s32vector-set! saved-g (+ w0 1) (grp-info tbl g))
              (s32vector-set! saved-g (+ w0 2) rel-p)
              (s32vector-set! saved-g (+ w0 3) (grp-size tbl g))
              (s32vector-set! saved-g (+ w0 4) rel-si)
              (when a
                (vector-set! saved-a i a)
                ;; Detach temporarily without clearing anchor-loc so identity survives.
                (vector-set! ancs phys #f))))
          ;; 2. Excise [src-group-idx .. src-end) into the gaps (parent SIZE/node-count unchanged net!).
          (move-gap-to! tbl src-group-idx)
          (let ((gl (st-groups-gap-len tbl))
                (sgl (st-slots-gap-len tbl))
                (svec (st-slots tbl)))
            (do ((i 0 (+ i 1))) ((>= i s-count))
              (vector-set! svec (+ s-start sgl i) %slot-empty))
            (set-st-groups-gap-len! tbl (+ gl sz))
            (set-st-slots-gap-len! tbl (+ sgl s-count)))
          ;; 3. Reinsert at adjusted destination index.
          (let ((adj-before (if (< src-group-idx before-group-idx)
                                (- before-group-idx sz)
                                before-group-idx)))
            (move-gap-to! tbl adj-before)
            ;; Gap already has at least sz groups and s-count slots!
            (let ((gvec (st-groups tbl))
                  (svec (st-slots tbl))
                  (dst-ancs (st-anchors tbl))
                  (dst-sgs (st-slots-gap-start tbl)))
              (do ((i 0 (+ i 1))) ((>= i s-count))
                (vector-set! svec (+ dst-sgs i) (vector-ref saved-s i)))
              (do ((i 0 (+ i 1))) ((>= i sz))
                (let* ((dg (+ adj-before i))
                       (dw (* dg %group-stride))
                       (sw (* i %group-stride))
                       (rel-p (s32vector-ref saved-g (+ sw 2)))
                       (dp (if (= i 0) parent-idx (+ adj-before rel-p)))
                       (rel-si (s32vector-ref saved-g (+ sw 4)))
                       (a (vector-ref saved-a i)))
                  (s32vector-set! gvec dw       (s32vector-ref saved-g sw))
                  (s32vector-set! gvec (+ dw 1) (s32vector-ref saved-g (+ sw 1)))
                  (s32vector-set! gvec (+ dw 2) dp)
                  (s32vector-set! gvec (+ dw 3) (s32vector-ref saved-g (+ sw 3)))
                  (s32vector-set! gvec (+ dw 4) (+ dst-sgs rel-si))
                  (if a
                      (begin
                        (set-anchor-loc! a dg)
                        (vector-set! dst-ancs dg a))
                      (vector-set! dst-ancs dg #f))))
              (set-st-groups-gap-start! tbl (+ adj-before sz))
              (set-st-groups-gap-len! tbl (- (st-groups-gap-len tbl) sz))
              (set-st-slots-gap-start! tbl (+ dst-sgs s-count))
              (set-st-slots-gap-len! tbl (- (st-slots-gap-len tbl) s-count)))
            adj-before)))))))

;;; ============================================================================
;;; 7. Direct Non-Mutating Queries, Debug Summary & Invariant Checker
;;; ============================================================================

(define (slot-table-group-key tbl g)
  (assert-slot-table 'slot-table-group-key tbl)
  (assert-valid-group-index! 'slot-table-group-key tbl g)
  (grp-key tbl g))

(define (slot-table-group-parent tbl g)
  (assert-slot-table 'slot-table-group-parent tbl)
  (assert-valid-group-index! 'slot-table-group-parent tbl g)
  (grp-parent tbl g))

(define (slot-table-group-size tbl g)
  (assert-slot-table 'slot-table-group-size tbl)
  (assert-valid-group-index! 'slot-table-group-size tbl g)
  (grp-size tbl g))

(define (slot-table-group-is-node? tbl g)
  (assert-slot-table 'slot-table-group-is-node? tbl)
  (assert-valid-group-index! 'slot-table-group-is-node? tbl g)
  (info-is-node? (grp-info tbl g)))

(define (slot-table-group-raw-node-count tbl g)
  (assert-slot-table 'slot-table-group-raw-node-count tbl)
  (assert-valid-group-index! 'slot-table-group-raw-node-count tbl g)
  (info-raw-node-count (grp-info tbl g)))

(define (slot-table-group-effective-node-count tbl g)
  (assert-slot-table 'slot-table-group-effective-node-count tbl)
  (assert-valid-group-index! 'slot-table-group-effective-node-count tbl g)
  (grp-effective-nodes tbl g))

(define (slot-table-group-node tbl g)
  (assert-slot-table 'slot-table-group-node tbl)
  (assert-valid-group-index! 'slot-table-group-node tbl g)
  (let ((info (grp-info tbl g)))
    (if (info-is-node? info)
        (slot-ref-logical tbl (grp-slot-start tbl g))
        %slot-empty)))

(define (slot-table-set-group-node-raw! tbl g node-val)
  ;; Populates the node metadata slot on an unlocked scratch insert-table in Phase 2
  ;; right before OP_INSERT_SLOTS splices it into the live SlotTable (F-07).
  (assert-slot-table 'slot-table-set-group-node-raw! tbl)
  (when (or (st-writer? tbl) (> (st-readers tbl) 0))
    (raise-assertion-error 'slot-table-set-group-node-raw!
                           "target slot table must not have active readers or writer"))
  (assert-valid-group-index! 'slot-table-set-group-node-raw! tbl g)
  (let ((info (grp-info tbl g)))
    (unless (info-is-node? info)
      (raise-assertion-error 'slot-table-set-group-node-raw!
                             (format #f "group ~a is not a node group" g)))
    (slot-set-logical! tbl (grp-slot-start tbl g) node-val)
    node-val))

(define (slot-table-group-has-object-key? tbl g)
  (assert-slot-table 'slot-table-group-has-object-key? tbl)
  (assert-valid-group-index! 'slot-table-group-has-object-key? tbl g)
  (info-has-objkey? (grp-info tbl g)))

(define (slot-table-group-object-key tbl g)
  (assert-slot-table 'slot-table-group-object-key tbl)
  (assert-valid-group-index! 'slot-table-group-object-key tbl g)
  (let* ((info (grp-info tbl g))
         (off (grp-meta-offset-objkey info)))
    (if (< off 0)
        %slot-empty
        (slot-ref-logical tbl (+ (grp-slot-start tbl g) off)))))

(define (slot-table-group-has-aux? tbl g)
  (assert-slot-table 'slot-table-group-has-aux? tbl)
  (assert-valid-group-index! 'slot-table-group-has-aux? tbl g)
  (info-has-aux? (grp-info tbl g)))

(define (slot-table-group-aux tbl g)
  (assert-slot-table 'slot-table-group-aux tbl)
  (assert-valid-group-index! 'slot-table-group-aux tbl g)
  (let* ((info (grp-info tbl g))
         (off (grp-meta-offset-aux info)))
    (if (< off 0)
        %slot-empty
        (slot-ref-logical tbl (+ (grp-slot-start tbl g) off)))))

(define (slot-table-group-user-slot-count tbl g)
  (assert-slot-table 'slot-table-group-user-slot-count tbl)
  (assert-valid-group-index! 'slot-table-group-user-slot-count tbl g)
  (let* ((info (grp-info tbl g))
         (ustart (+ (grp-slot-start tbl g) (info-meta-slot-count info)))
         (send (grp-slot-end tbl g)))
    (max 0 (- send ustart))))

(define (slot-table-group-user-slot-at tbl g user-idx)
  (assert-slot-table 'slot-table-group-user-slot-at tbl)
  (assert-valid-group-index! 'slot-table-group-user-slot-at tbl g)
  (let* ((info (grp-info tbl g))
         (ustart (+ (grp-slot-start tbl g) (info-meta-slot-count info)))
         (send (grp-slot-end tbl g))
         (si (+ ustart user-idx)))
    (if (and (>= user-idx 0) (< si send))
        (slot-ref-logical tbl si)
        %slot-empty)))

(define (slot-table-set-group-user-slot-at! tbl g user-idx val)
  (assert-slot-table 'slot-table-set-group-user-slot-at! tbl)
  (when (or (st-writer? tbl) (> (st-readers tbl) 0))
    (raise-assertion-error 'slot-table-set-group-user-slot-at!
                           "target slot table must not have active readers or writer"))
  (assert-valid-group-index! 'slot-table-set-group-user-slot-at! tbl g)
  (unless (and (integer? user-idx) (exact? user-idx) (>= user-idx 0))
    (raise-assertion-error 'slot-table-set-group-user-slot-at!
                           (format #f "user-idx must be a non-negative exact integer, got ~s" user-idx)))
  (let* ((info (grp-info tbl g))
         (ustart (+ (grp-slot-start tbl g) (info-meta-slot-count info)))
         (send (grp-slot-end tbl g))
         (si (+ ustart user-idx)))
    (unless (< si send)
      (raise-assertion-error 'slot-table-set-group-user-slot-at!
                             (format #f "user-idx ~a out of bounds [0, ~a) for group ~a"
                                     user-idx (max 0 (- send ustart)) g)))
    (slot-set-logical! tbl si val)
    val))

(define (slot-table-collect-slots-in-group tbl g pred)
  ;; Non-mutating scan of all slots in subtree [g, g+size) matching pred (in pre-order).
  (assert-slot-table 'slot-table-collect-slots-in-group tbl)
  (assert-valid-group-index! 'slot-table-collect-slots-in-group tbl g)
  (let ((s-start (grp-slot-start tbl g))
        (s-end (grp-subtree-slot-end tbl g)))
    (let loop ((si s-start) (acc '()))
      (if (>= si s-end)
          (reverse acc)
          (let ((v (slot-ref-logical tbl si)))
            (loop (+ si 1) (if (pred v) (cons v acc) acc)))))))

(define (slot-table-find-ancestor-aux tbl g key-target)
  ;; Walks parent(g) upward returning the nearest ancestor's aux slot whose group key == key-target.
  (assert-slot-table 'slot-table-find-ancestor-aux tbl)
  (assert-valid-group-index! 'slot-table-find-ancestor-aux tbl g)
  (let loop ((cur (grp-parent tbl g)))
    (cond
     ((< cur 0) #f)
     ((and (= (grp-key tbl cur) key-target) (info-has-aux? (grp-info tbl cur)))
      (slot-table-group-aux tbl cur))
     (else (loop (grp-parent tbl cur))))))

(define (slot-table-applier-context tbl g delta-ht)
  ;; Computes:
  ;;   1. `node-path`: list of enclosing is-node? ancestor node objects from root down to nearest node ancestor
  ;;   2. `node-index`: exact starting Applier child index of group g within that nearest node ancestor
  ;;      (incorporating any Phase-1 sibling node-count deltas in delta-ht).
  (assert-slot-table 'slot-table-applier-context tbl)
  (assert-valid-group-index! 'slot-table-applier-context tbl g)
  (let collect-path ((cur g) (chain '()))
    (let ((p (grp-parent tbl cur)))
      (if (< p 0)
          (let ((full (cons cur chain)))
            ;; Find the deepest is-node? ancestor strictly above g.
            (let walk ((xs full) (node-ancs '()) (after-node '()))
              (cond
               ((null? xs)
                ;; Compute node-index along after-node (where head is nearest node anc or root).
                (values (reverse node-ancs)
                        (let sum-idx ((rem after-node) (idx 0))
                          (if (or (null? rem) (null? (cdr rem)))
                              idx
                              (let ((anc (car rem))
                                    (child (cadr rem)))
                                (let sib-loop ((s (+ anc 1)) (acc idx))
                                  (if (>= s child)
                                      (sum-idx (cdr rem) acc)
                                      (let ((d (if delta-ht (or (hashv-ref delta-ht s) 0) 0)))
                                        (sib-loop (+ s (grp-size tbl s))
                                                  (+ acc (grp-effective-nodes tbl s) d))))))))))
               ((= (car xs) g)
                ;; Reached g itself; stop collecting node ancestors.
                (walk '() node-ancs (append after-node (list g))))
               ((info-is-node? (grp-info tbl (car xs)))
                (walk (cdr xs)
                      (cons (slot-table-group-node tbl (car xs)) node-ancs)
                      (list (car xs))))
               (else
                (walk (cdr xs)
                      node-ancs
                      (if (null? after-node)
                          (list (car xs))
                          (append after-node (list (car xs)))))))))
          (collect-path p (cons cur chain))))))

(define (slot-table-summary-tree tbl)
  ;; Non-mutating S-expression tree representation for tests and inspector.
  (assert-slot-table 'slot-table-summary-tree tbl)
  (if (st-writer? tbl)
      '(locked-by-writer)
      (let ((gc (st-group-count tbl)))
        (define (build-node g)
          (let* ((k (grp-key tbl g))
                 (info (grp-info tbl g))
                 (sz (grp-size tbl g))
                 (end-g (+ g sz))
                 (children
                  (let lp ((c (+ g 1)) (acc '()))
                    (if (>= c end-g)
                        (reverse acc)
                        (lp (+ c (grp-size tbl c))
                            (cons (build-node c) acc)))))
                 (okey (and (info-has-objkey? info) (slot-table-group-object-key tbl g))))
            (list (if (info-is-node? info) 'node 'group)
                  k
                  (if (info-has-objkey? info) (cons 'key okey) 'no-key)
                  (cons 'nodes (grp-effective-nodes tbl g))
                  children)))
        (let loop ((g 0) (acc '()))
          (if (>= g gc)
              (reverse acc)
              (loop (+ g (grp-size tbl g))
                    (cons (build-node g) acc)))))))

(define (slot-table-check-invariants! tbl)
  (assert-slot-table 'slot-table-check-invariants! tbl)
  (when (st-writer? tbl)
    (raise-assertion-error 'slot-table-check-invariants!
                           "cannot check invariants while writer is active"))
  (let* ((gcap (st-groups-cap tbl))
         (gs (st-groups-gap-start tbl))
         (gl (st-groups-gap-len tbl))
         (gc (- gcap gl))
         (scap (st-slots-cap tbl))
         (sgs (st-slots-gap-start tbl))
         (sgl (st-slots-gap-len tbl))
         (sc (- scap sgl))
         (svec (st-slots tbl))
         (ancs (st-anchors tbl)))
    ;; 1. Gap bounds.
    (unless (and (>= gs 0) (>= gl 0) (<= (+ gs gl) gcap)
                 (= (s32vector-length (st-groups tbl)) (* gcap %group-stride))
                 (= (vector-length ancs) gcap))
      (raise-assertion-error 'slot-table-check-invariants!
                             "invalid group gap bounds or backing array length"))
    (unless (and (>= sgs 0) (>= sgl 0) (<= (+ sgs sgl) scap)
                 (= (vector-length svec) scap))
      (raise-assertion-error 'slot-table-check-invariants!
                             "invalid slot gap bounds or backing vector length"))
    (unless (and (= gs gc) (= sgs sc))
      (raise-assertion-error 'slot-table-check-invariants!
                             (format #f "resting slot table gaps not normalized to end (gs=~a gc=~a sgs=~a sc=~a)"
                                     gs gc sgs sc)))
    ;; 2. Dead-reference scrubbing in slot gap & anchor gap.
    (do ((i sgs (+ i 1))) ((>= i (+ sgs sgl)))
      (unless (slot-empty? (vector-ref svec i))
        (raise-assertion-error 'slot-table-check-invariants!
                               (format #f "slot gap index ~a retained non-empty value" i))))
    (do ((i gs (+ i 1))) ((>= i (+ gs gl)))
      (unless (eq? (vector-ref ancs i) #f)
        (raise-assertion-error 'slot-table-check-invariants!
                               (format #f "anchor gap index ~a retained non-#f value" i))))
    ;; 3. Monotonic DATA_ANCHORs, sign convention, & O(1) anchor consistency.
    (let ((prev-si 0))
      (do ((g 0 (+ g 1))) ((>= g gc))
        (let* ((phys (phys-group-idx tbl g))
               (raw-si (s32vector-ref (st-groups tbl) (+ (* phys %group-stride) 4)))
               (si (decode-slot-loc raw-si sc))
               (end-si (grp-slot-end tbl g))
               (meta-n (info-meta-slot-count (grp-info tbl g)))
               (a (vector-ref ancs phys)))
          (if (< g gs)
              (when (< raw-si 0)
                (raise-assertion-error 'slot-table-check-invariants!
                                       (format #f "pre-gap group ~a has negative DATA_ANCHOR ~a" g raw-si)))
              (when (>= raw-si 0)
                (raise-assertion-error 'slot-table-check-invariants!
                                       (format #f "post-gap group ~a has non-negative DATA_ANCHOR ~a" g raw-si))))
          (unless (and (>= si prev-si) (<= si sc) (>= (- end-si si) meta-n))
            (raise-assertion-error 'slot-table-check-invariants!
                                   (format #f "group ~a slot range [~a, ~a) invalid (prev=~a meta=~a sc=~a)"
                                           g si end-si prev-si meta-n sc)))
          (set! prev-si end-si)
          (when a
            (unless (and (slot-anchor-valid? tbl a)
                         (= (slot-anchor->group-index tbl a) g))
              (raise-assertion-error 'slot-table-check-invariants!
                                     (format #f "anchor at group ~a drifted" g)))))))
    ;; 4. Exact pre-order DFS tree covering [0, gc), verifying PARENT, SIZE, and raw-node-count.
    (define (check-subtree g expected-parent limit)
      (let* ((p (grp-parent tbl g))
             (sz (grp-size tbl g))
             (end-g (+ g sz))
             (info (grp-info tbl g)))
        (unless (= p expected-parent)
          (raise-assertion-error 'slot-table-check-invariants!
                                 (format #f "group ~a parent mismatch: got ~a, expected ~a"
                                         g p expected-parent)))
        (unless (and (>= sz 1) (<= end-g limit))
          (raise-assertion-error 'slot-table-check-invariants!
                                 (format #f "group ~a size ~a exceeds parent limit ~a"
                                         g sz limit)))
        (let loop ((c (+ g 1)) (acc-nodes 0))
          (if (= c end-g)
              (begin
                (unless (= (info-raw-node-count info) acc-nodes)
                  (raise-assertion-error 'slot-table-check-invariants!
                                         (format #f "group ~a raw-node-count ~a != child sum ~a"
                                                 g (info-raw-node-count info) acc-nodes)))
                (if (info-is-node? info) 1 acc-nodes))
              (begin
                (when (> c end-g)
                  (raise-assertion-error 'slot-table-check-invariants!
                                         (format #f "children of group ~a overflowed end ~a" g end-g)))
                (let ((cn (check-subtree c g end-g)))
                  (loop (+ c (grp-size tbl c)) (+ acc-nodes cn))))))))
    (let loop ((g 0))
      (when (< g gc)
        (check-subtree g -1 gc)
        (loop (+ g (grp-size tbl g)))))
    #t))
