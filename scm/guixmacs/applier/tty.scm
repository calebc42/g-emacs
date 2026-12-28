;;; guixmacs --- Fibers CML -nw Terminal Reactor & %tty-mosaic-applier (M2D Step 3)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Wraps <headless-session> (3-phase Recompose / Layout / Draw + DEC 2026 ANSI)
;;; inside a non-blocking Fibers Concurrent ML `choice-operation' event loop over
;;; /dev/tty or an injected PTY slave path/FD:
;;;   - INV-B5: Zero eager (fibers ...) or (system repl ...) imports (#:autoload only)
;;;   - INV-F1: Zero dynamic-wind barriers (uses call-with-eval-cleanup / with-fluid*)
;;;   - INV-TTY1: Non-blocking Fibers CML reactor with cooperative EAGAIN write backpressure
;;;   - INV-TTY3: Synchronized DEC Mode 2026 delta emission + DECRPM 2026 auto-negotiation
;;;   - Linux n_tty (VMIN=0, VTIME=0) safe: <fd-multiplexer> EPOLLHUP|EPOLLERR check
;;;     prevents both premature false-EOF on idle TTY and CPU spin on PTY disconnect
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs applier tty)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module ((guixmacs kernel raw)
                #:select (GM_EBADF
                          GM_EPOLLIN
                          GM_EPOLLHUP
                          GM_EPOLLERR
                          GM_SIGWINCH
                          gm-tty-open
                          gm-tty-winsize
                          gm-tty-enter-raw!
                          gm-tty-leave-raw!
                          gm-tty-read!
                          gm-tty-write!))
  #:use-module (guixmacs result)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs util)
  #:use-module (guixmacs kernel reactor)
  #:use-module (guixmacs compose runtime)
  #:use-module (guixmacs ui design)
  #:use-module (guixmacs tty ansi)
  #:use-module (guixmacs tty input)
  #:use-module (guixmacs ui layout)
  #:use-module (guixmacs applier headless)
  ;; INV-B5: strictly lazy Fibers autoloads.
  #:autoload (fibers) (spawn-fiber)
  #:autoload (fibers scheduler) (current-scheduler)
  #:autoload (fibers conditions) (make-condition signal-condition! wait-operation)
  #:autoload (fibers operations) (choice-operation wrap-operation perform-operation)
  #:export (%tty-mosaic-applier
            <tty-session>
            tty-session?
            start-tty-session
            tty-session-running?
            tty-session-closed?
            tty-session-request-stop!
            tty-session-stopped-operation
            tty-session-wait
            tty-session-stop!
            call-with-tty-session
            run-tty-session!
            tty-session-wake!
            tty-session-poll-winsize!
            tty-session-headless
            tty-session-fd
            tty-session-raw-mode?
            tty-session-width
            tty-session-height
            tty-session-composition
            tty-session-root
            tty-session-surface
            tty-session-encoder
            tty-session-focus-manager
            tty-session-theme
            tty-session-set-theme!
            tty-session-cursor-blink-visible?
            tty-session-stats
            tty-session-exit-value
            tty-session-error))

;;; ============================================================================
;;; 1. Constants & %tty-mosaic-applier (%applier-contract)
;;; ============================================================================

(define-once %current-tty-session-fluid (make-fluid #f))
(define %decrqm-2026-bv (string->utf8 "\x1b[?2026$p"))
(define %tty-read-buf-size 4096)
(define %tty-max-burst-reads 4)
(define %tty-errno-eio 5)

(define %layout-current-node   (contract-ref %layout-node-applier 'current-node))
(define %layout-down!          (contract-ref %layout-node-applier 'down!))
(define %layout-up!            (contract-ref %layout-node-applier 'up!))
(define %layout-insert-top!    (contract-ref %layout-node-applier 'insert-top-down!))
(define %layout-insert-bot!    (contract-ref %layout-node-applier 'insert-bottom-up!))
(define %layout-remove!        (contract-ref %layout-node-applier 'remove!))
(define %layout-move!          (contract-ref %layout-node-applier 'move!))
(define %layout-clear!         (contract-ref %layout-node-applier 'clear!))
(define %layout-begin-changes! (contract-ref %layout-node-applier 'on-begin-changes!))
(define %layout-end-changes!   (contract-ref %layout-node-applier 'on-end-changes!))

(define-implementation %tty-mosaic-applier %applier-contract
  ((current-node state)
    (%layout-current-node state))
  ((down! state node)
    (%layout-down! state node))
  ((up! state)
    (%layout-up! state))
  ((insert-top-down! state index node)
    (%layout-insert-top! state index node))
  ((insert-bottom-up! state index node)
    (%layout-insert-bot! state index node))
  ((remove! state index count)
    (%layout-remove! state index count))
  ((move! state from to count)
    (%layout-move! state from to count))
  ((clear! state)
    (%layout-clear! state))
  ((on-begin-changes! state)
    (%layout-begin-changes! state))
  ((on-end-changes! state)
    (%layout-end-changes! state)))

;;; ============================================================================
;;; 2. <tty-session> Record, Validation & Accessors
;;; ============================================================================

(define-hot-record-type <tty-session>
  (%make-tty-session headless
                     tty-mfd
                     saved-termios-box
                     hup-mux
                     dirty-sig
                     frame-pending-box
                     esc-timer
                     esc-armed-box
                     escape-timeout-ms
                     blink-timer
                     cursor-blink-ms
                     on-cursor-blink
                     blink-visible-box
                     sigwinch-watcher
                     on-resize
                     stop-req-box
                     stop-cond
                     running-box
                     closed-box
                     stopped-cond
                     exit-val-box
                     error-box
                     bytes-read
                     bytes-written
                     frames-written
                     sigwinch-count
                     escape-timeouts
                     blink-toggles)
  tty-session?
  (headless          tty-session-headless)
  (tty-mfd           ts-tty-mfd)
  (saved-termios-box ts-saved-termios-box)
  (hup-mux           ts-hup-mux)
  (dirty-sig         ts-dirty-sig)
  (frame-pending-box ts-frame-pending-box)
  (esc-timer         ts-esc-timer)
  (esc-armed-box     ts-esc-armed-box)
  (escape-timeout-ms ts-escape-timeout-ms)
  (blink-timer       ts-blink-timer)
  (cursor-blink-ms   ts-cursor-blink-ms)
  (on-cursor-blink   ts-on-cursor-blink)
  (blink-visible-box ts-blink-visible-box)
  (sigwinch-watcher  ts-sigwinch-watcher)
  (on-resize         ts-on-resize)
  (stop-req-box      ts-stop-req-box)
  (stop-cond         ts-stop-cond)
  (running-box       ts-running-box)
  (closed-box        ts-closed-box)
  (stopped-cond      ts-stopped-cond)
  (exit-val-box      ts-exit-val-box)
  (error-box         ts-error-box)
  (bytes-read        ts-bytes-read      set-ts-bytes-read!)
  (bytes-written     ts-bytes-written   set-ts-bytes-written!)
  (frames-written    ts-frames-written  set-ts-frames-written!)
  (sigwinch-count    ts-sigwinch-count  set-ts-sigwinch-count!)
  (escape-timeouts   ts-escape-timeouts set-ts-escape-timeouts!)
  (blink-toggles     ts-blink-toggles   set-ts-blink-toggles!))

(define (assert-tty-session who sess)
  (unless (tty-session? sess)
    (raise-assertion-error who (format #f "expected <tty-session>, got ~s" sess))))

(define (assert-tty-dim who name val)
  (unless (and (integer? val) (exact? val) (>= val 1) (<= val %max-constraint-dim))
    (raise-assertion-error
     who
     (format #f "~a must be an exact integer in [1, ~a], got ~s"
             name %max-constraint-dim val))))

(define (tty-session-running? sess)
  (assert-tty-session 'tty-session-running? sess)
  (atomic-box-ref (ts-running-box sess)))

(define (tty-session-closed? sess)
  (assert-tty-session 'tty-session-closed? sess)
  (atomic-box-ref (ts-closed-box sess)))

(define (tty-session-fd sess)
  (assert-tty-session 'tty-session-fd sess)
  (managed-fd-fd (ts-tty-mfd sess)))

(define (tty-session-raw-mode? sess)
  (assert-tty-session 'tty-session-raw-mode? sess)
  (and (not (tty-session-closed? sess))
       (atomic-box-ref (ts-saved-termios-box sess))
       #t))

(define (tty-session-width sess)
  (assert-tty-session 'tty-session-width sess)
  (headless-width (tty-session-headless sess)))

(define (tty-session-height sess)
  (assert-tty-session 'tty-session-height sess)
  (headless-height (tty-session-headless sess)))

(define (tty-session-composition sess)
  (assert-tty-session 'tty-session-composition sess)
  (headless-composition (tty-session-headless sess)))

(define (tty-session-root sess)
  (assert-tty-session 'tty-session-root sess)
  (headless-root (tty-session-headless sess)))

(define (tty-session-surface sess)
  (assert-tty-session 'tty-session-surface sess)
  (headless-surface (tty-session-headless sess)))

(define (tty-session-encoder sess)
  (assert-tty-session 'tty-session-encoder sess)
  (headless-encoder (tty-session-headless sess)))

(define (tty-session-focus-manager sess)
  (assert-tty-session 'tty-session-focus-manager sess)
  (headless-focus-manager (tty-session-headless sess)))

(define (tty-session-theme sess)
  (assert-tty-session 'tty-session-theme sess)
  (headless-theme (tty-session-headless sess)))

(define (tty-session-set-theme! sess new-theme)
  (assert-tty-session 'tty-session-set-theme! sess)
  (when (tty-session-closed? sess)
    (raise-assertion-error 'tty-session-set-theme! "tty session is closed"))
  (headless-set-theme! (tty-session-headless sess) new-theme)
  (tty-session-wake! sess)
  #t)

(define (tty-session-cursor-blink-visible? sess)
  (assert-tty-session 'tty-session-cursor-blink-visible? sess)
  (atomic-box-ref (ts-blink-visible-box sess)))

(define (tty-session-exit-value sess)
  (assert-tty-session 'tty-session-exit-value sess)
  (atomic-box-ref (ts-exit-val-box sess)))

(define (tty-session-error sess)
  (assert-tty-session 'tty-session-error sess)
  (atomic-box-ref (ts-error-box sess)))

(define (tty-session-stats sess)
  (assert-tty-session 'tty-session-stats sess)
  (append (headless-stats (tty-session-headless sess))
          `((bytes-read . ,(ts-bytes-read sess))
            (bytes-written . ,(ts-bytes-written sess))
            (frames-written . ,(ts-frames-written sess))
            (sigwinch-count . ,(ts-sigwinch-count sess))
            (escape-timeouts . ,(ts-escape-timeouts sess))
            (blink-toggles . ,(ts-blink-toggles sess)))))

;;; ============================================================================
;;; 3. Cooperative Non-Blocking I/O, Input Drain & Frame Coalescing
;;; ============================================================================

(define (tty-write-bytes-raw! tty-mfd sess-or-f bv start count cooperative?)
  (let ((end (+ start count)))
    (let lp ((pos start) (spin 0))
      (if (>= pos end)
          (ok (- pos start))
          (let ((step
                 (with-managed-fd
                  tty-mfd
                  (lambda () (err (errno->kernel-error 'tty-write GM_EBADF)))
                  (lambda (fd)
                    (let ((rc (gm-tty-write! fd bv pos (- end pos))))
                      (cond
                       ((not rc) 'would-block)
                       ((> rc 0) (ok rc))
                       ((= rc 0) 'would-block)
                       (else (err (errno->kernel-error 'tty-write rc)))))))))
            (cond
             ((ok? step)
              (let ((n (ok-value step)))
                (when sess-or-f
                  (set-ts-bytes-written! sess-or-f (+ (ts-bytes-written sess-or-f) n)))
                (lp (+ pos n) 0)))
             ((eq? step 'would-block)
              (cond
               (cooperative?
                (let ((open? (perform-operation (managed-fd-writable-operation tty-mfd))))
                  (if open?
                      (lp pos 0)
                      (err (errno->kernel-error 'tty-write GM_EBADF)))))
               ((< spin 64)
                (usleep 1000)
                (lp pos (+ spin 1)))
               (else
                (ok (- pos start)))))
             (else step)))))))

(define (tty-write-bv! sess bv)
  (let ((len (bytevector-length bv)))
    (if (= len 0)
        (ok 0)
        (tty-write-bytes-raw! (ts-tty-mfd sess) sess bv 0 len
                              (and (false-if-exception (current-scheduler)) #t)))))

(define (tty-session-wake! sess)
  (assert-tty-session 'tty-session-wake! sess)
  (unless (atomic-box-ref (ts-closed-box sess))
    (when (eq? (atomic-box-compare-and-swap! (ts-frame-pending-box sess) #f #t) #f)
      (false-if-exception (event-signal! (ts-dirty-sig sess) 1))))
  #t)

(define (tty-flush-dirty-frame! sess)
  ;; Clear pending flag BEFORE rendering so mutations arriving mid-frame re-signal dirty-sig.
  (atomic-box-set! (ts-frame-pending-box sess) #f)
  (maybe-test-yield!)
  (if (or (atomic-box-ref (ts-closed-box sess))
          (headless-session-disposed? (tty-session-headless sess)))
      (ok #t)
      (let* ((bv (headless-render-frame! (tty-session-headless sess)))
             (len (bytevector-length bv)))
        (if (= len 0)
            (ok #t)
            (let ((wres (tty-write-bv! sess bv)))
              (if (ok? wres)
                  (begin
                    (set-ts-frames-written! sess (+ (ts-frames-written sess) 1))
                    (ok #t))
                  wres))))))

(define (tty-fd-hangup? sess)
  (let ((mux (ts-hup-mux sess)))
    (if (not mux)
        #f
        (let ((res (mux-poll-ready! mux)))
          (and (ok? res)
               (> (ok-value res) 0)
               (not (= (logand (mux-ready-events mux 0)
                               (logior GM_EPOLLHUP GM_EPOLLERR))
                       0)))))))

(define (tty-drain-input! sess read-buf)
  ;; Reads available bytes after epoll reported readable. Handles Linux n_tty
  ;; VMIN=0/VTIME=0 returning 0 on empty buffer vs EPOLLHUP|EPOLLERR on disconnect.
  (let ((tty-mfd (ts-tty-mfd sess))
        (hs (tty-session-headless sess))
        (cap (bytevector-length read-buf)))
    (let ((first
           (with-managed-fd
            tty-mfd
            (lambda () 'closed)
            (lambda (fd) (gm-tty-read! fd read-buf 0 cap)))))
      (cond
       ((eq? first 'closed) 'eof)
       ((not first) 'spurious)
       ((and (integer? first) (> first 0))
        (set-ts-bytes-read! sess (+ (ts-bytes-read sess) first))
        (headless-feed-bytes! hs read-buf 0 first)
        ;; Drain bounded bursts so large pastes coalesce into a single render frame.
        (let burst ((i 0))
          (when (and (< i %tty-max-burst-reads)
                     (not (atomic-box-ref (ts-stop-req-box sess)))
                     (not (atomic-box-ref (ts-closed-box sess))))
            (let ((n (with-managed-fd
                      tty-mfd
                      (lambda () #f)
                      (lambda (fd) (gm-tty-read! fd read-buf 0 cap)))))
              (when (and (integer? n) (> n 0))
                (set-ts-bytes-read! sess (+ (ts-bytes-read sess) n))
                (headless-feed-bytes! hs read-buf 0 n)
                (burst (+ i 1))))))
        'data)
       ((eqv? first 0)
        (if (tty-fd-hangup? sess) 'eof 'spurious))
       ((and (integer? first) (= first (- %tty-errno-eio)))
        'eof)
       ((integer? first)
        (err (errno->kernel-error 'tty-read first)))
       (else 'spurious)))))

(define (sync-escape-timer! sess)
  (let* ((hs (tty-session-headless sess))
         (pend? (tty-input-pending-escape? (headless-input-parser hs))))
    (cond
     (pend?
      (timer-arm-ms! (ts-esc-timer sess) (ts-escape-timeout-ms sess) 0)
      (atomic-box-set! (ts-esc-armed-box sess) #t))
     ((atomic-box-swap! (ts-esc-armed-box sess) #f)
      (timer-disarm! (ts-esc-timer sess))))))

(define (reset-cursor-blink-on-activity! sess)
  (let ((bt (ts-blink-timer sess))
        (ms (ts-cursor-blink-ms sess)))
    (when (and bt (> ms 0))
      (timer-arm-ms! bt ms ms)
      (unless (atomic-box-ref (ts-blink-visible-box sess))
        (atomic-box-set! (ts-blink-visible-box sess) #t)
        (let ((cb (ts-on-cursor-blink sess)))
          (when cb (cb #t)))))))

(define (tty-session-poll-winsize! sess)
  (assert-tty-session 'tty-session-poll-winsize! sess)
  (if (tty-session-closed? sess)
      #f
      (let ((ws (with-managed-fd
                 (ts-tty-mfd sess)
                 (lambda () #f)
                 (lambda (fd) (gm-tty-winsize fd)))))
        (if (not (vector? ws))
            #f
            (let ((raw-rows (vector-ref ws 0))
                  (raw-cols (vector-ref ws 1)))
              (if (not (and (> raw-rows 0) (> raw-cols 0)))
                  #f
                  (let* ((rows (min %max-constraint-dim raw-rows))
                         (cols (min %max-constraint-dim raw-cols))
                         (hs (tty-session-headless sess)))
                    (if (and (= cols (headless-width hs))
                             (= rows (headless-height hs)))
                        #f
                        (begin
                          (headless-resize! hs cols rows)
                          (let ((cb (ts-on-resize sess)))
                            (when cb (cb cols rows)))
                          (tty-session-wake! sess)
                          #t)))))))))

;;; ============================================================================
;;; 4. Teardown, Stop Protocol & Reactor Loop
;;; ============================================================================

(define (tty-session-close! sess)
  (when (eq? (atomic-box-compare-and-swap! (ts-closed-box sess) #f #t) #f)
    (atomic-box-set! (ts-stop-req-box sess) #t)
    (false-if-exception (signal-condition! (ts-stop-cond sess)))
    ;; 1. Best-effort flush terminal reset / leave-alt-screen sequence while raw FD is open.
    (let* ((leave-bv (ansi-leave-session-bytes))
           (coop? (and (false-if-exception (current-scheduler)) #t)))
      (false-if-exception
       (tty-write-bytes-raw! (ts-tty-mfd sess) sess leave-bv 0 (bytevector-length leave-bv) coop?)))
    ;; 2. Restore saved termios before closing FD.
    (let ((saved (atomic-box-swap! (ts-saved-termios-box sess) #f)))
      (when saved
        (false-if-exception
         (with-managed-fd
          (ts-tty-mfd sess)
          (lambda () #f)
          (lambda (fd) (gm-tty-leave-raw! fd saved))))))
    ;; 3. Close epoll, timers, signalfd, eventfd, and TTY FD cleanly.
    (let ((mux (ts-hup-mux sess))
          (fd (managed-fd-fd (ts-tty-mfd sess))))
      (when mux
        (when (>= fd 0)
          (false-if-exception (mux-del! mux fd)))
        (false-if-exception (close-fd-multiplexer! mux))))
    (when (ts-esc-timer sess)
      (false-if-exception (timer-disarm! (ts-esc-timer sess)))
      (false-if-exception (close-timer! (ts-esc-timer sess))))
    (when (ts-blink-timer sess)
      (false-if-exception (timer-disarm! (ts-blink-timer sess)))
      (false-if-exception (close-timer! (ts-blink-timer sess))))
    (when (ts-sigwinch-watcher sess)
      (false-if-exception (close-signal-watcher! (ts-sigwinch-watcher sess))))
    (when (ts-dirty-sig sess)
      (false-if-exception (close-event-signal! (ts-dirty-sig sess))))
    (false-if-exception (managed-fd-close! (ts-tty-mfd sess) 'close-tty-session))
    (let ((hs (tty-session-headless sess)))
      (when hs
        (false-if-exception (headless-dispose! hs)))))
  #t)

(define* (tty-session-request-stop! sess #:optional (exit-value #t))
  (assert-tty-session 'tty-session-request-stop! sess)
  (when (eq? (atomic-box-compare-and-swap! (ts-stop-req-box sess) #f #t) #f)
    (atomic-box-set! (ts-exit-val-box sess) exit-value))
  (false-if-exception (signal-condition! (ts-stop-cond sess)))
  #t)

(define (tty-session-stopped-operation sess)
  (assert-tty-session 'tty-session-stopped-operation sess)
  (wrap-operation (wait-operation (ts-stopped-cond sess))
                  (lambda () (tty-session-exit-value sess))))

(define (tty-session-wait sess)
  (assert-tty-session 'tty-session-wait sess)
  (require-fibers-scheduler 'tty-session-wait)
  (perform-operation (tty-session-stopped-operation sess)))

(define (tty-session-stop! sess)
  (assert-tty-session 'tty-session-stop! sess)
  (unless (atomic-box-ref (ts-stop-req-box sess))
    (tty-session-request-stop! sess))
  (cond
   ;; Re-entrant stop from inside this session's own reactor Fiber: never self-wait!
   ((eq? (fluid-ref %current-tty-session-fluid) sess)
    (tty-session-exit-value sess))
   ;; Another Fiber inside an active Fibers scheduler: wait for clean reactor exit.
   ((and (atomic-box-ref (ts-running-box sess))
         (false-if-exception (current-scheduler)))
    (perform-operation (tty-session-stopped-operation sess))
    (tty-session-close! sess)
    (tty-session-exit-value sess))
   (else
    (tty-session-close! sess)
    (tty-session-exit-value sess))))

(define (build-reactor-choice sess)
  (let* ((ops (list
               (wrap-operation (wait-operation (ts-stop-cond sess))
                               (lambda () 'stop))
               (wrap-operation (managed-fd-readable-operation (ts-tty-mfd sess))
                               (lambda (open?) (if open? 'tty-readable 'closed)))
               (wrap-operation (timer-operation (ts-esc-timer sess))
                               (lambda (res) (cons 'esc-timer res)))
               (wrap-operation (event-signal-operation (ts-dirty-sig sess))
                               (lambda (res) (cons 'dirty res)))))
         (ops (if (ts-sigwinch-watcher sess)
                  (cons (wrap-operation (signal-watcher-operation (ts-sigwinch-watcher sess))
                                        (lambda (res) (cons 'sigwinch res)))
                        ops)
                  ops))
         (ops (if (ts-blink-timer sess)
                  (cons (wrap-operation (timer-operation (ts-blink-timer sess))
                                        (lambda (res) (cons 'blink res)))
                        ops)
                  ops)))
    (apply choice-operation ops)))

(define (drain-extra-sigwinch! watcher sess)
  (let lp ()
    (let ((r (signal-watcher-read! watcher)))
      (when (and (ok? r) (ok-value r))
        (set-ts-sigwinch-count! sess (+ (ts-sigwinch-count sess) 1))
        (lp)))))

(define (run-tty-reactor-loop! sess)
  (let ((read-buf (make-bytevector %tty-read-buf-size 0))
        (hs (tty-session-headless sess)))
    (define (maybe-flush!)
      (if (or (atomic-box-ref (ts-stop-req-box sess))
              (atomic-box-ref (ts-closed-box sess)))
          'stop
          (if (or (atomic-box-ref (ts-frame-pending-box sess))
                  (headless-needs-frame? hs))
              (let ((res (tty-flush-dirty-frame! sess)))
                (if (err? res)
                    (begin
                      (atomic-box-set! (ts-error-box sess) (err-error res))
                      'stop)
                    'ok))
              'ok)))
    (let loop ()
      (unless (or (atomic-box-ref (ts-stop-req-box sess))
                  (atomic-box-ref (ts-closed-box sess)))
        (let ((ev (perform-operation (build-reactor-choice sess))))
          (maybe-test-yield!)
          (cond
           ((or (eq? ev 'stop) (eq? ev 'closed))
            #t)
           ((eq? ev 'tty-readable)
            (let ((rd (tty-drain-input! sess read-buf)))
              (cond
               ((eq? rd 'eof) #t)
               ((err? rd)
                (atomic-box-set! (ts-error-box sess) (err-error rd))
                #t)
               ((eq? rd 'data)
                (sync-escape-timer! sess)
                (reset-cursor-blink-on-activity! sess)
                (when (eq? (maybe-flush!) 'ok)
                  (loop)))
               (else
                (loop)))))
           ((and (pair? ev) (eq? (car ev) 'esc-timer))
            (atomic-box-set! (ts-esc-armed-box sess) #f)
            (when (ok? (cdr ev))
              (set-ts-escape-timeouts! sess (+ (ts-escape-timeouts sess) 1))
              (headless-flush-escape-timeout! hs)
              (reset-cursor-blink-on-activity! sess))
            (when (eq? (maybe-flush!) 'ok)
              (loop)))
           ((and (pair? ev) (eq? (car ev) 'sigwinch))
            (when (ok? (cdr ev))
              (set-ts-sigwinch-count! sess (+ (ts-sigwinch-count sess) 1))
              (drain-extra-sigwinch! (ts-sigwinch-watcher sess) sess)
              (tty-session-poll-winsize! sess))
            (when (eq? (maybe-flush!) 'ok)
              (loop)))
           ((and (pair? ev) (eq? (car ev) 'blink))
            (when (ok? (cdr ev))
              (set-ts-blink-toggles! sess (+ (ts-blink-toggles sess) 1))
              (let ((next-vis? (not (atomic-box-ref (ts-blink-visible-box sess)))))
                (atomic-box-set! (ts-blink-visible-box sess) next-vis?)
                (let ((cb (ts-on-cursor-blink sess)))
                  (when cb (cb next-vis?)))))
            (when (eq? (maybe-flush!) 'ok)
              (loop)))
           ((and (pair? ev) (eq? (car ev) 'dirty))
            (when (eq? (maybe-flush!) 'ok)
              (loop)))
           (else
            (loop))))))))

;;; ============================================================================
;;; 5. Session Constructors & Scoped Runners
;;; ============================================================================

(define* (start-tty-session content-thunk
                            #:key
                            (tty-target #f)
                            (fallback-width 80)
                            (fallback-height 24)
                            (color-mode 'auto)
                            (sync-output? #t)
                            (query-decrpm-2026? #t)
                            (theme %dark-theme)
                            (tab-focus-navigation? #t)
                            (escape-timeout-ms 25)
                            (cursor-blink-ms 0)
                            (on-cursor-blink #f)
                            (watch-sigwinch? 'auto)
                            (on-resize #f)
                            (on-event #f))
  "Open TTY-TARGET (#f for /dev/tty, string path, or exact fd), enter non-blocking
raw mode, render Frame 1 with DEC Mode 2026 sync output, and spawn the Fibers CML
reactor Fiber. Returns `(ok <tty-session>)' or `(err <kernel-error>)'."
  (unless (procedure? content-thunk)
    (raise-assertion-error 'start-tty-session
                           (format #f "expected procedure content-thunk, got ~s" content-thunk)))
  (unless (or (not tty-target)
              (string? tty-target)
              (and (integer? tty-target) (exact? tty-target) (>= tty-target 0)))
    (raise-assertion-error 'start-tty-session
                           (format #f "tty-target must be #f, string path, or non-neg fd, got ~s"
                                   tty-target)))
  (assert-tty-dim 'start-tty-session "fallback-width" fallback-width)
  (assert-tty-dim 'start-tty-session "fallback-height" fallback-height)
  (unless (or (eq? color-mode 'auto)
              (memq color-mode '(truecolor ansi256 ansi16 no-color)))
    (raise-assertion-error 'start-tty-session
                           (format #f "invalid color-mode ~s" color-mode)))
  (unless (boolean? sync-output?)
    (raise-assertion-error 'start-tty-session "sync-output? must be boolean"))
  (unless (boolean? query-decrpm-2026?)
    (raise-assertion-error 'start-tty-session "query-decrpm-2026? must be boolean"))
  (unless (ui-theme? theme)
    (raise-assertion-error 'start-tty-session
                           (format #f "expected <ui-theme>, got ~s" theme)))
  (unless (boolean? tab-focus-navigation?)
    (raise-assertion-error 'start-tty-session "tab-focus-navigation? must be boolean"))
  (unless (and (integer? escape-timeout-ms) (exact? escape-timeout-ms) (>= escape-timeout-ms 1))
    (raise-assertion-error 'start-tty-session
                           (format #f "escape-timeout-ms must be exact integer >= 1, got ~s"
                                   escape-timeout-ms)))
  (unless (and (integer? cursor-blink-ms) (exact? cursor-blink-ms) (>= cursor-blink-ms 0))
    (raise-assertion-error 'start-tty-session
                           (format #f "cursor-blink-ms must be exact integer >= 0, got ~s"
                                   cursor-blink-ms)))
  (when (and on-cursor-blink (not (procedure? on-cursor-blink)))
    (raise-assertion-error 'start-tty-session "on-cursor-blink must be #f or procedure"))
  (unless (or (eq? watch-sigwinch? 'auto) (boolean? watch-sigwinch?))
    (raise-assertion-error 'start-tty-session "watch-sigwinch? must be 'auto or boolean"))
  (when (and on-resize (not (procedure? on-resize)))
    (raise-assertion-error 'start-tty-session "on-resize must be #f or procedure"))
  (when (and on-event (not (procedure? on-event)))
    (raise-assertion-error 'start-tty-session "on-event must be #f or procedure"))
  (require-fibers-scheduler 'start-tty-session)

  (let* ((eff-color-mode (if (eq? color-mode 'auto) (detect-color-mode) color-mode))
         (eff-sigwinch? (if (eq? watch-sigwinch? 'auto) (not tty-target) watch-sigwinch?))
         (saved-termios-box (make-atomic-box #f))
         (open-err #f)
         (tty-mfd
          (adopt-managed-fd!
           (lambda ()
             (let ((fd (if tty-target (gm-tty-open tty-target) (gm-tty-open))))
               (when (< fd 0) (set! open-err fd))
               fd))
           #:before-close
           (lambda (raw-fd)
             ;; Lock-free INV-F3 GC fallback restore if tty-session-close! did not run.
             (let ((saved (atomic-box-swap! saved-termios-box #f)))
               (when saved
                 (false-if-exception (gm-tty-leave-raw! raw-fd saved))))
             raw-fd))))
    (if open-err
        (err (errno->kernel-error 'gm-tty-open open-err))
        (let ((raw-res
               (with-managed-fd
                tty-mfd
                (lambda () (- GM_EBADF))
                (lambda (fd) (gm-tty-enter-raw! fd)))))
          (if (not (bytevector? raw-res))
              (begin
                (managed-fd-close! tty-mfd 'open-tty-rollback)
                (err (errno->kernel-error 'gm-tty-enter-raw! raw-res)))
              (begin
                (atomic-box-set! saved-termios-box raw-res)
                (let ((hup-mux #f)
                      (dirty-sig #f)
                      (esc-timer #f)
                      (blink-timer #f)
                      (sigwinch-watcher #f)
                      (hs #f)
                      (sess #f)
                      (started? #f)
                      (sess-box (make-atomic-box #f)))
                  (define (rollback-startup!)
                    (unless started?
                      (if sess
                          (tty-session-close! sess)
                          (begin
                            (let ((saved (atomic-box-swap! saved-termios-box #f)))
                              (when saved
                                (false-if-exception
                                 (with-managed-fd
                                  tty-mfd
                                  (lambda () #f)
                                  (lambda (fd) (gm-tty-leave-raw! fd saved))))))
                            (when hup-mux (false-if-exception (close-fd-multiplexer! hup-mux)))
                            (when esc-timer (false-if-exception (close-timer! esc-timer)))
                            (when blink-timer (false-if-exception (close-timer! blink-timer)))
                            (when sigwinch-watcher
                              (false-if-exception (close-signal-watcher! sigwinch-watcher)))
                            (when dirty-sig (false-if-exception (close-event-signal! dirty-sig)))
                            (false-if-exception (managed-fd-close! tty-mfd 'tty-startup-rollback))
                            (when hs (false-if-exception (headless-dispose! hs)))))))
                  (call-with-eval-cleanup
                    rollback-startup!
                    (lambda ()
                      (let* ((ws (with-managed-fd
                                  tty-mfd
                                  (lambda () #f)
                                  (lambda (fd) (gm-tty-winsize fd))))
                             (init-h (if (and (vector? ws) (> (vector-ref ws 0) 0))
                                         (min %max-constraint-dim (vector-ref ws 0))
                                         fallback-height))
                             (init-w (if (and (vector? ws) (> (vector-ref ws 1) 0))
                                         (min %max-constraint-dim (vector-ref ws 1))
                                         fallback-width)))
                        (result-and-then
                         (make-fd-multiplexer 4)
                         (lambda (mux)
                           (set! hup-mux mux)
                           (result-and-then
                            (with-managed-fd
                             tty-mfd
                             (lambda () (err (errno->kernel-error 'mux-add GM_EBADF)))
                             (lambda (fd) (mux-add! hup-mux fd GM_EPOLLIN)))
                            (lambda (_)
                              (result-and-then
                               (make-event-signal 0)
                               (lambda (dsig)
                                 (set! dirty-sig dsig)
                                 (result-and-then
                                  (make-monotonic-timer)
                                  (lambda (et)
                                    (set! esc-timer et)
                                    (result-and-then
                                     (if (> cursor-blink-ms 0)
                                         (make-monotonic-timer)
                                         (ok #f))
                                     (lambda (bt)
                                       (set! blink-timer bt)
                                       (result-and-then
                                        (if eff-sigwinch?
                                            (make-signal-watcher (list GM_SIGWINCH))
                                            (ok #f))
                                        (lambda (sw)
                                          (set! sigwinch-watcher sw)
                                          (set! hs
                                                (make-headless-session
                                                 content-thunk
                                                 #:width init-w
                                                 #:height init-h
                                                 #:color-mode eff-color-mode
                                                 #:sync-output? sync-output?
                                                 #:theme theme
                                                 #:tab-focus-navigation? tab-focus-navigation?
                                                 #:on-event on-event
                                                 #:on-dirty!
                                                 (lambda (_ph)
                                                   (let ((s (atomic-box-ref sess-box)))
                                                     (when s (tty-session-wake! s))))))
                                          (set! sess
                                                (%make-tty-session
                                                 hs
                                                 tty-mfd
                                                 saved-termios-box
                                                 hup-mux
                                                 dirty-sig
                                                 (make-atomic-box #f)
                                                 esc-timer
                                                 (make-atomic-box #f)
                                                 escape-timeout-ms
                                                 blink-timer
                                                 cursor-blink-ms
                                                 on-cursor-blink
                                                 (make-atomic-box #t)
                                                 sigwinch-watcher
                                                 on-resize
                                                 (make-atomic-box #f)
                                                 (make-condition)
                                                 (make-atomic-box #f)
                                                 (make-atomic-box #f)
                                                 (make-condition)
                                                 (make-atomic-box #t)
                                                 (make-atomic-box #f)
                                                 0 0 0 0 0 0))
                                          (atomic-box-set! sess-box sess)
                                          ;; Enter alt-screen + optional DECRPM Mode 2026 probe + Frame 1.
                                          (result-and-then
                                           (tty-write-bv! sess (ansi-enter-session-bytes))
                                           (lambda (_e1)
                                             (result-and-then
                                              (if query-decrpm-2026?
                                                  (tty-write-bv! sess %decrqm-2026-bv)
                                                  (ok 0))
                                              (lambda (_e2)
                                                (atomic-box-set! (ts-frame-pending-box sess) #t)
                                                (when (and blink-timer (> cursor-blink-ms 0))
                                                  (timer-arm-ms! blink-timer
                                                                 cursor-blink-ms
                                                                 cursor-blink-ms))
                                                (atomic-box-set! (ts-running-box sess) #t)
                                                (set! started? #t)
                                                (spawn-fiber
                                                 (lambda ()
                                                   (with-fluid*
                                                    %current-tty-session-fluid
                                                    sess
                                                    (lambda ()
                                                      (call-with-eval-cleanup
                                                        (lambda ()
                                                          (atomic-box-set! (ts-running-box sess) #f)
                                                          (tty-session-close! sess)
                                                          (signal-condition! (ts-stopped-cond sess)))
                                                        (lambda ()
                                                          (with-exception-handler
                                                            (lambda (ex)
                                                              (atomic-box-set! (ts-error-box sess) ex)
                                                              #f)
                                                            (lambda ()
                                                              ;; Flush Frame 1 cooperatively on the reactor Fiber so
                                                              ;; large 200x60 initial frames honor EAGAIN backpressure (INV-TTY1).
                                                              (let ((f1 (tty-flush-dirty-frame! sess)))
                                                                (if (err? f1)
                                                                    (atomic-box-set! (ts-error-box sess) (err-error f1))
                                                                    (run-tty-reactor-loop! sess))))
                                                            #:unwind? #t)))))))
                                                (ok sess)))))))))))))))))))))))))))

(define (call-with-tty-session proc content-thunk . kwargs)
  (unless (procedure? proc)
    (raise-assertion-error 'call-with-tty-session
                           (format #f "expected procedure proc, got ~s" proc)))
  (result-match (apply start-tty-session content-thunk kwargs)
    ((err e) (err e))
    ((ok sess)
     (call-with-eval-cleanup
       (lambda () (tty-session-stop! sess))
       (lambda () (proc sess))))))

(define (run-tty-session! content-thunk . kwargs)
  (apply call-with-tty-session
         (lambda (sess)
           (ok (tty-session-wait sess)))
         content-thunk
         kwargs))
