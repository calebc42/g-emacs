;;; guixmacs --- Self-Hosting Interactive Terminal Workbench (-nw) (M2E)
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Couples M0 <io-pool>/<signal-watcher>, M0.5 <live-image>/<repl-server>/
;;; (guixmacs inspect), M1 <buffer>/<display-map>/Tree-sitter, and M2B/M2C/M2D
;;; Compose + EditorSurface + <tty-session> into a launchable interactive
;;; terminal editor (`guixmacs -nw [--listen | --socket PATH] [FILE...]`).
;;;
;;; Hard invariants:
;;;   - INV-B5: Zero eager (fibers ...), (system repl ...), or (guixmacs repl) imports
;;;   - INV-F1: Zero dynamic-wind barriers (call-with-eval-cleanup / #:unwind? #t)
;;;   - 3-Phase Isolation:
;;;       * Cursor motion -> +0 recompose, +0 layout, +1 draw
;;;       * Typing        -> +0 recompose, +1 layout, +1 draw
;;;       * Clean idle    -> 0 B allocated (compiled core.go)
;;;   - Hot-reload safe: define-hot-record-type & define-once singletons

(define-module (guixmacs app tty)
  #:use-module ((srfi srfi-1) #:select (any every filter find remove take drop last))
  #:use-module (rnrs bytevectors)
  #:use-module ((rnrs io ports) #:select (put-bytevector))
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module ((guixmacs kernel raw)
                #:select (GM_SIGINT
                          GM_SIGTERM
                          GM_SIGHUP
                          GM_ENOENT
                          gm-unicode-char-width))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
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
  #:use-module (guixmacs tty input)
  #:use-module (guixmacs ui modifier)
  #:use-module (guixmacs ui layout)
  #:use-module (guixmacs ui foundation)
  #:use-module (guixmacs ui editor-surface)
  #:use-module (guixmacs applier headless)
  #:use-module (guixmacs applier tty)
  #:use-module (guixmacs kernel reactor)
  #:use-module (guixmacs kernel pool)
  #:use-module (guixmacs image)
  #:use-module (guixmacs inspect)
  #:use-module (guixmacs wire)
  #:use-module (guixmacs rpc)
  ;; INV-B5: strictly lazy autoloads.
  #:autoload (ice-9 ftw) (scandir)
  #:autoload (guixmacs repl) (default-repl-socket-path
                              make-builtin-rpc-registry
                              start-repl-server
                              stop-repl-server!
                              repl-server-socket-path
                              repl-server-stopped-operation)
  #:autoload (fibers) (run-fibers spawn-fiber)
  #:autoload (fibers scheduler) (current-scheduler)
  #:autoload (fibers conditions) (make-condition signal-condition! wait-operation)
  #:autoload (fibers operations) (choice-operation wrap-operation perform-operation)
  #:export (;; CLI parsing & runner
            <tty-cli-config>
            tty-cli-config?
            tty-cli-config-socket-path
            tty-cli-config-listen?
            tty-cli-config-theme
            tty-cli-config-eval-exprs
            tty-cli-config-file-specs
            parse-tty-cli-args
            run-tty-workbench
            ;; Workbench records & programmatic / self-hosting API
            %current-workbench-box
            current-workbench
            <buffer-entry>
            buffer-entry?
            buffer-entry-buffer
            buffer-entry-path
            buffer-entry-language-name
            buffer-entry-modified?
            <pane-leaf>
            pane-leaf?
            pane-leaf-id
            pane-leaf-focus-id
            pane-leaf-entry
            pane-leaf-view
            <pane-split>
            pane-split?
            pane-split-orientation
            pane-split-ratio
            pane-split-first
            pane-split-second
            <tty-workbench>
            tty-workbench?
            make-tty-workbench
            workbench-dispose!
            workbench-image
            workbench-pool
            workbench-session
            workbench-headless
            workbench-server
            workbench-socket-path
            workbench-buffers
            workbench-pane-tree
            workbench-panes
            workbench-active-pane
            workbench-current-entry
            workbench-current-buffer
            workbench-current-view
            workbench-echo-text
            workbench-message!
            workbench-help-open?
            workbench-set-help-open?!
            workbench-minibuffer-active?
            workbench-minibuffer-prompt
            workbench-minibuffer-input
            workbench-open-file!
            workbench-save-buffer!
            workbench-save-some-buffers!
            workbench-switch-buffer!
            workbench-kill-buffer!
            workbench-split!
            workbench-other-window!
            workbench-focus-pane!
            workbench-delete-window!
            workbench-delete-other-windows!
            workbench-theme
            workbench-set-theme!
            workbench-toggle-theme!
            workbench-eval-string!
            workbench-eval-last-sexp!
            workbench-eval-buffer!
            workbench-clear-inline-results!
            workbench-register-command!
            workbench-commands
            workbench-execute-command!
            workbench-screen-lines
            workbench-status-alist
            register-workbench-rpc-handlers!
            WorkbenchRoot
            workbench-handle-event!))

;;; ============================================================================
;;; 1. Constants, Singletons & Hot Records
;;; ============================================================================

(define-once %current-workbench-box (make-atomic-box #f))
(define-once %loaded-ts-langs-ht (make-hash-table 8))
(define-once %describer-registered-box (make-atomic-box #f))

(define %max-kill-ring 32)
(define %max-history 64)
(define %max-inline-sync-parse-bytes 262144)

(define %scratch-welcome-text
  (string-append
   ";;; Welcome to guixmacs -nw (Milestone 2: Compose + Mosaic TTY)\n"
   ";;;\n"
   ";;; Quick Keys:\n"
   ";;;   C-x C-f  Find file          C-x C-s  Save buffer\n"
   ";;;   C-x b    Switch buffer      C-x k    Kill buffer\n"
   ";;;   C-x 3    Split right        C-x 2    Split below\n"
   ";;;   C-x o    Other window       C-x 0/1  Close / Keep window\n"
   ";;;   M-:      Eval Scheme        C-x C-e  Eval sexp before point\n"
   ";;;   C-x e    Inline eval block  M-x      Command palette (Tab completes)\n"
   ";;;   C-s      I-search           C-/      Undo (M-/ Redo)\n"
   ";;;   F1       Toggle Help        C-x C-c  Quit guixmacs\n"
   "\n"
   "(+ 20 22)"))

(define (current-workbench)
  (atomic-box-ref %current-workbench-box))

(define-hot-record-type <tty-cli-config>
  (%make-tty-cli-config socket-path listen? theme eval-exprs file-specs)
  tty-cli-config?
  (socket-path tty-cli-config-socket-path)
  (listen?     tty-cli-config-listen?)
  (theme       tty-cli-config-theme)
  (eval-exprs  tty-cli-config-eval-exprs)
  (file-specs  tty-cli-config-file-specs))

(define-hot-record-type <buffer-entry>
  (%make-buffer-entry buffer path-box lang-sym readonly? saved-ver-state status-epoch-state)
  buffer-entry?
  (buffer             buffer-entry-buffer)
  (path-box           be-path-box)
  (lang-sym           be-lang-sym           set-be-lang-sym!)
  (readonly?          be-readonly?          set-be-readonly?!)
  (saved-ver-state    be-saved-ver-state)
  (status-epoch-state be-status-epoch-state))

(define (buffer-entry-path entry)
  (atomic-box-ref (be-path-box entry)))

(define (set-buffer-entry-path! entry path)
  (atomic-box-set! (be-path-box entry) path))

(define (buffer-entry-language-name entry)
  (or (be-lang-sym entry) 'text))

(define (buffer-entry-modified? entry)
  (let ((path (buffer-entry-path entry)))
    (and path
         (let ((saved (without-read-observation
                       (lambda () (state-peek (be-saved-ver-state entry))))))
           (and saved
                (not (= (buffer-version (buffer-entry-buffer entry)) saved)))))))

(define-hot-record-type <pane-leaf>
  (%make-pane-leaf id focus-id entry-state view-state views-ht draw-epoch-state bounds-vec)
  pane-leaf?
  (id               pane-leaf-id)
  (focus-id         pane-leaf-focus-id)
  (entry-state      pane-leaf-entry-state)
  (view-state       pane-leaf-view-state)
  (views-ht         pane-leaf-views-ht)
  (draw-epoch-state pane-leaf-draw-epoch-state)
  (bounds-vec       pane-leaf-bounds-vec))

(define (pane-leaf-entry leaf)
  (without-read-observation (lambda () (state-peek (pane-leaf-entry-state leaf)))))

(define (pane-leaf-view leaf)
  (without-read-observation (lambda () (state-peek (pane-leaf-view-state leaf)))))

(define-hot-record-type <pane-split>
  (%make-pane-split id orientation ratio first second)
  pane-split?
  (id          pane-split-id)
  (orientation pane-split-orientation)
  (ratio       pane-split-ratio set-pane-split-ratio!)
  (first       pane-split-first set-pane-split-first!)
  (second      pane-split-second set-pane-split-second!))

(define-hot-record-type <minibuffer-session>
  (%make-minibuffer-session kind prompt text cursor-idx history-vec history-idx
                            completions comp-idx origin-pane origin-pt origin-scroll
                            on-submit on-change on-cancel)
  minibuffer-session?
  (kind          mb-kind)
  (prompt        mb-prompt)
  (text          mb-text          set-mb-text!)
  (cursor-idx    mb-cursor-idx    set-mb-cursor-idx!)
  (history-vec   mb-history-vec)
  (history-idx   mb-history-idx   set-mb-history-idx!)
  (completions   mb-completions   set-mb-completions!)
  (comp-idx      mb-comp-idx      set-mb-comp-idx!)
  (origin-pane   mb-origin-pane)
  (origin-pt     mb-origin-pt)
  (origin-scroll mb-origin-scroll)
  (on-submit     mb-on-submit)
  (on-change     mb-on-change)
  (on-cancel     mb-on-cancel))

(define-hot-record-type <tty-workbench>
  (%make-tty-workbench image pool tty-sess-box headless-box server-box
                       buffers-box scratch-entry messages-entry
                       pane-tree-state active-pane-state next-pane-id-box
                       prefix-key-box echo-state echo-kind-state
                       minibuf-active-state minibuf-draw-state
                       help-open-state theme-box kill-ring-box
                       commands-ht history-ht active-eval-box
                       quit-requested-box disposed-box)
  tty-workbench?
  (image                workbench-image)
  (pool                 workbench-pool)
  (tty-sess-box         wb-tty-sess-box)
  (headless-box         wb-headless-box)
  (server-box           wb-server-box)
  (buffers-box          wb-buffers-box)
  (scratch-entry        wb-scratch-entry)
  (messages-entry       wb-messages-entry)
  (pane-tree-state      wb-pane-tree-state)
  (active-pane-state    wb-active-pane-state)
  (next-pane-id-box     wb-next-pane-id-box)
  (prefix-key-box       wb-prefix-key-box)
  (echo-state           wb-echo-state)
  (echo-kind-state      wb-echo-kind-state)
  (minibuf-active-state wb-minibuf-active-state)
  (minibuf-draw-state   wb-minibuf-draw-state)
  (help-open-state      wb-help-open-state)
  (theme-box            wb-theme-box)
  (kill-ring-box        wb-kill-ring-box)
  (commands-ht          wb-commands-ht)
  (history-ht           wb-history-ht)
  (active-eval-box      wb-active-eval-box)
  (quit-requested-box   wb-quit-requested-box)
  (disposed-box         wb-disposed-box))

(define-hot-record-type <modeline-node-state>
  (%make-modeline-node-state theme rev draw-fn)
  modeline-node-state?
  (theme   mns-theme   set-mns-theme!)
  (rev     mns-rev     set-mns-rev!)
  (draw-fn mns-draw-fn set-mns-draw-fn!))

(define-hot-record-type <bar-node-state>
  (%make-bar-node-state theme rev draw-fn)
  bar-node-state?
  (theme   bns-theme   set-bns-theme!)
  (rev     bns-rev     set-bns-rev!)
  (draw-fn bns-draw-fn set-bns-draw-fn!))

;;; ============================================================================
;;; 2. CLI Argument Parser
;;; ============================================================================

(define (parse-pos-spec str)
  "Parse `+LINE' or `+LINE:COL' into `(line . col-or-#f)' or `#f' if malformed."
  (let* ((body (substring str 1 (string-length str)))
         (colon (string-index body #\:)))
    (if (string-null? body)
        #f
        (if (not colon)
            (let ((ln (string->number body 10)))
              (and (integer? ln) (exact? ln) (>= ln 1) (cons ln #f)))
            (let ((ls (substring body 0 colon))
                  (cs (substring body (+ colon 1) (string-length body))))
              (if (or (string-null? ls) (string-null? cs))
                  #f
                  (let ((ln (string->number ls 10))
                        (cl (string->number cs 10)))
                    (and (integer? ln) (exact? ln) (>= ln 1)
                         (integer? cl) (exact? cl) (>= cl 1)
                         (cons ln cl)))))))))

(define (parse-theme-name str)
  (cond
   ((string=? str "dark") 'dark)
   ((string=? str "light") 'light)
   (else #f)))

(define (resolve-theme-obj spec)
  (cond
   ((ui-theme? spec) spec)
   ((eq? spec 'light) %light-theme)
   (else %dark-theme)))

(define (parse-tty-cli-args args)
  "Parse `-nw' / `--no-window-system' CLI arguments into `(ok <tty-cli-config>)'
or `(err message-string)'."
  (let loop ((xs args)
             (saw-nw? #f)
             (listen? #f)
             (sock #f)
             (theme 'dark)
             (evals-rev '())
             (files-rev '())
             (pending-pos #f)
             (after-dd? #f))
    (cond
     ((null? xs)
      (cond
       ((not saw-nw?)
        (err "missing -nw or --no-window-system flag"))
       (pending-pos
        (err "line/column specifier (+LINE[:COL]) must be followed by a file path"))
       (else
        (ok (%make-tty-cli-config sock listen? theme (reverse evals-rev) (reverse files-rev))))))
     (after-dd?
      (let ((a (car xs)))
        (if (not (nul-free-string? a))
            (err "file path contains NUL byte")
            (if (string-null? a)
                (err "file path must not be empty")
                (loop (cdr xs) saw-nw? listen? sock theme evals-rev
                      (cons (list a (and pending-pos (car pending-pos))
                                  (and pending-pos (cdr pending-pos)))
                            files-rev)
                      #f #t)))))
     (else
      (let ((a (car xs)))
        (cond
         ((or (string=? a "-nw") (string=? a "--no-window-system"))
          (loop (cdr xs) #t listen? sock theme evals-rev files-rev pending-pos #f))
         ((string=? a "--")
          (loop (cdr xs) saw-nw? listen? sock theme evals-rev files-rev pending-pos #t))
         ((string=? a "--listen")
          (loop (cdr xs) saw-nw? #t sock theme evals-rev files-rev pending-pos #f))
         ((string=? a "--socket")
          (cond
           (sock (err "duplicate --socket option"))
           ((or (null? (cdr xs)) (string-null? (cadr xs)) (not (nul-free-string? (cadr xs))))
            (err "--socket requires a non-empty NUL-free path"))
           (else
            (loop (cddr xs) saw-nw? #t (cadr xs) theme evals-rev files-rev pending-pos #f))))
         ((and (>= (string-length a) 9) (string=? (substring a 0 9) "--socket="))
          (let ((v (substring a 9)))
            (cond
             (sock (err "duplicate --socket option"))
             ((or (string-null? v) (not (nul-free-string? v)))
              (err "--socket= requires a non-empty NUL-free path"))
             (else
              (loop (cdr xs) saw-nw? #t v theme evals-rev files-rev pending-pos #f)))))
         ((string=? a "--theme")
          (if (null? (cdr xs))
              (err "--theme requires 'dark' or 'light'")
              (let ((th (parse-theme-name (cadr xs))))
                (if th
                    (loop (cddr xs) saw-nw? listen? sock th evals-rev files-rev pending-pos #f)
                    (err (format #f "unknown theme ~s (expected 'dark' or 'light')" (cadr xs)))))))
         ((and (>= (string-length a) 8) (string=? (substring a 0 8) "--theme="))
          (let* ((v (substring a 8))
                 (th (parse-theme-name v)))
            (if th
                (loop (cdr xs) saw-nw? listen? sock th evals-rev files-rev pending-pos #f)
                (err (format #f "unknown theme ~s (expected 'dark' or 'light')" v)))))
         ((string=? a "--eval")
          (if (null? (cdr xs))
              (err "--eval requires a Scheme expression string")
              (loop (cddr xs) saw-nw? listen? sock theme
                    (cons (cadr xs) evals-rev) files-rev pending-pos #f)))
         ((and (>= (string-length a) 7) (string=? (substring a 0 7) "--eval="))
          (loop (cdr xs) saw-nw? listen? sock theme
                (cons (substring a 7) evals-rev) files-rev pending-pos #f))
         ((and (> (string-length a) 1) (char=? (string-ref a 0) #\+))
          (let ((ps (parse-pos-spec a)))
            (if ps
                (loop (cdr xs) saw-nw? listen? sock theme evals-rev files-rev ps #f)
                (err (format #f "malformed +LINE[:COL] specifier: ~s" a)))))
         ((and (> (string-length a) 0) (char=? (string-ref a 0) #\-))
          (err (format #f "unrecognized option for -nw mode: ~s" a)))
         ((string-null? a)
          (err "file path must not be empty"))
         ((not (nul-free-string? a))
          (err "file path contains NUL byte"))
         (else
          (loop (cdr xs) saw-nw? listen? sock theme evals-rev
                (cons (list a (and pending-pos (car pending-pos))
                            (and pending-pos (cdr pending-pos)))
                      files-rev)
                #f #f))))))))

;;; ============================================================================
;;; 3. Helpers: Paths, Languages, Display Width & S-Exp Extraction
;;; ============================================================================

(define (infer-lang-sym path)
  (cond
   ((not path) #f)
   ((symbol? path) path)
   ((string? path)
    (let* ((base (basename path))
           (dot (string-rindex base #\.)))
      (if (not dot)
          #f
          (let ((ext (string-map ascii-downcase (substring base dot (string-length base)))))
            (cond
             ((member ext '(".scm" ".sld" ".ss" ".guix" ".el")) 'scheme)
             ((member ext '(".c" ".h")) 'c)
             (else #f))))))
   (else #f)))

(define (resolve-ts-language lang-sym)
  (if (not (memq lang-sym '(scheme c)))
      #f
      (let ((cached (hashq-ref %loaded-ts-langs-ht lang-sym 'miss)))
        (if (not (eq? cached 'miss))
            cached
            (let ((res (false-if-exception (ts-load-language lang-sym))))
              (if (and res (ok? res))
                  (let ((lang (ok-value res)))
                    (hashq-set! %loaded-ts-langs-ht lang-sym lang)
                    lang)
                  (begin
                    (hashq-set! %loaded-ts-langs-ht lang-sym #f)
                    #f)))))))

(define (normalize-file-path path)
  (cond
   ((not (and (string? path) (not (string-null? path)))) #f)
   ((false-if-exception (canonicalize-path path))
    => (lambda (cp) cp))
   ((char=? (string-ref path 0) #\/) path)
   (else
    (let ((cwd (false-if-exception (getcwd))))
      (if cwd
          (if (string-suffix? "/" cwd)
              (string-append cwd path)
              (string-append cwd "/" path))
          path)))))

(define (str-trim-both s)
  (let* ((n (string-length s))
         (lo (let lp ((i 0))
               (if (and (< i n) (char-whitespace? (string-ref s i)))
                   (lp (+ i 1))
                   i)))
         (hi (let lp ((j n))
               (if (and (> j lo) (char-whitespace? (string-ref s (- j 1))))
                   (lp (- j 1))
                   j))))
    (if (and (= lo 0) (= hi n)) s (substring s lo hi))))

(define (str-contains haystack needle)
  (let ((hlen (string-length haystack))
        (nlen (string-length needle)))
    (cond
     ((= nlen 0) 0)
     ((> nlen hlen) #f)
     (else
      (let ((limit (- hlen nlen))
            (c0 (string-ref needle 0)))
        (let lp ((i 0))
          (cond
           ((> i limit) #f)
           ((and (char=? (string-ref haystack i) c0)
                 (let mlp ((j 1))
                   (cond
                    ((>= j nlen) #t)
                    ((char=? (string-ref haystack (+ i j)) (string-ref needle j))
                     (mlp (+ j 1)))
                    (else #f))))
            i)
           (else (lp (+ i 1))))))))))

(define (safe-dir? path)
  (let ((st (false-if-exception (stat path))))
    (and st (eq? (stat:type st) 'directory))))

(define (safe-str-width str)
  (let ((n (string-length str)))
    (let lp ((i 0) (w 0))
      (if (>= i n)
          w
          (let* ((ch (string-ref str i))
                 (cp (char->integer ch))
                 (cw (cond
                      ((and (>= cp 32) (< cp 127)) 1)
                      (else (max 0 (gm-unicode-char-width ch))))))
            (lp (+ i 1) (+ w cw)))))))

(define (single-line-excerpt str max-chars)
  (let* ((nl (or (string-index str #\newline) (string-length str)))
         (s (substring str 0 nl)))
    (truncate-string s max-chars)))

(define (string-insert-at str char-idx ins)
  (let* ((n (string-length str))
         (i (max 0 (min n char-idx))))
    (string-append (substring str 0 i) ins (substring str i n))))

(define (string-delete-range str start end)
  (let* ((n (string-length str))
         (s (max 0 (min n start)))
         (e (max s (min n end))))
    (string-append (substring str 0 s) (substring str e n))))

(define (string-ci-prefix? prefix str)
  (let ((plen (string-length prefix))
        (slen (string-length str)))
    (and (<= plen slen)
         (ascii-ci=? prefix (substring str 0 plen)))))

(define (longest-common-prefix strs)
  (cond
   ((null? strs) "")
   ((null? (cdr strs)) (car strs))
   (else
    (let* ((first (car strs))
           (flen (string-length first)))
      (let lp ((i 0))
        (if (or (>= i flen)
                (not (every (lambda (s)
                              (and (< i (string-length s))
                                   (char=? (string-ref first i) (string-ref s i))))
                            (cdr strs))))
            (substring first 0 i)
            (lp (+ i 1))))))))

(define (next-atomic-int! box)
  (let lp ()
    (let* ((cur (atomic-box-ref box))
           (nxt (+ cur 1)))
      (if (eq? (atomic-box-compare-and-swap! box cur nxt) cur)
          nxt
          (lp)))))

(define (atom-delim-byte? b)
  (or (<= b 32)
      (= b 40) (= b 41)   ; ( )
      (= b 91) (= b 93)   ; [ ]
      (= b 123) (= b 125) ; { }
      (= b 34) (= b 59)   ; " ;
      (= b 39) (= b 96)   ; ' `
      (= b 44)))          ; ,

(define (skip-backward-ws-and-comments rope pos)
  "Skip whitespace and `;...' line comments immediately preceding POS."
  (let lp ((p pos))
    (if (<= p 0)
        0
        (let ((b (rope-byte-ref rope (- p 1))))
          (cond
           ((or (= b 32) (= b 9) (= b 10) (= b 13))
            (lp (- p 1)))
           (else
            ;; Check whether offset p-1 sits inside a `;` comment on its line.
            (let* ((row (call-with-values (lambda () (rope-byte->point rope (- p 1)))
                          (lambda (r _c) r)))
                   (ls (call-with-values (lambda () (rope-line-byte-range rope row))
                         (lambda (s _e) s)))
                   (str (rope-slice->string rope ls p))
                   (semi (find-unquoted-semicolon str)))
              (if semi
                  (lp (+ ls semi))
                  p))))))))

(define (find-unquoted-semicolon s)
  (let ((n (string-length s)))
    (let lp ((i 0) (in-str? #f) (esc? #f))
      (cond
       ((>= i n) #f)
       (esc? (lp (+ i 1) in-str? #f))
       (in-str?
        (let ((ch (string-ref s i)))
          (cond
           ((char=? ch #\\) (lp (+ i 1) #t #t))
           ((char=? ch #\") (lp (+ i 1) #f #f))
           (else (lp (+ i 1) #t #f)))))
       (else
        (let ((ch (string-ref s i)))
          (cond
           ((char=? ch #\") (lp (+ i 1) #t #f))
           ((char=? ch #\;) i)
           (else (lp (+ i 1) #f #f)))))))))

(define (consume-leading-quotes rope start)
  "Walk backwards over Scheme quote/quasiquote/unquote/syntax prefixes."
  (let lp ((p start))
    (if (<= p 0)
        0
        (let ((b (rope-byte-ref rope (- p 1))))
          (cond
           ((or (= b 39) (= b 96) (= b 44)) ; ' ` ,
            (if (and (>= p 2) (= (rope-byte-ref rope (- p 2)) 35)) ; #' #` #,
                (lp (- p 2))
                (lp (- p 1))))
           ((and (= b 64) (>= p 2) (= (rope-byte-ref rope (- p 2)) 44)) ; ,@ #,@
            (if (and (>= p 3) (= (rope-byte-ref rope (- p 3)) 35))
                (lp (- p 3))
                (lp (- p 2))))
           ((and (= b 35) (or (<= p 1) (atom-delim-byte? (rope-byte-ref rope (- p 2)))))
            (- p 1))
           (else p))))))

(define (scan-backward-string-start rope close-pos)
  "Given CLOSE-POS right after closing quote `\"', return opening quote byte offset or #f."
  (let lp ((p (- close-pos 2)))
    (if (< p 0)
        #f
        (let ((b (rope-byte-ref rope p)))
          (if (= b 34)
              ;; Count consecutive preceding backslashes to detect escaped quotes.
              (let bslp ((bp (- p 1)) (bs 0))
                (if (and (>= bp 0) (= (rope-byte-ref rope bp) 92))
                    (bslp (- bp 1) (+ bs 1))
                    (if (even? bs)
                        p
                        (lp (- p 1)))))
              (lp (- p 1)))))))

(define (scan-backward-list-start rope end-pos)
  "Scan backwards from END-POS (just past closing `)' or `]') using a bounded
forward token scan from a line-anchored window for accuracy across strings/comments."
  ;; Walk backwards line-by-line tracking paren depth with string & comment awareness.
  (let* ((end-row (call-with-values (lambda () (rope-byte->point rope (max 0 (- end-pos 1))))
                    (lambda (r _c) r))))
    (let lp ((start-row (max 0 (- end-row 256))))
      (let* ((win-start (call-with-values (lambda () (rope-line-byte-range rope start-row))
                          (lambda (s _e) s)))
             (text (rope-slice->string rope win-start end-pos))
             (hit (match-closing-delim-in-window text)))
        (cond
         (hit (+ win-start hit))
         ((= start-row 0) #f)
         (else (lp (max 0 (- start-row 1024)))))))))

(define (match-closing-delim-in-window text)
  "Scan TEXT forward tracking paren/bracket stack; return index of opener matching
the final char of TEXT, or #f."
  (let ((n (string-length text)))
    (let lp ((i 0) (stack '()) (in-str? #f) (esc? #f) (in-comment? #f) (in-char? #f))
      (if (>= i n)
          #f
          (let ((ch (string-ref text i)))
            (cond
             (in-comment?
              (lp (+ i 1) stack #f #f (not (char=? ch #\newline)) #f))
             (in-char?
              (lp (+ i 1) stack #f #f #f
                  (and (not (or (char-whitespace? ch)
                                (memv ch '(#\( #\) #\[ #\] #\" #\;)))))))
             (esc?
              (lp (+ i 1) stack in-str? #f #f #f))
             (in-str?
              (cond
               ((char=? ch #\\) (lp (+ i 1) stack #t #t #f #f))
               ((char=? ch #\") (lp (+ i 1) stack #f #f #f #f))
               (else (lp (+ i 1) stack #t #f #f #f))))
             (else
              (cond
               ((char=? ch #\;) (lp (+ i 1) stack #f #f #t #f))
               ((char=? ch #\") (lp (+ i 1) stack #t #f #f #f))
               ((and (char=? ch #\#)
                     (< (+ i 1) n)
                     (char=? (string-ref text (+ i 1)) #\\))
                ;; Skip `#\' plus at least the escaped character (even `#\)' / `#\"').
                (lp (min n (+ i 3)) stack #f #f #f
                    (and (< (+ i 2) n)
                         (let ((c2 (string-ref text (+ i 2))))
                           (char-alphabetic? c2)))))
               ((or (char=? ch #\() (char=? ch #\[))
                (lp (+ i 1) (cons i stack) #f #f #f #f))
               ((or (char=? ch #\)) (char=? ch #\]))
                (let ((opener (and (pair? stack) (car stack)))
                      (rest (if (pair? stack) (cdr stack) '())))
                  (if (= i (- n 1))
                      opener
                      (lp (+ i 1) rest #f #f #f #f))))
               (else
                (lp (+ i 1) stack #f #f #f #f))))))))))

(define (extract-sexp-before-point buf pt-byte)
  "Return `(values start-byte end-byte code-string line0)' for the S-expression
immediately preceding PT-BYTE in BUF, or `(values #f #f #f 0)' if none."
  (let* ((bsnap (buffer-snapshot buf))
         (rope (buffer-snapshot-rope bsnap))
         (end-p (skip-backward-ws-and-comments rope pt-byte)))
    (if (<= end-p 0)
        (values #f #f #f 0)
        (let* ((last-b (rope-byte-ref rope (- end-p 1)))
               (raw-start
                (cond
                 ((or (= last-b 41) (= last-b 93)) ; ) or ]
                  (scan-backward-list-start rope end-p))
                 ((= last-b 34) ; "
                  (scan-backward-string-start rope end-p))
                 (else
                  ;; Atom or `#\...' char literal.
                  (let lp ((p (- end-p 1)))
                    (if (<= p 0)
                        0
                        (let ((pb (rope-byte-ref rope (- p 1))))
                          (if (and (atom-delim-byte? pb)
                                   ;; Keep `#\)' / `#\;' / `#\"' intact.
                                   (not (and (>= p 2)
                                             (= (rope-byte-ref rope (- p 2)) 92)
                                             (>= p 3)
                                             (= (rope-byte-ref rope (- p 3)) 35))))
                              p
                              (lp (- p 1))))))))))
          (if (not raw-start)
              (values #f #f #f 0)
              (let* ((start-p (consume-leading-quotes rope raw-start))
                     (line0 (call-with-values (lambda () (rope-byte->point rope start-p))
                              (lambda (r _c) r))))
                (values start-p end-p (rope-slice->string rope start-p end-p) line0)))))))

;;; ============================================================================
;;; 4. Workbench Helpers: UI Notification, Echo, Buffers, Panes & Views
;;; ============================================================================

(define (workbench-session wb)
  (atomic-box-ref (wb-tty-sess-box wb)))

(define (workbench-headless wb)
  (or (atomic-box-ref (wb-headless-box wb))
      (let ((ts (workbench-session wb)))
        (and ts (tty-session-headless ts)))))

(define (workbench-server wb)
  (atomic-box-ref (wb-server-box wb)))

(define (workbench-socket-path wb)
  (let ((srv (workbench-server wb)))
    (and srv (repl-server-socket-path srv))))

(define (workbench-theme wb)
  (let ((hs (workbench-headless wb)))
    (if hs
        (headless-theme hs)
        (atomic-box-ref (wb-theme-box wb)))))

(define (workbench-notify-ui! wb)
  (when (snapshot-has-pending-changes? (global-snapshot))
    (snapshot-send-apply-notifications!))
  (let ((ts (workbench-session wb)))
    (when ts
      (tty-session-wake! ts)))
  #t)

(define (workbench-bump-pane-draw! leaf)
  (call-with-mutable-snapshot
   (lambda ()
     (state-set! (pane-leaf-draw-epoch-state leaf)
                 (+ (state-peek (pane-leaf-draw-epoch-state leaf)) 1)))))

(define (workbench-bump-buffer-status! entry)
  (call-with-mutable-snapshot
   (lambda ()
     (state-set! (be-status-epoch-state entry)
                 (+ (state-peek (be-status-epoch-state entry)) 1)))))

(define (workbench-buffers wb)
  (atomic-box-ref (wb-buffers-box wb)))

(define (workbench-pane-tree wb)
  (without-read-observation (lambda () (state-peek (wb-pane-tree-state wb)))))

(define (collect-pane-leaves node)
  (cond
   ((pane-leaf? node) (list node))
   ((pane-split? node)
    (append (collect-pane-leaves (pane-split-first node))
            (collect-pane-leaves (pane-split-second node))))
   (else '())))

(define (workbench-panes wb)
  (collect-pane-leaves (workbench-pane-tree wb)))

(define (workbench-active-pane wb)
  (without-read-observation (lambda () (state-peek (wb-active-pane-state wb)))))

(define (workbench-current-entry wb)
  (pane-leaf-entry (workbench-active-pane wb)))

(define (workbench-current-buffer wb)
  (buffer-entry-buffer (workbench-current-entry wb)))

(define (workbench-current-view wb)
  (pane-leaf-view (workbench-active-pane wb)))

(define (workbench-echo-text wb)
  (without-read-observation (lambda () (state-peek (wb-echo-state wb)))))

(define (workbench-help-open? wb)
  (without-read-observation (lambda () (state-peek (wb-help-open-state wb)))))

(define (workbench-set-help-open?! wb open?)
  (let ((flag (and open? #t)))
    (unless (eq? flag (workbench-help-open? wb))
      (call-with-mutable-snapshot
       (lambda () (state-set! (wb-help-open-state wb) flag)))
      (workbench-notify-ui! wb)))
  #t)

(define (workbench-active-minibuffer wb)
  (without-read-observation (lambda () (state-peek (wb-minibuf-active-state wb)))))

(define (workbench-minibuffer-active? wb)
  (and (workbench-active-minibuffer wb) #t))

(define (workbench-minibuffer-prompt wb)
  (let ((mb (workbench-active-minibuffer wb)))
    (and mb (mb-prompt mb))))

(define (workbench-minibuffer-input wb)
  (let ((mb (workbench-active-minibuffer wb)))
    (and mb (mb-text mb))))

(define (append-message-log! wb msg)
  (let* ((mentry (wb-messages-entry wb))
         (mbuf (buffer-entry-buffer mentry))
         (len (buffer-byte-length mbuf)))
    (when (and mbuf (not (atomic-box-ref (wb-disposed-box wb))))
      (false-if-exception
       (buffer-insert! mbuf len (string-append msg "\n"))))))

(define* (workbench-set-echo! wb msg #:optional (kind 'info) (log? #f))
  (call-with-mutable-snapshot
   (lambda ()
     (state-set! (wb-echo-state wb) msg)
     (state-set! (wb-echo-kind-state wb) kind)))
  (when log?
    (append-message-log! wb msg))
  (workbench-notify-ui! wb)
  msg)

(define (workbench-message! wb fmt . args)
  (let ((msg (apply format #f fmt args)))
    (workbench-set-echo! wb msg 'info #t)))

(define (workbench-error-message! wb fmt . args)
  (let ((msg (apply format #f fmt args)))
    (workbench-set-echo! wb msg 'error #t)))

(define (workbench-notify-buffer-syntax! wb buf)
  (unless (atomic-box-ref (wb-disposed-box wb))
    (for-each
     (lambda (leaf)
       (let ((evs (hashv-ref (pane-leaf-views-ht leaf) (buffer-id buf))))
         (when evs
           (editor-view-notify-syntax! evs))))
     (workbench-panes wb))
    (workbench-notify-ui! wb)))

(define (attach-syntax-to-buffer! wb entry)
  (let* ((buf (buffer-entry-buffer entry))
         (lang-sym (be-lang-sym entry))
         (lang (and lang-sym (resolve-ts-language lang-sym))))
    (when lang
      (buffer-set-language! buf lang)
      (when (<= (buffer-byte-length buf) %max-inline-sync-parse-bytes)
        (false-if-exception (buffer-reparse-now! buf)))
      (when (false-if-exception (current-scheduler))
        (false-if-exception
         (start-buffer-syntax-fiber!
          buf
          #:debounce-ms 15
          #:on-parse (lambda (_ver _tree _changed)
                       (workbench-notify-buffer-syntax! wb buf))))))))

(define (make-buffer-entry wb buf path lang-sym saved-ver)
  (let ((entry (%make-buffer-entry
                buf
                (make-atomic-box path)
                lang-sym
                #f
                (make-state saved-ver)
                (make-state 0))))
    (when lang-sym
      (attach-syntax-to-buffer! wb entry)
      ;; Sync saved-ver after buffer-set-language! bumps buffer-version (INV-BUF4).
      (when saved-ver
        (call-with-mutable-snapshot
         (lambda ()
           (state-set! (be-saved-ver-state entry) (buffer-version buf))))))
    entry))

(define (register-buffer-entry! wb entry)
  (let ((box (wb-buffers-box wb)))
    (let lp ()
      (let ((cur (atomic-box-ref box)))
        (unless (memq entry cur)
          (unless (eq? (atomic-box-compare-and-swap! box cur (append cur (list entry))) cur)
            (lp))))))
  entry)

(define (find-buffer-entry-by-name wb name)
  (find (lambda (e) (string=? (buffer-name (buffer-entry-buffer e)) name))
        (workbench-buffers wb)))

(define (find-buffer-entry-by-path wb path)
  (let ((norm (normalize-file-path path)))
    (and norm
         (find (lambda (e)
                 (let ((p (buffer-entry-path e)))
                   (and p (string=? p norm))))
               (workbench-buffers wb)))))

(define (unique-buffer-name wb base-name)
  (if (not (find-buffer-entry-by-name wb base-name))
      base-name
      (let lp ((k 2))
        (let ((cand (format #f "~a<~a>" base-name k)))
          (if (not (find-buffer-entry-by-name wb cand))
              cand
              (lp (+ k 1)))))))

(define (make-default-view-for-entry entry point-off)
  (make-editor-view-state
   (buffer-entry-buffer entry)
   #:point-offset point-off
   #:gutter-mode 'absolute
   #:wrap-lines? #f
   #:cursor-shape 'block
   #:highlight-cursor-line? #t
   #:highlight-query 'auto))

(define (pane-ensure-view! leaf entry)
  (let* ((buf (buffer-entry-buffer entry))
         (bid (buffer-id buf))
         (ht (pane-leaf-views-ht leaf))
         (existing (hashv-ref ht bid)))
    (if existing
        (begin
          (editor-view-sync! existing)
          existing)
        (let ((evs (make-default-view-for-entry entry 0)))
          (hashv-set! ht bid evs)
          evs))))

(define (make-pane-leaf-for-entry wb entry)
  (let* ((id (next-atomic-int! (wb-next-pane-id-box wb)))
         (fid (string->symbol (format #f "pane-~a" id)))
         (evs (make-default-view-for-entry entry 0))
         (ht (make-hash-table 8)))
    (hashv-set! ht (buffer-id (buffer-entry-buffer entry)) evs)
    (%make-pane-leaf id
                     fid
                     (make-state entry #:policy %referential-equality-policy)
                     (make-state evs #:policy %referential-equality-policy)
                     ht
                     (make-state 0)
                     (vector 0 0 80 23))))

(define (clone-pane-leaf wb src-leaf)
  (let* ((entry (pane-leaf-entry src-leaf))
         (src-evs (pane-leaf-view src-leaf))
         (id (next-atomic-int! (wb-next-pane-id-box wb)))
         (fid (string->symbol (format #f "pane-~a" id)))
         (evs (make-editor-view-state
               (buffer-entry-buffer entry)
               #:point-offset (editor-view-point-offset src-evs)
               #:gutter-mode (editor-view-gutter-mode src-evs)
               #:wrap-lines? (editor-view-wrap-lines? src-evs)
               #:cursor-shape (editor-view-cursor-shape src-evs)
               #:highlight-cursor-line? (editor-view-highlight-cursor-line? src-evs)
               #:highlight-query 'auto))
         (ht (make-hash-table 8)))
    (editor-view-set-scroll! evs
                             (editor-view-scroll-row src-evs)
                             (editor-view-scroll-col src-evs))
    (hashv-set! ht (buffer-id (buffer-entry-buffer entry)) evs)
    (%make-pane-leaf id
                     fid
                     (make-state entry #:policy %referential-equality-policy)
                     (make-state evs #:policy %referential-equality-policy)
                     ht
                     (make-state 0)
                     (vector 0 0 80 23))))

(define (set-pane-entry! leaf entry)
  (let ((evs (pane-ensure-view! leaf entry)))
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! (pane-leaf-entry-state leaf) entry)
       (state-set! (pane-leaf-view-state leaf) evs)))
    evs))

(define (push-kill-ring! wb text)
  (when (and (string? text) (not (string-null? text)))
    (let ((box (wb-kill-ring-box wb)))
      (let lp ()
        (let* ((cur (atomic-box-ref box))
               (next (let ((added (cons text cur)))
                       (if (> (length added) %max-kill-ring)
                           (take added %max-kill-ring)
                           added))))
          (unless (eq? (atomic-box-compare-and-swap! box cur next) cur)
            (lp)))))))

(define (kill-ring-top wb)
  (let ((kr (atomic-box-ref (wb-kill-ring-box wb))))
    (and (pair? kr) (car kr))))

(define (push-history! wb kind str)
  (when (and (string? str) (not (string-null? str)))
    (let* ((ht (wb-history-ht wb))
           (cur (or (hashq-ref ht kind) '()))
           (dedup (if (and (pair? cur) (string=? (car cur) str))
                      cur
                      (let ((added (cons str cur)))
                        (if (> (length added) %max-history)
                            (take added %max-history)
                            added)))))
      (hashq-set! ht kind dedup))))

(define (get-history-vec wb kind)
  (list->vector (or (hashq-ref (wb-history-ht wb) kind) '())))

;;; ============================================================================
;;; 5. Buffer, File, Pane, Theme & Command Operations
;;; ============================================================================

(define (goto-line-col! evs line col)
  (let* ((buf (editor-view-buffer evs))
         (rope (buffer-snapshot-rope (buffer-snapshot buf)))
         (total-lines (max 1 (rope-line-count rope)))
         (row0 (max 0 (min (- total-lines 1) (- line 1))))
         (target (call-with-values (lambda () (rope-line-byte-range rope row0))
                   (lambda (ls le)
                     (if (and col (> col 1))
                         (min le (+ ls (- col 1)))
                         ls)))))
    (editor-view-set-point! evs target)))

(define* (workbench-open-file! wb path #:key (line #f) (col #f) (target-pane #f))
  (let* ((norm (normalize-file-path path))
         (pane (or target-pane (workbench-active-pane wb))))
    (if (not norm)
        (begin
          (workbench-error-message! wb "Invalid file path: ~s" path)
          (err (make-kernel-error 'open-file 22 "invalid file path")))
        (let ((existing (find-buffer-entry-by-path wb norm)))
          (if existing
              (let ((evs (set-pane-entry! pane existing)))
                (when line (goto-line-col! evs line col))
                (workbench-bump-pane-draw! pane)
                (workbench-message! wb "Opened ~a" (buffer-name (buffer-entry-buffer existing)))
                (ok existing))
              (let* ((lang-sym (infer-lang-sym norm))
                     (rres (buffer-read-file norm #:name (unique-buffer-name wb (basename norm)))))
                (cond
                 ((ok? rres)
                  (let* ((buf (ok-value rres))
                         (entry (make-buffer-entry wb buf norm lang-sym (buffer-version buf))))
                    (register-buffer-entry! wb entry)
                    (let ((evs (set-pane-entry! pane entry)))
                      (when line (goto-line-col! evs line col))
                      (workbench-bump-pane-draw! pane)
                      (workbench-message! wb "Loaded ~a (~a bytes)"
                                          (buffer-name buf) (buffer-byte-length buf))
                      (ok entry))))
                 ((= (kernel-error-errno (err-error rres)) GM_ENOENT)
                  (let* ((buf (make-buffer "" #:name (unique-buffer-name wb (basename norm))))
                         (entry (make-buffer-entry wb buf norm lang-sym (buffer-version buf))))
                    (register-buffer-entry! wb entry)
                    (set-pane-entry! pane entry)
                    (workbench-bump-pane-draw! pane)
                    (workbench-message! wb "(New file) ~a" norm)
                    (ok entry)))
                 (else
                  (workbench-error-message! wb "Open failed: ~a"
                                            (kernel-error-message (err-error rres)))
                  rres))))))))

(define (atomic-write-bytes-sync path bv)
  (let* ((dir (dirname path))
         (tmp (format #f "~a/.guixmacs-save-~a-~a.tmp" dir (getpid) (random 1000000))))
    (with-exception-handler
      (lambda (ex)
        (when (file-exists? tmp) (false-if-exception (delete-file tmp)))
        (err (make-kernel-error 'save-file 5
                                (if (exception-with-message? ex)
                                    (exception-message ex)
                                    (format #f "~s" ex)))))
      (lambda ()
        (call-with-port (open-file tmp "wb")
          (lambda (port)
            (put-bytevector port bv)))
        (rename-file tmp path)
        (ok (bytevector-length bv)))
      #:unwind? #t)))

(define (finish-save-ok! wb entry ver nbytes path)
  (call-with-mutable-snapshot
   (lambda ()
     (state-set! (be-saved-ver-state entry) ver)
     (state-set! (be-status-epoch-state entry)
                 (+ (state-peek (be-status-epoch-state entry)) 1))))
  (workbench-message! wb "Wrote ~a (~a bytes)" path nbytes))

(define (write-buffer-to-path! wb entry path)
  (let* ((buf (buffer-entry-buffer entry))
         (norm (normalize-file-path path))
         (bv (buffer->bytevector buf))
         (ver (buffer-version buf))
         (nbytes (bytevector-length bv))
         (pool (workbench-pool wb)))
    (set-buffer-entry-path! entry norm)
    (if (and pool (false-if-exception (current-scheduler)))
        (begin
          (workbench-set-echo! wb (format #f "Saving ~a..." norm) 'info #f)
          (spawn-fiber
           (lambda ()
             (let ((wres (io-write-file pool norm bv #:atomic? #t)))
               (if (ok? wres)
                   (finish-save-ok! wb entry ver nbytes norm)
                   (workbench-error-message! wb "Save failed: ~a"
                                             (kernel-error-message (err-error wres)))))))
          (ok nbytes))
        (let ((wres (atomic-write-bytes-sync norm bv)))
          (if (ok? wres)
              (begin
                (finish-save-ok! wb entry ver nbytes norm)
                wres)
              (begin
                (workbench-error-message! wb "Save failed: ~a"
                                          (kernel-error-message (err-error wres)))
                wres))))))

(define* (workbench-save-buffer! wb #:optional (entry #f))
  (let* ((e (or entry (workbench-current-entry wb)))
         (path (buffer-entry-path e)))
    (if path
        (write-buffer-to-path! wb e path)
        (begin
          (open-minibuffer! wb 'save-file "Save file: " ""
                            #:on-submit (lambda (w p)
                                          (unless (string-null? p)
                                            (write-buffer-to-path! w e p))))
          (ok #f)))))

(define (workbench-save-some-buffers! wb)
  (let ((dirty (filter buffer-entry-modified? (workbench-buffers wb))))
    (if (null? dirty)
        (workbench-message! wb "(No files need saving)")
        (for-each (lambda (e) (workbench-save-buffer! wb e)) dirty))))

(define (workbench-switch-buffer! wb name-or-entry)
  (let ((entry (cond
                ((buffer-entry? name-or-entry) name-or-entry)
                ((string? name-or-entry) (find-buffer-entry-by-name wb name-or-entry))
                (else #f))))
    (if (not entry)
        (begin
          (workbench-error-message! wb "No buffer named ~s" name-or-entry)
          #f)
        (let ((pane (workbench-active-pane wb)))
          (set-pane-entry! pane entry)
          (workbench-bump-pane-draw! pane)
          (workbench-set-echo! wb (format #f "Buffer: ~a" (buffer-name (buffer-entry-buffer entry)))
                               'info #f)
          entry))))

(define* (workbench-kill-buffer! wb #:optional (entry #f))
  (let* ((target (or entry (workbench-current-entry wb)))
         (all (workbench-buffers wb)))
    (cond
     ((<= (length all) 1)
      (workbench-message! wb "Cannot kill last buffer")
      #f)
     ((eq? target (wb-scratch-entry wb))
      (workbench-message! wb "Kept *scratch* buffer")
      #f)
     (else
      (let* ((remaining (remove (lambda (e) (eq? e target)) all))
             (fallback (car remaining))
             (buf (buffer-entry-buffer target)))
        (atomic-box-set! (wb-buffers-box wb) remaining)
        (for-each (lambda (leaf)
                    (when (eq? (pane-leaf-entry leaf) target)
                      (set-pane-entry! leaf fallback))
                    (hashv-remove! (pane-leaf-views-ht leaf) (buffer-id buf)))
                  (workbench-panes wb))
        (false-if-exception (stop-buffer-syntax-fiber! buf))
        (workbench-message! wb "Killed buffer ~a" (buffer-name buf))
        #t)))))

(define (replace-pane-in-tree node target replacement)
  (cond
   ((eq? node target) replacement)
   ((pane-split? node)
    (%make-pane-split (pane-split-id node)
                      (pane-split-orientation node)
                      (pane-split-ratio node)
                      (replace-pane-in-tree (pane-split-first node) target replacement)
                      (replace-pane-in-tree (pane-split-second node) target replacement)))
   (else node)))

(define (delete-pane-from-tree node target)
  "Returns `(values new-tree deleted?)'; returns `#f' if NODE itself is TARGET."
  (cond
   ((eq? node target) (values #f #t))
   ((pane-split? node)
    (call-with-values (lambda () (delete-pane-from-tree (pane-split-first node) target))
      (lambda (nf d1?)
        (if d1?
            (values (or nf (pane-split-second node)) #t)
            (call-with-values (lambda () (delete-pane-from-tree (pane-split-second node) target))
              (lambda (ns d2?)
                (if d2?
                    (values (or ns (pane-split-first node)) #t)
                    (values node #f))))))))
   (else (values node #f))))

(define (focus-pane-leaf! wb leaf)
  (call-with-mutable-snapshot
   (lambda ()
     (state-set! (wb-active-pane-state wb) leaf)))
  (let ((hs (workbench-headless wb)))
    (when hs
      (false-if-exception
       (request-focus! (headless-focus-manager hs) (pane-leaf-focus-id leaf)))))
  (workbench-notify-ui! wb)
  leaf)

(define (workbench-split! wb orientation)
  "Split active pane. ORIENTATION is `'horizontal' (side-by-side, C-x 3) or
`'vertical' (top/bottom, C-x 2)."
  (let* ((active (workbench-active-pane wb))
         (new-leaf (clone-pane-leaf wb active))
         (sid (next-atomic-int! (wb-next-pane-id-box wb)))
         (split-node (%make-pane-split sid orientation 0.5 active new-leaf))
         (next-tree (replace-pane-in-tree (workbench-pane-tree wb) active split-node)))
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! (wb-pane-tree-state wb) next-tree)
       (state-set! (wb-active-pane-state wb) new-leaf)))
    (workbench-set-echo! wb (if (eq? orientation 'horizontal)
                                "Split window right"
                                "Split window below")
                         'info #f)
    new-leaf))

(define (workbench-other-window! wb)
  (let* ((leaves (workbench-panes wb))
         (active (workbench-active-pane wb)))
    (if (<= (length leaves) 1)
        (begin
          (workbench-set-echo! wb "Only one window" 'info #f)
          active)
        (let lp ((xs leaves))
          (cond
           ((null? xs) (focus-pane-leaf! wb (car leaves)))
           ((eq? (car xs) active)
            (let ((next (if (pair? (cdr xs)) (cadr xs) (car leaves))))
              (focus-pane-leaf! wb next)))
           (else (lp (cdr xs))))))))

(define (workbench-focus-pane! wb leaf)
  (when (memq leaf (workbench-panes wb))
    (focus-pane-leaf! wb leaf)))

(define (workbench-delete-window! wb)
  (let* ((tree (workbench-pane-tree wb))
         (leaves (collect-pane-leaves tree))
         (active (workbench-active-pane wb)))
    (if (<= (length leaves) 1)
        (begin
          (workbench-set-echo! wb "Attempt to delete sole window" 'warning #f)
          #f)
        (call-with-values (lambda () (delete-pane-from-tree tree active))
          (lambda (new-tree _del?)
            (let* ((rem-leaves (collect-pane-leaves new-tree))
                   (next-active (car rem-leaves)))
              (call-with-mutable-snapshot
               (lambda ()
                 (state-set! (wb-pane-tree-state wb) new-tree)
                 (state-set! (wb-active-pane-state wb) next-active)))
              (let ((hs (workbench-headless wb)))
                (when hs
                  (false-if-exception
                   (request-focus! (headless-focus-manager hs) (pane-leaf-focus-id next-active)))))
              (workbench-set-echo! wb "Deleted window" 'info #f)
              #t))))))

(define (workbench-delete-other-windows! wb)
  (let ((active (workbench-active-pane wb))
        (tree (workbench-pane-tree wb)))
    (if (eq? tree active)
        (workbench-set-echo! wb "Only one window" 'info #f)
        (begin
          (call-with-mutable-snapshot
           (lambda ()
             (state-set! (wb-pane-tree-state wb) active)))
          (let ((hs (workbench-headless wb)))
            (when hs
              (false-if-exception
               (request-focus! (headless-focus-manager hs) (pane-leaf-focus-id active)))))
          (workbench-set-echo! wb "Kept active window" 'info #f)))
    #t))

(define (workbench-set-theme! wb theme-or-name)
  (let ((th (resolve-theme-obj theme-or-name)))
    (atomic-box-set! (wb-theme-box wb) th)
    (let ((hs (workbench-headless wb)))
      (when hs
        (headless-set-theme! hs th)))
    (workbench-set-echo! wb (format #f "Theme: ~a" (ui-theme-name th)) 'info #f)
    th))

(define (workbench-toggle-theme! wb)
  (let ((cur (ui-theme-name (workbench-theme wb))))
    (workbench-set-theme! wb (if (eq? cur 'dark) 'light 'dark))))

;;; ============================================================================
;;; 6. Live M0.5 Evaluation & Tier-2 Inline Result Pills
;;; ============================================================================

(define (format-eval-ok-summary outcome)
  (let* ((vals (eval-outcome-values outcome))
         (out (eval-outcome-stdout outcome))
         (vstr (cond
                ((null? vals) "(no values)")
                ((null? (cdr vals)) (safe-value-repr (car vals) #:max-width 200))
                (else (string-join (map (lambda (v) (safe-value-repr v #:max-width 80)) vals) " ; "))))
         (base (string-append "⇒ " (single-line-excerpt vstr 120))))
    (if (and (string? out) (not (string-null? out)))
        (string-append base "  [out: " (single-line-excerpt out 40) "]")
        base)))

(define (format-eval-err-summary err-obj)
  (let ((msg (cond
              ((eval-error? err-obj) (eval-error-message err-obj))
              ((kernel-error? err-obj) (kernel-error-message err-obj))
              (else (format #f "~s" err-obj)))))
    (string-append "✗ " (single-line-excerpt msg 120))))

(define-composable (%inline-eval-pill-impl text ok?)
  (let* ((theme (current-composition-local %local-theme))
         (face (theme-face theme (if ok? 'info 'error))))
    (Row #:modifier (fill-max-width)
         #:content
         (lambda ()
           (Text text #:style face #:overflow 'ellipsis #:max-lines 1)))))

(define (mount-inline-eval-result! wb evs anchor text ok?)
  (when (and evs anchor)
    (let* ((pill-text (string-append "  " text)))
      (editor-view-add-composable-block!
       evs anchor
       (lambda (_blk) (%inline-eval-pill-impl pill-text ok?))
       #:placement 'below
       #:height 1))
    (workbench-notify-ui! wb)))

(define (apply-eval-result! wb res evs inline-anchor)
  (if (ok? res)
      (let ((summary (format-eval-ok-summary (ok-value res))))
        (workbench-set-echo! wb summary 'info #t)
        (when inline-anchor
          (mount-inline-eval-result! wb evs inline-anchor summary #t)))
      (let ((summary (format-eval-err-summary (err-error res))))
        (workbench-set-echo! wb summary 'error #t)
        (when inline-anchor
          (mount-inline-eval-result! wb evs inline-anchor summary #f)))))

(define* (workbench-eval-string! wb code
                                 #:key
                                 (filename "<minibuffer>")
                                 (line 0)
                                 (inline-view #f)
                                 (inline-anchor #f))
  (let ((img (workbench-image wb)))
    (if (false-if-exception (current-scheduler))
        (let ((h (image-eval-async img code
                                   #:module '(guile-user)
                                   #:filename filename
                                   #:line line
                                   #:capture-output? #t)))
          (atomic-box-set! (wb-active-eval-box wb) h)
          (workbench-set-echo! wb "Evaluating..." 'info #f)
          (spawn-fiber
           (lambda ()
             (let ((res (eval-handle-await h)))
               (atomic-box-compare-and-swap! (wb-active-eval-box wb) h #f)
               (unless (atomic-box-ref (wb-disposed-box wb))
                 (apply-eval-result! wb res inline-view inline-anchor)))))
          h)
        (let ((res (image-eval-region img code
                                      #:module '(guile-user)
                                      #:filename filename
                                      #:line line
                                      #:capture-output? #t)))
          (apply-eval-result! wb res inline-view inline-anchor)
          res))))

(define* (workbench-eval-last-sexp! wb #:key (inline? #f))
  (let* ((entry (workbench-current-entry wb))
         (buf (buffer-entry-buffer entry))
         (evs (workbench-current-view wb))
         (pt (editor-view-point-offset evs)))
    (call-with-values (lambda () (extract-sexp-before-point buf pt))
      (lambda (start-b end-b code line0)
        (if (not code)
            (begin
              (workbench-error-message! wb "No expression before point")
              #f)
            (let ((anc (and inline?
                            (buffer-anchor-at buf (min end-b (buffer-byte-length buf)) 'left))))
              (workbench-eval-string! wb code
                                      #:filename (or (buffer-entry-path entry) (buffer-name buf))
                                      #:line line0
                                      #:inline-view (and inline? evs)
                                      #:inline-anchor anc)
              (cons start-b end-b)))))))

(define (workbench-eval-buffer! wb)
  (let* ((entry (workbench-current-entry wb))
         (buf (buffer-entry-buffer entry))
         (code (buffer-text buf)))
    (workbench-eval-string! wb code
                            #:filename (or (buffer-entry-path entry) (buffer-name buf))
                            #:line 0)))

(define (workbench-clear-inline-results! wb)
  (let ((evs (workbench-current-view wb)))
    (editor-view-clear-composable-blocks! evs)
    (workbench-set-echo! wb "Cleared inline eval results" 'info #f)))

;;; ============================================================================
;;; 7. Command Registry (M-x) & Built-In Commands
;;; ============================================================================

(define (workbench-register-command! wb name doc proc)
  (unless (symbol? name)
    (raise-assertion-error 'workbench-register-command!
                           (format #f "command name must be symbol, got ~s" name)))
  (unless (string? doc)
    (raise-assertion-error 'workbench-register-command!
                           (format #f "command doc must be string, got ~s" doc)))
  (unless (procedure? proc)
    (raise-assertion-error 'workbench-register-command!
                           (format #f "command proc must be procedure, got ~s" proc)))
  (hashq-set! (wb-commands-ht wb) name (cons doc proc))
  name)

(define (workbench-commands wb)
  (sort (hash-map->list (lambda (k _v) k) (wb-commands-ht wb))
        (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))

(define (workbench-execute-command! wb name-or-str)
  (let* ((sym (cond
               ((symbol? name-or-str) name-or-str)
               ((string? name-or-str)
                (string->symbol (str-trim-both name-or-str)))
               (else #f)))
         (hit (and sym (hashq-ref (wb-commands-ht wb) sym))))
    (if (not hit)
        (begin
          (workbench-error-message! wb "Unknown command: ~a" name-or-str)
          #f)
        (begin
          ((cdr hit) wb)
          #t))))

(define (request-quit-workbench! wb)
  (atomic-box-set! (wb-quit-requested-box wb) #t)
  (let ((ts (workbench-session wb)))
    (when ts
      (tty-session-request-stop! ts)))
  (workbench-set-echo! wb "Exiting guixmacs..." 'info #f)
  #t)

(define (maybe-quit-workbench! wb)
  (let ((dirty (filter buffer-entry-modified? (workbench-buffers wb))))
    (if (null? dirty)
        (request-quit-workbench! wb)
        (open-minibuffer! wb 'confirm-quit
                          (format #f "~a modified buffer(s); exit anyway? (y or n) "
                                  (length dirty))
                          ""
                          #:on-submit
                          (lambda (w ans)
                            (let ((s (string-map ascii-downcase (str-trim-both ans))))
                              (if (or (string=? s "y") (string=? s "yes"))
                                  (request-quit-workbench! w)
                                  (workbench-set-echo! w "Quit cancelled" 'info #f))))))))

(define (register-default-commands! wb)
  (workbench-register-command! wb 'find-file "Open or create a file"
                               (lambda (w) (prompt-find-file! w)))
  (workbench-register-command! wb 'save-buffer "Save current buffer to disk"
                               (lambda (w) (workbench-save-buffer! w)))
  (workbench-register-command! wb 'save-some-buffers "Save all modified file buffers"
                               (lambda (w) (workbench-save-some-buffers! w)))
  (workbench-register-command! wb 'switch-buffer "Switch active pane to another buffer"
                               (lambda (w) (prompt-switch-buffer! w)))
  (workbench-register-command! wb 'kill-buffer "Kill the current buffer"
                               (lambda (w) (workbench-kill-buffer! w)))
  (workbench-register-command! wb 'split-right "Split active window side-by-side (C-x 3)"
                               (lambda (w) (workbench-split! w 'horizontal)))
  (workbench-register-command! wb 'split-below "Split active window top/bottom (C-x 2)"
                               (lambda (w) (workbench-split! w 'vertical)))
  (workbench-register-command! wb 'other-window "Focus next window (C-x o)"
                               (lambda (w) (workbench-other-window! w)))
  (workbench-register-command! wb 'delete-window "Delete active window (C-x 0)"
                               (lambda (w) (workbench-delete-window! w)))
  (workbench-register-command! wb 'delete-other-windows "Maximize active window (C-x 1)"
                               (lambda (w) (workbench-delete-other-windows! w)))
  (workbench-register-command! wb 'eval-expression "Evaluate Scheme expression (M-:)"
                               (lambda (w) (prompt-eval-expr! w)))
  (workbench-register-command! wb 'eval-last-sexp "Evaluate sexp before point (C-x C-e)"
                               (lambda (w) (workbench-eval-last-sexp! w #:inline? #f)))
  (workbench-register-command! wb 'eval-last-sexp-inline "Evaluate sexp with inline result pill (C-x e)"
                               (lambda (w) (workbench-eval-last-sexp! w #:inline? #t)))
  (workbench-register-command! wb 'eval-buffer "Evaluate entire current buffer"
                               (lambda (w) (workbench-eval-buffer! w)))
  (workbench-register-command! wb 'clear-inline-results "Clear all inline eval result blocks"
                               (lambda (w) (workbench-clear-inline-results! w)))
  (workbench-register-command! wb 'toggle-theme "Toggle dark / light UI theme"
                               (lambda (w) (workbench-toggle-theme! w)))
  (workbench-register-command! wb 'toggle-wrap "Toggle soft line wrapping in active pane"
                               (lambda (w)
                                 (let* ((evs (workbench-current-view w))
                                        (next (not (editor-view-wrap-lines? evs))))
                                   (editor-view-set-wrap-lines?! evs next)
                                   (workbench-set-echo! w (if next "Soft wrap: ON" "Soft wrap: OFF")
                                                        'info #f))))
  (workbench-register-command! wb 'toggle-line-numbers "Toggle line number gutter in active pane"
                               (lambda (w)
                                 (let* ((evs (workbench-current-view w))
                                        (next (if (eq? (editor-view-gutter-mode evs) 'none)
                                                  'absolute
                                                  'none)))
                                   (editor-view-set-gutter-mode! evs next)
                                   (workbench-set-echo! w (format #f "Gutter: ~a" next)
                                                        'info #f))))
  (workbench-register-command! wb 'goto-line "Jump to 1-based line number (M-g)"
                               (lambda (w) (prompt-goto-line! w)))
  (workbench-register-command! wb 'describe-workbench "Show live workbench status in echo area"
                               (lambda (w)
                                 (let ((st (workbench-status-alist w)))
                                   (workbench-message!
                                    w "guixmacs ~ax~a | ~a | ~a buf(s) | ~a pane(s) | ~a"
                                    (assq-ref st 'width)
                                    (assq-ref st 'height)
                                    (assq-ref st 'theme)
                                    (assq-ref st 'buffer-count)
                                    (assq-ref st 'pane-count)
                                    (or (assq-ref st 'socket-path) "no-socket")))))
  (workbench-register-command! wb 'help "Toggle help keybinding overlay (F1)"
                               (lambda (w) (workbench-set-help-open?! w (not (workbench-help-open? w)))))
  (workbench-register-command! wb 'quit "Quit guixmacs (C-x C-c)"
                               (lambda (w) (maybe-quit-workbench! w))))

;;; ============================================================================
;;; 8. Minibuffer Prompts, Completion, History & Incremental Search
;;; ============================================================================

(define (close-minibuffer! wb)
  (call-with-mutable-snapshot
   (lambda ()
     (state-set! (wb-minibuf-active-state wb) #f)))
  (workbench-notify-ui! wb))

(define (bump-minibuffer-draw! wb)
  (call-with-mutable-snapshot
   (lambda ()
     (state-set! (wb-minibuf-draw-state wb)
                 (+ (state-peek (wb-minibuf-draw-state wb)) 1))))
  (workbench-notify-ui! wb))

(define* (open-minibuffer! wb kind prompt initial-text
                           #:key on-submit (on-change #f) (on-cancel #f))
  (let* ((pane (workbench-active-pane wb))
         (evs (pane-leaf-view pane))
         (mb (%make-minibuffer-session
              kind
              prompt
              initial-text
              (string-length initial-text)
              (get-history-vec wb kind)
              -1
              '()
              0
              pane
              (editor-view-point-offset evs)
              (editor-view-scroll-row evs)
              on-submit
              on-change
              on-cancel)))
    (call-with-mutable-snapshot
     (lambda ()
       (state-set! (wb-minibuf-active-state wb) mb)
       (state-set! (wb-minibuf-draw-state wb)
                   (+ (state-peek (wb-minibuf-draw-state wb)) 1))))
    (workbench-notify-ui! wb)
    mb))

(define (completion-candidates-for wb mb)
  (let ((txt (mb-text mb)))
    (case (mb-kind mb)
      ((command)
       (let ((names (map symbol->string (workbench-commands wb))))
         (filter (lambda (n) (string-ci-prefix? txt n)) names)))
      ((switch-buffer)
       (let ((names (map (lambda (e) (buffer-name (buffer-entry-buffer e)))
                         (workbench-buffers wb))))
         (filter (lambda (n) (string-ci-prefix? txt n)) names)))
      ((find-file save-file)
       (let* ((slash (string-rindex txt #\/))
              (dir (cond
                    ((not slash) ".")
                    ((= slash 0) "/")
                    (else (substring txt 0 slash))))
              (dir-prefix (if slash (substring txt 0 (+ slash 1)) ""))
              (base-prefix (if slash (substring txt (+ slash 1)) txt))
              (entries (false-if-exception (scandir dir))))
         (if (not (list? entries))
             '()
             (sort
              (filter-map-local
               (lambda (name)
                 (and (not (string=? name "."))
                      (not (string=? name ".."))
                      (string-ci-prefix? base-prefix name)
                      (let ((full (string-append dir-prefix name)))
                        (if (safe-dir? full)
                            (string-append full "/")
                            full))))
               entries)
              string<?))))
      (else '()))))

(define (filter-map-local proc xs)
  (let lp ((rest xs) (acc '()))
    (if (null? rest)
        (reverse acc)
        (let ((v (proc (car rest))))
          (lp (cdr rest) (if v (cons v acc) acc))))))

(define (minibuffer-tab-complete! wb mb)
  (let ((cands (if (pair? (mb-completions mb))
                   (mb-completions mb)
                   (completion-candidates-for wb mb))))
    (cond
     ((null? cands)
      (set-mb-completions! mb '())
      (bump-minibuffer-draw! wb))
     ((null? (cdr cands))
      (set-mb-text! mb (car cands))
      (set-mb-cursor-idx! mb (string-length (car cands)))
      (set-mb-completions! mb cands)
      (set-mb-comp-idx! mb 0)
      (bump-minibuffer-draw! wb))
     (else
      (let* ((lcp (longest-common-prefix cands))
             (cur (mb-text mb)))
        (if (> (string-length lcp) (string-length cur))
            (begin
              (set-mb-text! mb lcp)
              (set-mb-cursor-idx! mb (string-length lcp))
              (set-mb-completions! mb cands)
              (set-mb-comp-idx! mb 0))
            (let* ((next-idx (modulo (+ (mb-comp-idx mb) (if (pair? (mb-completions mb)) 1 0))
                                     (length cands)))
                   (picked (list-ref cands next-idx)))
              (set-mb-text! mb picked)
              (set-mb-cursor-idx! mb (string-length picked))
              (set-mb-completions! mb cands)
              (set-mb-comp-idx! mb next-idx)))
        (bump-minibuffer-draw! wb))))))

(define (prompt-command! wb)
  (open-minibuffer! wb 'command "M-x " ""
                    #:on-submit (lambda (w txt)
                                  (unless (string-null? (str-trim-both txt))
                                    (workbench-execute-command! w txt)))))

(define (prompt-eval-expr! wb)
  (open-minibuffer! wb 'eval "Eval: " ""
                    #:on-submit (lambda (w txt)
                                  (unless (string-null? (str-trim-both txt))
                                    (workbench-eval-string! w txt)))))

(define (prompt-find-file! wb)
  (let* ((cur-path (buffer-entry-path (workbench-current-entry wb)))
         (init (if cur-path (string-append (dirname cur-path) "/") "")))
    (open-minibuffer! wb 'find-file "Find file: " init
                      #:on-submit (lambda (w txt)
                                    (unless (string-null? txt)
                                      (workbench-open-file! w txt))))))

(define (prompt-switch-buffer! wb)
  (open-minibuffer! wb 'switch-buffer "Switch to buffer: " ""
                    #:on-submit (lambda (w txt)
                                  (let ((t (str-trim-both txt)))
                                    (if (string-null? t)
                                        (let ((all (workbench-buffers w))
                                              (cur (workbench-current-entry w)))
                                          (let ((other (find (lambda (e) (not (eq? e cur))) all)))
                                            (when other (workbench-switch-buffer! w other))))
                                        (workbench-switch-buffer! w t))))))

(define (prompt-goto-line! wb)
  (open-minibuffer! wb 'goto-line "Goto line: " ""
                    #:on-submit (lambda (w txt)
                                  (let ((n (string->number (str-trim-both txt) 10)))
                                    (if (and (integer? n) (exact? n) (>= n 1))
                                        (let ((pane (workbench-active-pane w))
                                              (evs (workbench-current-view w)))
                                          (goto-line-col! evs n 1)
                                          (workbench-bump-pane-draw! pane)
                                          (workbench-set-echo! w (format #f "Line ~a" n) 'info #f))
                                        (workbench-error-message! w "Invalid line number: ~s" txt))))))

(define (find-substring-in-rope rope needle from-byte)
  "Forward case-sensitive search for UTF-8 NEEDLE starting at FROM-BYTE."
  (if (string-null? needle)
      from-byte
      (let* ((total (rope-byte-length rope))
             (txt (rope-slice->string rope from-byte total))
             (idx (str-contains txt needle)))
        (if idx
            (+ from-byte (bytevector-length (string->utf8 (substring txt 0 idx))))
            (let* ((wrap-txt (rope-slice->string rope 0 (min total (+ from-byte (bytevector-length (string->utf8 needle))))))
                   (widx (str-contains wrap-txt needle)))
              (and widx
                   (bytevector-length (string->utf8 (substring wrap-txt 0 widx)))))))))

(define (prompt-isearch! wb)
  (open-minibuffer!
   wb 'isearch "I-search: " ""
   #:on-change
   (lambda (w needle)
     (let* ((mb (workbench-active-minibuffer w))
            (pane (mb-origin-pane mb))
            (evs (pane-leaf-view pane))
            (rope (buffer-snapshot-rope (buffer-snapshot (editor-view-buffer evs))))
            (origin (mb-origin-pt mb))
            (hit (find-substring-in-rope rope needle origin)))
       (when hit
         (editor-view-set-point! evs hit)
         (workbench-bump-pane-draw! pane))))
   #:on-submit
   (lambda (w needle)
     (unless (string-null? needle)
       (let* ((evs (workbench-current-view w))
              (pane (workbench-active-pane w))
              (rope (buffer-snapshot-rope (buffer-snapshot (editor-view-buffer evs))))
              (hit (find-substring-in-rope rope needle (editor-view-point-offset evs))))
         (if hit
             (begin
               (editor-view-set-point! evs hit)
               (workbench-bump-pane-draw! pane))
             (workbench-set-echo! w (format #f "Failing I-search: ~a" needle) 'warning #f)))))
   #:on-cancel
   (lambda (w)
     (let* ((mb (workbench-active-minibuffer w))
            (pane (and mb (mb-origin-pane mb))))
       (when pane
         (let ((evs (pane-leaf-view pane)))
           (editor-view-set-point! evs (mb-origin-pt mb))
           (editor-view-set-scroll! evs (mb-origin-scroll mb))
           (workbench-bump-pane-draw! pane)))))))

(define (minibuffer-handle-key! wb mb ev)
  (let ((k (key-event-key ev))
        (mods (key-event-mods ev)))
    (cond
     ((or (eq? k 'escape) (key-ctrl? ev #\g))
      (let ((on-cancel (mb-on-cancel mb)))
        (when on-cancel (on-cancel wb))
        (close-minibuffer! wb)
        (workbench-set-echo! wb "Quit" 'info #f)
        #t))
     ((eq? k 'enter)
      (let ((txt (mb-text mb))
            (on-submit (mb-on-submit mb))
            (kind (mb-kind mb)))
        (unless (eq? kind 'confirm-quit)
          (push-history! wb kind txt))
        (close-minibuffer! wb)
        (when on-submit (on-submit wb txt))
        #t))
     ((eq? k 'tab)
      (minibuffer-tab-complete! wb mb)
      #t)
     ((or (eq? k 'backspace) (key-ctrl? ev #\h))
      (let ((ci (mb-cursor-idx mb)))
        (when (> ci 0)
          (set-mb-text! mb (string-delete-range (mb-text mb) (- ci 1) ci))
          (set-mb-cursor-idx! mb (- ci 1))
          (set-mb-completions! mb '())
          (let ((cb (mb-on-change mb))) (when cb (cb wb (mb-text mb))))
          (bump-minibuffer-draw! wb)))
      #t)
     ((or (eq? k 'delete) (key-ctrl? ev #\d))
      (let ((ci (mb-cursor-idx mb))
            (n (string-length (mb-text mb))))
        (when (< ci n)
          (set-mb-text! mb (string-delete-range (mb-text mb) ci (+ ci 1)))
          (set-mb-completions! mb '())
          (let ((cb (mb-on-change mb))) (when cb (cb wb (mb-text mb))))
          (bump-minibuffer-draw! wb)))
      #t)
     ((or (eq? k 'left) (key-ctrl? ev #\b))
      (set-mb-cursor-idx! mb (max 0 (- (mb-cursor-idx mb) 1)))
      (bump-minibuffer-draw! wb)
      #t)
     ((or (eq? k 'right) (key-ctrl? ev #\f))
      (set-mb-cursor-idx! mb (min (string-length (mb-text mb)) (+ (mb-cursor-idx mb) 1)))
      (bump-minibuffer-draw! wb)
      #t)
     ((or (eq? k 'home) (key-ctrl? ev #\a))
      (set-mb-cursor-idx! mb 0)
      (bump-minibuffer-draw! wb)
      #t)
     ((or (eq? k 'end) (key-ctrl? ev #\e))
      (set-mb-cursor-idx! mb (string-length (mb-text mb)))
      (bump-minibuffer-draw! wb)
      #t)
     ((key-ctrl? ev #\k)
      (let ((ci (mb-cursor-idx mb)))
        (set-mb-text! mb (substring (mb-text mb) 0 ci))
        (set-mb-completions! mb '())
        (let ((cb (mb-on-change mb))) (when cb (cb wb (mb-text mb))))
        (bump-minibuffer-draw! wb))
      #t)
     ((key-ctrl? ev #\s)
      (when (eq? (mb-kind mb) 'isearch)
        (let* ((needle (mb-text mb))
               (pane (mb-origin-pane mb))
               (evs (pane-leaf-view pane))
               (rope (buffer-snapshot-rope (buffer-snapshot (editor-view-buffer evs))))
               (cur (editor-view-point-offset evs))
               (start (min (rope-byte-length rope) (+ cur 1)))
               (hit (find-substring-in-rope rope needle start)))
          (when hit
            (editor-view-set-point! evs hit)
            (workbench-bump-pane-draw! pane))))
      #t)
     ((or (eq? k 'up) (key-ctrl? ev #\p))
      (let* ((hv (mb-history-vec mb))
             (hn (vector-length hv))
             (hi (+ (mb-history-idx mb) 1)))
        (when (< hi hn)
          (let ((s (vector-ref hv hi)))
            (set-mb-history-idx! mb hi)
            (set-mb-text! mb s)
            (set-mb-cursor-idx! mb (string-length s))
            (set-mb-completions! mb '())
            (bump-minibuffer-draw! wb))))
      #t)
     ((or (eq? k 'down) (key-ctrl? ev #\n))
      (let ((hi (- (mb-history-idx mb) 1))
            (hv (mb-history-vec mb)))
        (cond
         ((< hi 0)
          (set-mb-history-idx! mb -1)
          (set-mb-text! mb "")
          (set-mb-cursor-idx! mb 0)
          (set-mb-completions! mb '())
          (bump-minibuffer-draw! wb))
         (else
          (let ((s (vector-ref hv hi)))
            (set-mb-history-idx! mb hi)
            (set-mb-text! mb s)
            (set-mb-cursor-idx! mb (string-length s))
            (set-mb-completions! mb '())
            (bump-minibuffer-draw! wb)))))
      #t)
     ((and (char? k) (= (logand mods (logior MOD_CTRL MOD_ALT MOD_SUPER)) 0))
      (let ((ci (mb-cursor-idx mb))
            (s (string k)))
        (set-mb-text! mb (string-insert-at (mb-text mb) ci s))
        (set-mb-cursor-idx! mb (+ ci 1))
        (set-mb-completions! mb '())
        (let ((cb (mb-on-change mb))) (when cb (cb wb (mb-text mb))))
        (bump-minibuffer-draw! wb))
      #t)
     (else #t))))

;;; ============================================================================
;;; 9. Key Normalization (Kitty CSI-u + Legacy xterm), Preview & Editor Routing
;;; ============================================================================

(define (key-ctrl? ev ch)
  (let ((k (key-event-key ev))
        (m (key-event-mods ev)))
    (and (char? k)
         (char-ci=? k ch)
         (= (logand m (logior MOD_CTRL MOD_ALT MOD_SUPER)) MOD_CTRL))))

(define (key-alt? ev ch)
  (let ((k (key-event-key ev))
        (m (key-event-mods ev))
        (base (logand (key-event-mods ev) (logior MOD_CTRL MOD_ALT MOD_SUPER))))
    (and (char? k)
         (= base MOD_ALT)
         (or (char-ci=? k ch)
             ;; Normalize Kitty CSI-u shifted punctuation (e.g. CSI 59;4u => Alt+Shift+; => M-:).
             (and (not (= (logand m MOD_SHIFT) 0))
                  (or (and (char=? ch #\:) (char=? k #\;))
                      (and (char=? ch #\<) (char=? k #\,))
                      (and (char=? ch #\>) (char=? k #\.))
                      (and (char=? ch #\?) (char=? k #\/))))))))

(define (key-undo? ev)
  (let ((k (key-event-key ev))
        (m (key-event-mods ev)))
    (or (key-ctrl? ev #\/)
        (key-ctrl? ev #\_)
        (key-ctrl? ev #\z)
        (and (char? k) (char=? k #\-)
             (= m (logior MOD_CTRL MOD_SHIFT))))))

(define (key-redo? ev)
  (let ((k (key-event-key ev))
        (m (key-event-mods ev)))
    (or (key-alt? ev #\/)
        (key-ctrl? ev #\?)
        (and (char? k) (char=? k #\/)
             (= m (logior MOD_CTRL MOD_SHIFT)))
        (and (char? k) (char-ci=? k #\z)
             (= m (logior MOD_CTRL MOD_SHIFT))))))

(define (key-mark? ev)
  (let ((k (key-event-key ev))
        (m (key-event-mods ev)))
    (and (char? k)
         (or (char=? k #\space) (char=? k #\@))
         (= (logand m (logior MOD_CTRL MOD_ALT MOD_SUPER)) MOD_CTRL))))

(define (cancel-everything! wb)
  (atomic-box-set! (wb-prefix-key-box wb) #f)
  (let ((ev-h (atomic-box-swap! (wb-active-eval-box wb) #f)))
    (when ev-h
      (false-if-exception (eval-handle-interrupt! ev-h))))
  (when (workbench-help-open? wb)
    (workbench-set-help-open?! wb #f))
  (let ((evs (workbench-current-view wb)))
    (editor-view-clear-mark! evs))
  (workbench-bump-pane-draw! (workbench-active-pane wb))
  (workbench-set-echo! wb "Quit" 'info #f)
  #t)

(define (handle-ctrl-x-chord! wb ev)
  (atomic-box-set! (wb-prefix-key-box wb) #f)
  (let ((k (key-event-key ev))
        (m (key-event-mods ev)))
    (cond
     ((key-ctrl? ev #\g) (cancel-everything! wb))
     ((key-ctrl? ev #\c) (maybe-quit-workbench! wb))
     ((key-ctrl? ev #\f) (prompt-find-file! wb) #t)
     ((key-ctrl? ev #\s) (workbench-save-buffer! wb) #t)
     ((key-ctrl? ev #\e) (workbench-eval-last-sexp! wb #:inline? #f) #t)
     ((and (char? k) (= m 0) (char=? k #\e)) (workbench-eval-last-sexp! wb #:inline? #t) #t)
     ((and (char? k) (= m 0) (char=? k #\s)) (workbench-save-some-buffers! wb) #t)
     ((and (char? k) (= m 0) (char=? k #\b)) (prompt-switch-buffer! wb) #t)
     ((and (char? k) (= m 0) (char=? k #\k)) (workbench-kill-buffer! wb) #t)
     ((and (char? k) (= m 0) (char=? k #\2)) (workbench-split! wb 'vertical) #t)
     ((and (char? k) (= m 0) (char=? k #\3)) (workbench-split! wb 'horizontal) #t)
     ((and (char? k) (= m 0) (char=? k #\o)) (workbench-other-window! wb) #t)
     ((and (char? k) (= m 0) (char=? k #\0)) (workbench-delete-window! wb) #t)
     ((and (char? k) (= m 0) (char=? k #\1)) (workbench-delete-other-windows! wb) #t)
     ((and (char? k) (= m 0) (char=? k #\h))
      (let* ((pane (workbench-active-pane wb))
             (evs (pane-leaf-view pane))
             (len (buffer-byte-length (editor-view-buffer evs))))
        (editor-view-set-mark! evs 0)
        (editor-view-set-point! evs len)
        (workbench-bump-pane-draw! pane)
        (workbench-set-echo! wb "Marked whole buffer" 'info #f))
      #t)
     (else
      (workbench-set-echo! wb (format #f "C-x ~s is undefined" k) 'warning #f)
      #t))))

(define (workbench-handle-preview-key! wb ev)
  (cond
   ((not (key-event? ev)) #f)
   ((eq? (key-event-kind ev) 'release) #t)
   ;; Active minibuffer captures every keystroke.
   ((workbench-active-minibuffer wb)
    => (lambda (mb) (minibuffer-handle-key! wb mb ev)))
   ;; Active Help overlay closes on F1 / Esc / q / C-g.
   ((workbench-help-open? wb)
    (let ((k (key-event-key ev)))
      (if (or (eq? k 'f1) (eq? k 'escape) (key-ctrl? ev #\g)
              (and (char? k) (char=? k #\q) (= (key-event-mods ev) 0)))
          (begin
            (workbench-set-help-open?! wb #f)
            #t)
          #t)))
   ;; Pending C-x prefix chord.
   ((eq? (atomic-box-ref (wb-prefix-key-box wb)) 'ctrl-x)
    (handle-ctrl-x-chord! wb ev))
   ;; Start C-x prefix.
   ((key-ctrl? ev #\x)
    (atomic-box-set! (wb-prefix-key-box wb) 'ctrl-x)
    (workbench-set-echo! wb "C-x-" 'info #f)
    #t)
   ;; Global cancel / help / palette / eval / search / window chords.
   ((key-ctrl? ev #\g)
    (cancel-everything! wb))
   ((or (eq? (key-event-key ev) 'f1) (key-alt? ev #\?))
    (workbench-set-help-open?! wb #t)
    #t)
   ((key-alt? ev #\x)
    (prompt-command! wb)
    #t)
   ((key-alt? ev #\:)
    (prompt-eval-expr! wb)
    #t)
   ((key-alt? ev #\o)
    (workbench-other-window! wb)
    #t)
   ((key-alt? ev #\g)
    (prompt-goto-line! wb)
    #t)
   ((key-ctrl? ev #\s)
    (prompt-isearch! wb)
    #t)
   (else #f)))

(define (editor-kill-line! wb evs)
  (let* ((buf (editor-view-buffer evs))
         (rope (buffer-snapshot-rope (buffer-snapshot buf)))
         (pt (editor-view-point-offset evs))
         (len (rope-byte-length rope)))
    (when (< pt len)
      (let* ((row (call-with-values (lambda () (rope-byte->point rope pt))
                    (lambda (r _c) r)))
             (le (call-with-values (lambda () (rope-line-byte-range rope row))
                   (lambda (_s e) e)))
             (end-b (if (< pt le)
                        le
                        (min len (+ pt 1))))
             (killed (rope-slice->string rope pt end-b)))
        (push-kill-ring! wb killed)
        (buffer-delete! buf pt end-b)
        (editor-view-sync! evs)
        (editor-view-ensure-cursor-visible! evs)))))

(define (editor-kill-or-copy-region! wb evs delete?)
  (let ((sel (editor-view-selection-range evs)))
    (if (not sel)
        (workbench-set-echo! wb "No active region" 'info #f)
        (let* ((buf (editor-view-buffer evs))
               (rope (buffer-snapshot-rope (buffer-snapshot buf)))
               (txt (rope-slice->string rope (car sel) (cdr sel))))
          (push-kill-ring! wb txt)
          (if delete?
              (editor-view-delete-selection! evs)
              (begin
                (editor-view-clear-mark! evs)
                (workbench-set-echo! wb (format #f "Copied ~a chars" (string-length txt)) 'info #f)))))))

(define (workbench-handle-editor-key! wb leaf evs ev)
  (if (not (key-event? ev))
      #f
      (if (eq? (key-event-kind ev) 'release)
          #t
          (let ((k (key-event-key ev))
                (m (key-event-mods ev)))
            (define (done!)
              (workbench-bump-pane-draw! leaf)
              (workbench-notify-ui! wb)
              #t)
            (cond
             ;; Movement
             ((or (eq? k 'left) (key-ctrl? ev #\b))
              (editor-view-move-char! evs -1) (done!))
             ((or (eq? k 'right) (key-ctrl? ev #\f))
              (editor-view-move-char! evs 1) (done!))
             ((or (eq? k 'up) (key-ctrl? ev #\p))
              (editor-view-move-line! evs -1) (done!))
             ((or (eq? k 'down) (key-ctrl? ev #\n))
              (editor-view-move-line! evs 1) (done!))
             ((or (eq? k 'home) (key-ctrl? ev #\a))
              (editor-view-move-line-start! evs) (done!))
             ((or (eq? k 'end) (key-ctrl? ev #\e))
              (editor-view-move-line-end! evs) (done!))
             ((or (eq? k 'page-up) (key-alt? ev #\v))
              (editor-view-page-move! evs -1) (done!))
             ((or (eq? k 'page-down) (key-ctrl? ev #\v))
              (editor-view-page-move! evs 1) (done!))
             ((key-alt? ev #\<)
              (editor-view-move-buffer-start! evs) (done!))
             ((key-alt? ev #\>)
              (editor-view-move-buffer-end! evs) (done!))
             ;; Mark / Kill / Copy / Yank
             ((key-mark? ev)
              (editor-view-set-mark! evs)
              (workbench-set-echo! wb "Mark set" 'info #f)
              (done!))
             ((key-ctrl? ev #\w)
              (editor-kill-or-copy-region! wb evs #t) (done!))
             ((key-alt? ev #\w)
              (editor-kill-or-copy-region! wb evs #f) (done!))
             ((key-ctrl? ev #\k)
              (editor-kill-line! wb evs) (done!))
             ((key-ctrl? ev #\y)
              (let ((txt (kill-ring-top wb)))
                (if txt
                    (editor-view-insert! evs txt)
                    (workbench-set-echo! wb "Kill ring empty" 'info #f)))
              (done!))
             ;; Undo / Redo
             ((key-undo? ev)
              (if (editor-view-undo! evs)
                  (workbench-set-echo! wb "Undo!" 'info #f)
                  (workbench-set-echo! wb "No further undo information" 'info #f))
              (done!))
             ((key-redo? ev)
              (if (editor-view-redo! evs)
                  (workbench-set-echo! wb "Redo!" 'info #f)
                  (workbench-set-echo! wb "No further redo information" 'info #f))
              (done!))
             ;; Edits
             ((eq? k 'enter)
              (editor-view-newline! evs) (done!))
             ((eq? k 'tab)
              (editor-view-insert! evs "  ") (done!))
             ((or (eq? k 'backspace) (key-ctrl? ev #\h))
              (unless (editor-view-delete-selection! evs)
                (editor-view-backspace! evs))
              (done!))
             ((or (eq? k 'delete) (key-ctrl? ev #\d))
              (unless (editor-view-delete-selection! evs)
                (editor-view-delete-forward! evs))
              (done!))
             ;; Printable characters
             ((and (char? k)
                   (= (logand m (logior MOD_CTRL MOD_ALT MOD_SUPER)) 0))
              (when (editor-view-selection-range evs)
                (editor-view-delete-selection! evs))
              (editor-view-insert! evs (string k))
              (done!))
             (else #f))))))

(define (find-pane-at wb col row)
  (find (lambda (leaf)
          (let* ((bv (pane-leaf-bounds-vec leaf))
                 (x (vector-ref bv 0))
                 (y (vector-ref bv 1))
                 (w (vector-ref bv 2))
                 (h (vector-ref bv 3)))
            (and (>= col x) (< col (+ x w))
                 (>= row y) (< row (+ y h)))))
        (workbench-panes wb)))

(define (workbench-handle-event! wb ev)
  (cond
   ((key-event? ev)
    (or (workbench-handle-preview-key! wb ev)
        (let* ((leaf (workbench-active-pane wb))
               (evs (pane-leaf-view leaf)))
          (workbench-handle-editor-key! wb leaf evs ev))))
   ((paste-event? ev)
    (let ((txt (paste-event-text ev))
          (mb (workbench-active-minibuffer wb)))
      (cond
       (mb
        (let* ((clean (string-map (lambda (c) (if (char=? c #\newline) #\space c)) txt))
               (ci (mb-cursor-idx mb)))
          (set-mb-text! mb (string-insert-at (mb-text mb) ci clean))
          (set-mb-cursor-idx! mb (+ ci (string-length clean)))
          (bump-minibuffer-draw! wb)
          #t))
       (else
        (let* ((pane (workbench-active-pane wb))
               (evs (pane-leaf-view pane))
               (buf (editor-view-buffer evs))
               (pt (editor-view-point-offset evs))
               (blen (bytevector-length (string->utf8 txt))))
          (call-with-buffer-transaction
           buf
           (lambda ()
             (buffer-insert! buf pt txt))
           #:label 'paste)
          (editor-view-sync! evs)
          (editor-view-set-point! evs (+ pt blen))
          (workbench-bump-pane-draw! pane)
          (workbench-notify-ui! wb)
          #t)))))
   ((mouse-event? ev)
    (let* ((col (mouse-event-col ev))
           (row (mouse-event-row ev))
           (kind (mouse-event-kind ev))
           (hit (find-pane-at wb col row)))
      (cond
       ((not hit) #f)
       ((eq? kind 'wheel-up)
        (editor-view-scroll-by! (pane-leaf-view hit) -3)
        (workbench-bump-pane-draw! hit)
        (workbench-notify-ui! wb)
        #t)
       ((eq? kind 'wheel-down)
        (editor-view-scroll-by! (pane-leaf-view hit) 3)
        (workbench-bump-pane-draw! hit)
        (workbench-notify-ui! wb)
        #t)
       ((and (eq? kind 'press) (eq? (mouse-event-button ev) 'left))
        (focus-pane-leaf! wb hit)
        (let* ((bv (pane-leaf-bounds-vec hit))
               (lx (- col (vector-ref bv 0)))
               (ly (- row (vector-ref bv 1)))
               (evs (pane-leaf-view hit))
               (vp-h (editor-view-viewport-rows evs)))
          (when (and (>= ly 0) (< ly vp-h))
            (let* ((dsnap (display-map-snapshot (editor-view-display-map evs)))
                   (total (max 1 (display-snapshot-row-count dsnap)))
                   (target-row (max 0 (min (- total 1) (+ (editor-view-scroll-row evs) ly))))
                   (gw (editor-view-gutter-cols evs))
                   (target-col (max 0 (+ (editor-view-scroll-col evs) (max 0 (- lx gw)))))
                   (byte-off (display-point->buffer-byte dsnap (make-display-point target-row target-col))))
              (editor-view-set-point! evs byte-off)))
          (workbench-bump-pane-draw! hit)
          (workbench-notify-ui! wb)
          #t))
       (else #f))))
   (else #f)))

;;; ============================================================================
;;; 10. Composable Workbench UI (3-Phase Isolated)
;;; ============================================================================

(define-once %make-modeline-node (lambda () (make-layout-node #:tag 'pane-modeline)))
(define-once %make-echo-node     (lambda () (make-layout-node #:tag 'echo-bar)))
(define-once %make-minibuf-node  (lambda () (make-layout-node #:tag 'minibuffer-bar)))

(define %one-row-policy
  (lambda (_node c)
    (pack-size (if (constraints-has-bounded-w? c)
                   (constraints-max-w c)
                   (constraints-min-w c))
               (constrain-height c 1))))

(define (update-modeline-theme! node tok)
  (let ((rev (vector-ref tok 0))
        (ns  (vector-ref tok 1)))
    (unless (= rev (mns-rev ns))
      (set-mns-theme! ns (vector-ref tok 2))
      (set-mns-rev! ns rev)
      (layout-node-mark-draw-dirty! node))))

(define (update-bar-theme! node tok)
  (let ((rev (vector-ref tok 0))
        (ns  (vector-ref tok 1)))
    (unless (= rev (bns-rev ns))
      (set-bns-theme! ns (vector-ref tok 2))
      (set-bns-rev! ns rev)
      (layout-node-mark-draw-dirty! node))))

(define (make-modeline-state wb leaf entry evs init-theme)
  (let ((ns (%make-modeline-node-state init-theme 0 #f))
        (rev-box (make-atomic-box 0)))
    (set-mns-draw-fn!
     ns
     (lambda (_node surf cx cy w h)
       ;; Phase 3 Draw: read all volatile status states here so typing & cursor
       ;; motion incur +0 Phase-1 Recompose.
       (state-ref (pane-leaf-draw-epoch-state leaf))
       (state-ref (be-status-epoch-state entry))
       (let* ((saved-ver (state-ref (be-saved-ver-state entry)))
              (active? (eq? leaf (state-ref (wb-active-pane-state wb))))
              (theme (mns-theme ns))
              (face (theme-face theme (if active? 'status-active 'status-inactive))))
         (when (and (> w 0) (> h 0))
           (let* ((buf (editor-view-buffer evs))
                  (bsnap (buffer-snapshot buf))
                  (rope (buffer-snapshot-rope bsnap))
                  (pt (snapshot-resolve-anchor bsnap (editor-view-point-anchor evs)))
                  (line-col (call-with-values (lambda () (rope-byte->point rope pt))
                              (lambda (r c) (cons (+ r 1) (+ c 1)))))
                  (total-lines (max 1 (rope-line-count rope)))
                  (pct (min 100 (inexact->exact (round (* 100.0 (/ (car line-col) total-lines))))))
                  (dirty? (and (buffer-entry-path entry)
                               saved-ver
                               (not (= (buffer-snapshot-version bsnap) saved-ver))))
                  (eol (buffer-eol-style buf))
                  (left-str (format #f " ~a ~a~a (~a)~a"
                                    (if active? "●" "○")
                                    (buffer-name buf)
                                    (if dirty? " [+]" "")
                                    (buffer-entry-language-name entry)
                                    (if (eq? eol 'lf) "" (format #f " [~a]" eol))))
                  (right-str (format #f "Ln ~a, Col ~a  ~a% "
                                     (car line-col) (cdr line-col) pct)))
             (surface-fill-rect! surf cx cy w 1 32 face)
             (surface-draw-string! surf cx cy left-str face #:max-cols w)
             (let ((rw (safe-str-width right-str)))
               (when (> w (+ rw 2))
                 (surface-draw-string! surf (+ cx (- w rw)) cy right-str face #:max-cols rw))))))))
    (cons ns rev-box)))

(define-composable (PaneModeLine wb leaf entry evs)
  (let* ((theme (current-composition-local %local-theme))
         (pair (remember (wb leaf entry evs) (make-modeline-state wb leaf entry evs theme)))
         (ns (car pair))
         (rev-box (cdr pair))
         (tok (remember (theme ns) (vector (next-atomic-int! rev-box) ns theme))))
    (emit-node %make-modeline-node
               ((set-layout-node-measure-policy! %one-row-policy)
                (set-layout-node-draw-fn! (mns-draw-fn ns))
                (update-modeline-theme! tok)))))

(define-composable (PaneLeafView wb leaf)
  (let* ((entry (state-ref (pane-leaf-entry-state leaf)))
         (evs (state-ref (pane-leaf-view-state leaf)))
         (bv (pane-leaf-bounds-vec leaf))
         (col-mod (remember (leaf)
                    (modifier (fill-max-size)
                              (on-placed (lambda (x y w h)
                                           (vector-set! bv 0 x)
                                           (vector-set! bv 1 y)
                                           (vector-set! bv 2 w)
                                           (vector-set! bv 3 h)
                                           (editor-view-ensure-cursor-visible!
                                            (pane-leaf-view leaf)))))))
         (ed-mod (remember (modifier (weight 1.0) (fill-max-width))))
         (key-cb (remember (wb leaf evs)
                   (lambda (ev) (workbench-handle-editor-key! wb leaf evs ev)))))
    (Column #:modifier col-mod
            #:content
            (lambda ()
              (EditorSurface evs
                             #:modifier ed-mod
                             #:focus-id (pane-leaf-focus-id leaf)
                             #:on-key-event key-cb)
              (PaneModeLine wb leaf entry evs)))))

(define-composable (PaneTreeView wb node)
  (composable-if (pane-split? node)
    (SplitPane (lambda () (PaneTreeView wb (pane-split-first node)))
               (lambda () (PaneTreeView wb (pane-split-second node)))
               #:modifier (remember (fill-max-size))
               #:orientation (pane-split-orientation node)
               #:ratio (pane-split-ratio node))
    (with-key (pane-leaf-id node)
      (PaneLeafView wb node))))

(define (make-echo-bar-state wb init-theme)
  (let ((ns (%make-bar-node-state init-theme 0 #f))
        (rev-box (make-atomic-box 0)))
    (set-bns-draw-fn!
     ns
     (lambda (_node surf cx cy w h)
       (let* ((msg (state-ref (wb-echo-state wb)))
              (kind (state-ref (wb-echo-kind-state wb)))
              (theme (bns-theme ns))
              (def-face (theme-face theme 'default))
              (face (case kind
                      ((error) (theme-face theme 'error def-face))
                      ((warning) (theme-face theme 'warning def-face))
                      (else def-face))))
         (when (and (> w 0) (> h 0))
           (surface-fill-rect! surf cx cy w 1 32 def-face)
           (when (and (string? msg) (not (string-null? msg)))
             (surface-draw-string! surf cx cy msg face #:max-cols w))))))
    (cons ns rev-box)))

(define-composable (EchoBar wb)
  (let* ((theme (current-composition-local %local-theme))
         (pair (remember (wb) (make-echo-bar-state wb theme)))
         (ns (car pair))
         (rev-box (cdr pair))
         (tok (remember (theme ns) (vector (next-atomic-int! rev-box) ns theme))))
    (emit-node %make-echo-node
               ((set-layout-node-measure-policy! %one-row-policy)
                (set-layout-node-draw-fn! (bns-draw-fn ns))
                (update-bar-theme! tok)))))

(define (make-minibuffer-bar-state wb mb init-theme)
  (let ((ns (%make-bar-node-state init-theme 0 #f))
        (rev-box (make-atomic-box 0)))
    (set-bns-draw-fn!
     ns
     (lambda (_node surf cx cy w h)
       (state-ref (wb-minibuf-draw-state wb))
       (when (and (> w 0) (> h 0))
         (let* ((theme (bns-theme ns))
                (def-face (theme-face theme 'default))
                (prompt-face (theme-face theme 'minibuffer-prompt def-face))
                (dim-face (theme-face theme 'line-number def-face))
                (prompt (mb-prompt mb))
                (txt (mb-text mb))
                (ci (max 0 (min (string-length txt) (mb-cursor-idx mb))))
                (pw (safe-str-width prompt))
                (avail (max 1 (- w pw 1)))
                (pre (substring txt 0 ci))
                (pre-w (safe-str-width pre))
                (scroll-chars (if (< pre-w avail) 0 (max 0 (- ci (- avail 1)))))
                (vis-txt (substring txt scroll-chars (string-length txt)))
                (cursor-col (+ pw (safe-str-width (substring txt scroll-chars ci))))
                (cands (mb-completions mb)))
           (surface-fill-rect! surf cx cy w 1 32 def-face)
           (surface-draw-string! surf cx cy prompt prompt-face #:max-cols w)
           (when (> w pw)
             (surface-draw-string! surf (+ cx pw) cy vis-txt def-face #:max-cols avail))
           (when (and (pair? cands) (> (length cands) 1))
             (let* ((hint (format #f "  [~a/~a]" (+ (mb-comp-idx mb) 1) (length cands)))
                    (hw (safe-str-width hint)))
               (when (> w (+ pw (safe-str-width vis-txt) hw 1))
                 (surface-draw-string! surf (+ cx (- w hw)) cy hint dim-face #:max-cols hw))))
           ;; Override pane cursor to sit inside the active minibuffer input.
           (surface-set-cursor! surf cy (+ cx (min (- w 1) cursor-col))
                                #:visible? #t #:shape 'bar)))))
    (cons ns rev-box)))

(define-composable (MinibufferBar wb mb)
  (let* ((theme (current-composition-local %local-theme))
         (pair (remember (wb mb) (make-minibuffer-bar-state wb mb theme)))
         (ns (car pair))
         (rev-box (cdr pair))
         (tok (remember (theme ns) (vector (next-atomic-int! rev-box) ns theme))))
    (emit-node %make-minibuf-node
               ((set-layout-node-measure-policy! %one-row-policy)
                (set-layout-node-draw-fn! (bns-draw-fn ns))
                (update-bar-theme! tok)))))

(define-composable (EchoOrMinibufferView wb)
  (let ((mb (state-ref (wb-minibuf-active-state wb))))
    (composable-if mb
      (MinibufferBar wb mb)
      (EchoBar wb))))

(define-once %hide-cursor-draw-fn
  (lambda (surf _x _y _w _h)
    (surface-set-cursor! surf 0 0 #:visible? #f)))

(define-composable (HelpOverlayView wb)
  (let* ((theme (current-composition-local %local-theme))
         (def-face (theme-face theme 'default))
         (border-face (theme-face theme 'border-focused def-face))
         (title-face (theme-face theme 'minibuffer-prompt def-face))
         (dim-face (theme-face theme 'line-number def-face))
         (sock (workbench-socket-path wb))
         (box-mod (remember (def-face border-face)
                    (modifier (size-in #:min-w 56 #:max-w 68 #:min-h 16 #:max-h 21)
                              (draw-behind %hide-cursor-draw-fn)
                              (background def-face)
                              (border #:kind 'rounded #:style border-face)
                              (padding #:horizontal 2 #:vertical 1)))))
    (Overlay #:z-index 200
             #:content-alignment 'center
             #:content
             (lambda ()
               (Box #:modifier box-mod
                    #:content
                    (lambda ()
                      (Column #:content
                              (lambda ()
                                (Text "guixmacs -nw  Keybindings & Live Image" #:style title-face)
                                (Divider)
                                (Text "C-x C-f  Find file          C-x C-s  Save buffer")
                                (Text "C-x b    Switch buffer      C-x k    Kill buffer")
                                (Text "C-x 3    Split right        C-x 2    Split below")
                                (Text "C-x o    Other window       C-x 0/1  Close / Keep")
                                (Text "M-:      Eval Scheme        C-x C-e  Eval last sexp")
                                (Text "C-x e    Inline eval pill   M-x      Command palette")
                                (Text "C-s      I-search           M-g      Goto line")
                                (Text "C-SPC    Set mark           C-w/M-w  Kill / Copy")
                                (Text "C-k      Kill line          C-y      Yank")
                                (Text "C-/      Undo               M-/      Redo")
                                (Text "C-g      Cancel / Interrupt C-x C-c  Quit")
                                (Divider)
                                (Text (format #f "RPC Socket: ~a" (or sock "(disabled — use --listen)"))
                                      #:style dim-face)
                                (Text "Press F1, Esc, q, or C-g to close" #:style dim-face)))))))))

(define-composable (WorkbenchRoot wb)
  (let* ((tree (state-ref (wb-pane-tree-state wb)))
         (active-leaf (state-ref (wb-active-pane-state wb)))
         (help? (state-ref (wb-help-open-state wb)))
         (root-mod (remember (wb)
                     (modifier (fill-max-size)
                               (on-preview-key-event
                                (lambda (ev) (workbench-handle-preview-key! wb ev))))))
         (body-mod (remember (modifier (weight 1.0) (fill-max-width)))))
    ;; Ensure focus moves to active-leaf after ChangeList attaches new split panes.
    (side-effect
     (let ((hs (workbench-headless wb)))
       (when hs
         (false-if-exception
          (request-focus! (headless-focus-manager hs) (pane-leaf-focus-id active-leaf))))))
    (Column #:modifier root-mod
            #:content
            (lambda ()
              (Box #:modifier body-mod
                   #:content
                   (lambda ()
                     (PaneTreeView wb tree)
                     (composable-if help?
                       (HelpOverlayView wb))))
              (EchoOrMinibufferView wb)))))

;;; ============================================================================
;;; 11. Constructor, Disposal, Introspection & M0.5 RPC Handlers
;;; ============================================================================

(define (workbench-status-alist wb)
  (let* ((hs (workbench-headless wb))
         (cur-entry (workbench-current-entry wb))
         (cur-buf (buffer-entry-buffer cur-entry)))
    `((width . ,(if hs (headless-width hs) 80))
      (height . ,(if hs (headless-height hs) 24))
      (theme . ,(ui-theme-name (workbench-theme wb)))
      (active-buffer . ,(buffer-name cur-buf))
      (active-buffer-modified? . ,(buffer-entry-modified? cur-entry))
      (buffer-count . ,(length (workbench-buffers wb)))
      (pane-count . ,(length (workbench-panes wb)))
      (echo . ,(workbench-echo-text wb))
      (minibuffer-active? . ,(workbench-minibuffer-active? wb))
      (help-open? . ,(workbench-help-open? wb))
      (socket-path . ,(workbench-socket-path wb)))))

(define (workbench-screen-lines wb)
  (let ((hs (workbench-headless wb)))
    (if hs
        (headless-lines hs #:trim-trailing? #t)
        '())))

(define (ensure-workbench-describer!)
  (when (eq? (atomic-box-compare-and-swap! %describer-registered-box #f #t) #f)
    (register-describer!
     'guixmacs:tty-workbench tty-workbench?
     (lambda (img val ref)
       (without-read-observation
        (lambda ()
          (let* ((st (workbench-status-alist val))
                 (cur-buf (workbench-current-buffer val))
                 (cur-view (workbench-current-view val))
                 (lines (map (lambda (s) (truncate-string s 120))
                             (workbench-screen-lines val)))
                 (slots (list (cons 'image (image-register-object! img (workbench-image val)))
                              (cons 'active-buffer (image-register-object! img cur-buf))
                              (cons 'active-view (image-register-object! img cur-view))
                              (cons 'buffers (image-register-object! img (workbench-buffers val)))
                              (cons 'panes (image-register-object! img (workbench-panes val))))))
            (make-description
             'tty-workbench
             (format #f "<tty-workbench panes=~a buffers=~a active=~s theme=~a>"
                     (assq-ref st 'pane-count)
                     (assq-ref st 'buffer-count)
                     (assq-ref st 'active-buffer)
                     (assq-ref st 'theme))
             #:object-ref ref
             #:slots (if (workbench-session val)
                         (cons (cons 'session (image-register-object! img (workbench-session val)))
                               slots)
                         slots)
             #:meta (cons (cons 'screen-lines (if (> (length lines) 24) (take lines 24) lines))
                          st))))))
     #:priority 100)))

(define (register-workbench-rpc-handlers! reg wb)
  (register-rpc-method!
   'editor/status
   (lambda (_ctx _params)
     (ok (workbench-status-alist wb)))
   #:registry reg
   #:mode 'sync
   #:doc "Return live status of the running guixmacs -nw workbench.")
  (register-rpc-method!
   'editor/screenshot
   (lambda (_ctx _params)
     (let ((hs (workbench-headless wb)))
       (if (not hs)
           (err (make-rpc-error RPC_ERR_INTERNAL "no active terminal session"))
           (ok `((width . ,(headless-width hs))
                 (height . ,(headless-height hs))
                 (cursor . ,(headless-cursor hs))
                 (lines . ,(headless-lines hs #:trim-trailing? #t)))))))
   #:registry reg
   #:mode 'sync
   #:doc "Capture current rendered screen lines and cursor from the running -nw workbench.")
  (register-rpc-method!
   'editor/message
   (lambda (_ctx params)
     (let ((txt (assq-ref params 'text)))
       (if (not (string? txt))
           (err (make-rpc-error RPC_ERR_INVALID_PARAMS "editor/message requires string param 'text"))
           (begin
             (workbench-message! wb "~a" txt)
             (ok `((echo . ,txt)))))))
   #:registry reg
   #:mode 'sync
   #:doc "Display a message in the echo area and *messages* buffer."
   #:params '((text #t "Message text")))
  (register-rpc-method!
   'editor/set-theme
   (lambda (_ctx params)
     (let* ((raw (assq-ref params 'theme))
            (name (cond
                   ((eq? raw 'dark) 'dark)
                   ((eq? raw 'light) 'light)
                   ((and (string? raw) (parse-theme-name raw)) => (lambda (s) s))
                   (else #f))))
       (if (not name)
           (err (make-rpc-error RPC_ERR_INVALID_PARAMS "editor/set-theme requires 'theme dark|light"))
           (begin
             (workbench-set-theme! wb name)
             (ok `((theme . ,(ui-theme-name (workbench-theme wb)))))))))
   #:registry reg
   #:mode 'sync
   #:doc "Switch the running -nw workbench theme between dark and light."
   #:params '((theme #t "Theme name: dark or light")))
  (register-rpc-method!
   'editor/open-file
   (lambda (_ctx params)
     (let ((path (assq-ref params 'path))
           (ln (assq-ref params 'line))
           (cl (assq-ref params 'col)))
       (if (not (nul-free-string? path))
           (err (make-rpc-error RPC_ERR_INVALID_PARAMS "editor/open-file requires string param 'path"))
           (let ((res (workbench-open-file! wb path
                                            #:line (and (exact-pos-int? ln) ln)
                                            #:col (and (exact-pos-int? cl) cl))))
             (if (ok? res)
                 (ok `((buffer . ,(buffer-name (buffer-entry-buffer (ok-value res))))))
                 res)))))
   #:registry reg
   #:mode 'sync
   #:doc "Open a file into the active pane of the running -nw workbench."
   #:params '((path #t "File path")
              (line #f "Optional 1-based line")
              (col #f "Optional 1-based column")))
  (register-rpc-method!
   'editor/quit
   (lambda (_ctx _params)
     (request-quit-workbench! wb)
     (ok '((quitting . #t))))
   #:registry reg
   #:mode 'sync
   #:doc "Request clean shutdown of the running -nw workbench."))

(define* (make-tty-workbench #:key (image #f) (pool #f) (theme %dark-theme))
  (ensure-workbench-describer!)
  (let* ((img (or image (make-live-image)))
         (th (resolve-theme-obj theme))
         (scratch-buf (make-buffer %scratch-welcome-text #:name "*scratch*"))
         (msg-buf (make-buffer ";;; guixmacs *messages*\n" #:name "*messages*"))
         (wb (%make-tty-workbench
              img
              pool
              (make-atomic-box #f)
              (make-atomic-box #f)
              (make-atomic-box #f)
              (make-atomic-box '())
              #f
              #f
              (make-state #f #:policy %referential-equality-policy)
              (make-state #f #:policy %referential-equality-policy)
              (make-atomic-box 0)
              (make-atomic-box #f)
              (make-state "guixmacs ready — M-x commands, F1 help, C-x C-c quit")
              (make-state 'info)
              (make-state #f #:policy %referential-equality-policy)
              (make-state 0)
              (make-state #f)
              (make-atomic-box th)
              (make-atomic-box '())
              (make-hash-table 32)
              (make-hash-table 8)
              (make-atomic-box #f)
              (make-atomic-box #f)
              (make-atomic-box #f)))
         (scratch-entry (make-buffer-entry wb scratch-buf #f 'scheme #f))
         (msg-entry (make-buffer-entry wb msg-buf #f #f #f))
         (initial-leaf (make-pane-leaf-for-entry wb scratch-entry)))
    ;; Place *scratch* point at end of `(+ 20 22)' for instant C-x C-e / C-x e!
    (editor-view-set-point! (pane-leaf-view initial-leaf) (buffer-byte-length scratch-buf))
    (register-buffer-entry! wb scratch-entry)
    (register-buffer-entry! wb msg-entry)
    (let ((st-wb (%make-tty-workbench
                  img pool
                  (wb-tty-sess-box wb)
                  (wb-headless-box wb)
                  (wb-server-box wb)
                  (wb-buffers-box wb)
                  scratch-entry
                  msg-entry
                  (make-state initial-leaf #:policy %referential-equality-policy)
                  (make-state initial-leaf #:policy %referential-equality-policy)
                  (wb-next-pane-id-box wb)
                  (wb-prefix-key-box wb)
                  (wb-echo-state wb)
                  (wb-echo-kind-state wb)
                  (wb-minibuf-active-state wb)
                  (wb-minibuf-draw-state wb)
                  (wb-help-open-state wb)
                  (wb-theme-box wb)
                  (wb-kill-ring-box wb)
                  (wb-commands-ht wb)
                  (wb-history-ht wb)
                  (wb-active-eval-box wb)
                  (wb-quit-requested-box wb)
                  (wb-disposed-box wb))))
      ;; Re-attach syntax callback onto st-wb so async reparses hit real pane tree.
      (let ((sbuf (buffer-entry-buffer scratch-entry)))
        (when (buffer-syntax-fiber-running? sbuf)
          (stop-buffer-syntax-fiber! sbuf))
        (when (false-if-exception (current-scheduler))
          (when (buffer-language sbuf)
            (false-if-exception
             (start-buffer-syntax-fiber!
              sbuf
              #:debounce-ms 15
              #:on-parse (lambda (_ver _tree _changed)
                           (workbench-notify-buffer-syntax! st-wb sbuf)))))))
      (register-default-commands! st-wb)
      st-wb)))

(define (workbench-dispose! wb)
  (when (eq? (atomic-box-compare-and-swap! (wb-disposed-box wb) #f #t) #f)
    (let ((ev-h (atomic-box-swap! (wb-active-eval-box wb) #f)))
      (when ev-h
        (false-if-exception (eval-handle-interrupt! ev-h))))
    (for-each (lambda (e)
                (false-if-exception (stop-buffer-syntax-fiber! (buffer-entry-buffer e))))
              (workbench-buffers wb)))
  #t)

(define (install-user-bindings! wb)
  (let ((mod (resolve-module '(guile-user))))
    (module-define! mod 'current-workbench current-workbench)
    (module-define! mod 'workbench-message! workbench-message!)
    (module-define! mod 'workbench-open-file! workbench-open-file!)
    (module-define! mod 'workbench-save-buffer! workbench-save-buffer!)
    (module-define! mod 'workbench-switch-buffer! workbench-switch-buffer!)
    (module-define! mod 'workbench-split! workbench-split!)
    (module-define! mod 'workbench-other-window! workbench-other-window!)
    (module-define! mod 'workbench-delete-window! workbench-delete-window!)
    (module-define! mod 'workbench-delete-other-windows! workbench-delete-other-windows!)
    (module-define! mod 'workbench-set-theme! workbench-set-theme!)
    (module-define! mod 'workbench-toggle-theme! workbench-toggle-theme!)
    (module-define! mod 'workbench-register-command! workbench-register-command!)
    (module-define! mod 'workbench-screen-lines workbench-screen-lines)
    (module-define! mod 'workbench-status-alist workbench-status-alist)
    (atomic-box-set! %current-workbench-box wb)))

;;; ============================================================================
;;; 12. Full Fibers Supervised Runner (`run-tty-workbench')
;;; ============================================================================

(define* (run-tty-workbench #:key
                            (tty-target #f)
                            (socket-path #f)
                            (listen? #f)
                            (theme 'dark)
                            (eval-exprs '())
                            (file-specs '()))
  "Launch the interactive Compose -nw terminal editor workbench under Fibers,
co-hosting M0 <io-pool>, <signal-watcher>, M0.5 <live-image>, optional
<repl-server> Unix-socket RPC, and <tty-session>. Returns integer exit code."
  (let ((exit-code 0)
        (resolved-theme (resolve-theme-obj theme)))
    (run-fibers
     (lambda ()
       (let ((pool #f)
             (wb #f)
             (srv #f)
             (watcher #f)
             (sess #f))
         (call-with-eval-cleanup
           (lambda ()
             (when sess
               (false-if-exception (tty-session-stop! sess)))
             (when wb
               (false-if-exception (workbench-dispose! wb)))
             (when srv
               (false-if-exception (stop-repl-server! srv))
               (false-if-exception (perform-operation (repl-server-stopped-operation srv))))
             (when watcher
               (false-if-exception (close-signal-watcher! watcher)))
             (when pool
               (false-if-exception (stop-io-pool! pool)))
             (atomic-box-set! %current-workbench-box #f))
           (lambda ()
             (with-exception-handler
               (lambda (ex)
                 (format (current-error-port)
                         "guixmacs -nw: fatal error: ~a~%"
                         (if (exception-with-message? ex)
                             (exception-message ex)
                             (safe-value-repr ex #:max-width 200)))
                 (set! exit-code 1)
                 #f)
               (lambda ()
                 (let ((pool-res (start-io-pool #:threads 2)))
                   (when (ok? pool-res)
                     (set! pool (ok-value pool-res))))
                 (let ((img (make-live-image)))
                   (set! wb (make-tty-workbench #:image img
                                                #:pool pool
                                                #:theme resolved-theme))
                   (install-user-bindings! wb)
                   ;; Open requested CLI files; active pane displays the first one.
                   (when (pair? file-specs)
                     (let ((first-entry #f)
                           (first-spec (car file-specs)))
                       (for-each
                        (lambda (spec)
                          (let ((r (workbench-open-file! wb (car spec)
                                                         #:line (cadr spec)
                                                         #:col (caddr spec))))
                            (when (and (not first-entry) (ok? r))
                              (set! first-entry (ok-value r)))))
                        file-specs)
                       (when first-entry
                         (let ((evs (set-pane-entry! (workbench-active-pane wb) first-entry)))
                           (when (cadr first-spec)
                             (goto-line-col! evs (cadr first-spec) (caddr first-spec)))))))
                   (let ((sw-res (make-signal-watcher (list GM_SIGINT GM_SIGTERM GM_SIGHUP))))
                     (when (ok? sw-res)
                       (set! watcher (ok-value sw-res))))
                   ;; Co-host M0.5 <repl-server> when --listen or --socket is specified.
                   (let ((srv-ok? #t))
                     (when (or listen? socket-path)
                       (let* ((sock (or socket-path (default-repl-socket-path)))
                              (reg (make-builtin-rpc-registry))
                              (_ (register-workbench-rpc-handlers! reg wb))
                              (sres (start-repl-server #:image img
                                                       #:socket-path sock
                                                       #:registry reg)))
                         (if (ok? sres)
                             (begin
                               (set! srv (ok-value sres))
                               (atomic-box-set! (wb-server-box wb) srv)
                               (workbench-message! wb "RPC listening on ~a — F1 help, C-x C-c quit"
                                                   (repl-server-socket-path srv)))
                             (begin
                               (format (current-error-port)
                                       "guixmacs -nw: failed to listen on ~a: ~a~%"
                                       sock
                                       (if (kernel-error? (err-error sres))
                                           (kernel-error-message (err-error sres))
                                           (format #f "~s" (err-error sres))))
                               (set! srv-ok? #f)
                               (set! exit-code 1)))))
                     (when srv-ok?
                       (let ((tres (start-tty-session
                                    (lambda () (WorkbenchRoot wb))
                                    #:tty-target tty-target
                                    #:theme resolved-theme
                                    #:tab-focus-navigation? #f
                                    #:on-event (lambda (ev) (workbench-handle-event! wb ev)))))
                         (if (err? tres)
                             (begin
                               (format (current-error-port)
                                       "guixmacs -nw: failed to open terminal: ~a~%"
                                       (if (kernel-error? (err-error tres))
                                           (kernel-error-message (err-error tres))
                                           (format #f "~s" (err-error tres))))
                               (set! exit-code 1))
                             (begin
                               (set! sess (ok-value tres))
                               (atomic-box-set! (wb-tty-sess-box wb) sess)
                               (atomic-box-set! (wb-headless-box wb) (tty-session-headless sess))
                               (let ((hs (tty-session-headless sess)))
                                 (false-if-exception
                                  (request-focus! (headless-focus-manager hs)
                                                  (pane-leaf-focus-id (workbench-active-pane wb)))))
                               ;; Run any --eval EXPR arguments against the live workbench.
                               (for-each
                                (lambda (expr)
                                  (image-eval-region img expr
                                                     #:module '(guile-user)
                                                     #:filename "<--eval>"
                                                     #:capture-output? #t))
                                eval-exprs)
                               (workbench-notify-ui! wb)
                               (let ((ev (if watcher
                                             (perform-operation
                                              (choice-operation
                                               (wrap-operation (tty-session-stopped-operation sess)
                                                               (lambda (_val) 'tty-stopped))
                                               (wrap-operation (signal-watcher-operation watcher)
                                                               (lambda (_sig) 'signal))))
                                             (begin
                                               (perform-operation (tty-session-stopped-operation sess))
                                               'tty-stopped))))
                                 (when (eq? ev 'signal)
                                   (tty-session-request-stop! sess)
                                   (tty-session-wait sess))
                                 (let ((serr (tty-session-error sess)))
                                   (when serr
                                     (format (current-error-port)
                                             "guixmacs -nw: session error: ~a~%"
                                             (if (exception-with-message? serr)
                                                 (exception-message serr)
                                                 (safe-value-repr serr #:max-width 200)))
                                     (set! exit-code 1))))))))))))
               #:unwind? #t))))
     #:drain? #f)
    exit-code))
