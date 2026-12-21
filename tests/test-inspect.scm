;;; guixmacs --- SRFI-64 unit & introspection test suite for (guixmacs inspect)
;;; SPDX-License-Identifier: GPL-3.0-or-later

(use-modules (srfi srfi-64)
             (srfi srfi-1)
             (srfi srfi-9)
             (srfi srfi-9 gnu)
             (rnrs bytevectors)
             (ice-9 atomic)
             (ice-9 exceptions)
             (ice-9 ports)
             (guixmacs kernel raw)
             (guixmacs result)
             (guixmacs utf8)
             (guixmacs env)
             (guixmacs contracts)
             (guixmacs kernel reactor)
             (guixmacs kernel pool)
             (guixmacs kernel pty)
             (guixmacs image)
             (guixmacs inspect)
             (fibers))

;;; --- Clean SRFI-64 runner (no *.log files in CWD, explicit exit status) ---

(define (make-clean-runner)
  (let ((r (test-runner-null)))
    (test-runner-on-group-begin!
     r
     (lambda (_runner suite-name _count)
       (format #t "[GROUP] ~a~%" suite-name)))
    (test-runner-on-test-end!
     r
     (lambda (runner)
       (let ((kind (test-result-kind runner)))
         (when (memq kind '(fail xpass))
           (format (current-error-port)
                   "[~a] ~a: ~s~%"
                   (string-upcase (symbol->string kind))
                   (test-runner-test-name runner)
                   (test-result-alist runner))))))
    (test-runner-on-final!
     r
     (lambda (runner)
       (format #t "SRFI-64 summary: ~a passed, ~a failed, ~a xpass, ~a skipped~%"
               (test-runner-pass-count runner)
               (test-runner-fail-count runner)
               (test-runner-xpass-count runner)
               (test-runner-skip-count runner))))
    r))

(test-runner-factory make-clean-runner)

;;; --- Helpers ---

(define (raises-assertion? thunk)
  (with-exception-handler
    (lambda (ex)
      (and (error? ex)
           (assertion-failure? ex)
           (exception-with-message? ex)))
    (lambda ()
      (thunk)
      #f)
    #:unwind? #t))

(define (make-temp-dir prefix)
  (let ((dir (format #f "/tmp/~a-~a-~a" prefix (getpid) (monotonic-ns))))
    (mkdir dir #o700)
    dir))

(define (rm-rf-temp! path)
  (when (file-exists? path)
    (let ((st (false-if-exception (lstat path))))
      (when st
        (if (eq? (stat:type st) 'directory)
            (let ((d (opendir path)))
              (let loop ()
                (let ((entry (readdir d)))
                  (unless (eof-object? entry)
                    (unless (or (string=? entry ".") (string=? entry ".."))
                      (rm-rf-temp! (string-append path "/" entry)))
                    (loop))))
              (closedir d)
              (false-if-exception (rmdir path)))
            (false-if-exception (delete-file path)))))))

(define (write-text-file path content)
  (call-with-output-file path
    (lambda (p)
      (set-port-encoding! p "UTF-8")
      (display content p))))

(define (wire-roundtrip datum)
  (let ((s (call-with-output-string (lambda (p) (write datum p)))))
    (call-with-input-string s read)))

;;; ============================================================================
;;; Suite start
;;; ============================================================================

(test-begin "guixmacs-inspect")

;;; --- Group 1: describe-procedure (core.go, live-eval, primitive, closure) ---

(test-group "describe-procedure"
  (let ((img (make-live-image)))
    ;; Compiled core.go procedure with docstring & exact source location
    (let ((d (describe-procedure img close-fd!)))
      (test-equal "close-fd! kind" 'procedure (description-kind d))
      (test-equal "close-fd! name" 'close-fd! (description-name d))
      (test-assert "close-fd! has doc"
                   (and (string? (description-doc d))
                        (string-contains (description-doc d) "close-fdes")))
      (test-assert "close-fd! has signature" (pair? (description-signature d)))
      (let ((loc (description-source d)))
        (test-assert "close-fd! has source-loc" (source-loc? loc))
        (test-equal "close-fd! source filename"
                    "guixmacs/kernel/reactor.scm"
                    (source-loc-filename loc))
        (test-assert "close-fd! 1-based line >= 100"
                     (and (integer? (source-loc-line loc))
                          (>= (source-loc-line loc) 100)))))

    ;; Live image-eval-region procedure with virtual file/line/col
    (let* ((mod (make-fresh-user-module))
           (_ (image-eval-region
               img
               "(define (live-scale k x)\n  \"Scales X by K.\"\n  (* k x))\n"
               #:module mod
               #:filename "virtual/scale.scm"
               #:line 25
               #:col 3))
           (d (describe-procedure img (module-ref mod 'live-scale))))
      (test-equal "live-scale name" 'live-scale (description-name d))
      (test-equal "live-scale doc" "Scales X by K." (description-doc d))
      (let ((loc (description-source d)))
        (test-equal "live-scale filename" "virtual/scale.scm" (source-loc-filename loc))
        ;; 0-based port line 25 -> 1-based source-loc line 26
        (test-equal "live-scale 1-based line" 26 (source-loc-line loc))
        (test-equal "live-scale col" 3 (source-loc-col loc))))

    ;; C primitive
    (let ((d (describe-procedure img car)))
      (test-equal "car kind" 'procedure (description-kind d))
      (test-assert "car signature present" (pair? (description-signature d)))
      (test-equal "car source is #f" #f (description-source d)))

    ;; Compiled closure (via image-eval-region) with captured free variable slot
    (let* ((cmod (make-fresh-user-module))
           (cres (image-eval-region
                  img
                  "(define (make-adder k) (lambda (x) (+ x k)))\n(make-adder 987654)\n"
                  #:module cmod
                  #:filename "virtual/closure.scm"))
           (fn (car (eval-outcome-values (ok-value cres))))
           (d (describe-procedure img fn)))
      (test-assert "closure has free-variable slots" (pair? (description-slots d)))
      (test-assert "closure captured secret resolves via image-object-ref"
                   (any (lambda (slot)
                          (let ((id (object-ref-id (cdr slot))))
                            (and id (equal? (image-object-ref img id) (ok 987654)))))
                        (description-slots d))))))

;;; --- Group 2: describe-macro ---

(test-group "describe-macro"
  (let ((img (make-live-image)))
    ;; Core.go macro define-contract
    (let* ((cmod (resolve-module '(guixmacs contracts)))
           (mac (module-ref cmod 'define-contract))
           (d (describe-macro img mac)))
      (test-equal "define-contract kind" 'macro (description-kind d))
      (test-equal "define-contract name" 'define-contract (description-name d))
      (test-assert "define-contract has transformer slot"
                   (pair? (assq 'transformer (description-slots d))))
      (let ((loc (description-source d)))
        (test-assert "define-contract has source-loc" (source-loc? loc))
        (test-equal "define-contract filename"
                    "guixmacs/contracts.scm"
                    (source-loc-filename loc))))

    ;; Live-eval'd macro
    (let* ((mod (make-fresh-user-module))
           (_ (image-eval-region
               img
               "(define-syntax my-inc\n  (syntax-rules ()\n    ((_ x) (+ x 1))))\n"
               #:module mod
               #:filename "virtual/mac.scm"
               #:line 9))
           (d (describe-macro img (module-ref mod 'my-inc))))
      (test-equal "live macro kind" 'macro (description-kind d))
      (test-equal "live macro name" 'my-inc (description-name d)))))

;;; --- Group 3: describe-symbol (local, exported, imported, unbound) ---

(test-group "describe-symbol"
  (let* ((img (make-live-image))
         (mod (make-fresh-user-module)))
    (image-eval-region
     img
     "(use-modules (guixmacs kernel reactor))\n(define local-helper (lambda (n) (* n 2)))\n"
     #:module mod)

    ;; Local symbol
    (let ((r (describe-symbol img 'local-helper #:module mod)))
      (test-assert "local symbol ok" (ok? r))
      (let ((d (ok-value r)))
        (test-equal "local kind" 'procedure (description-kind d))
        (test-equal "local name" 'local-helper (description-name d))
        (test-equal "binding-scope local" 'local (assq-ref (description-meta d) 'binding-scope))))

    ;; Imported symbol resolves exact defining module (guixmacs kernel reactor)
    (let ((r (describe-symbol img 'close-fd! #:module mod)))
      (test-assert "imported symbol ok" (ok? r))
      (let ((d (ok-value r)))
        (test-equal "imported name" 'close-fd! (description-name d))
        (test-equal "defining module" '(guixmacs kernel reactor) (description-module-name d))
        (test-equal "binding-scope imported" 'imported (assq-ref (description-meta d) 'binding-scope))
        (test-equal "exported? #t" #t (assq-ref (description-meta d) 'exported?))
        (test-assert "source loc present" (source-loc? (description-source d)))))

    ;; Exported symbol queried directly in its defining module
    (let ((r (describe-symbol img 'image-eval-region #:module '(guixmacs image))))
      (test-assert "exported symbol in own module ok" (ok? r))
      (let ((d (ok-value r)))
        (test-equal "own module binding-scope" 'local (assq-ref (description-meta d) 'binding-scope))
        (test-equal "own module exported?" #t (assq-ref (description-meta d) 'exported?))))

    ;; Unbound symbol returns err GM_ENOENT
    (let ((r (describe-symbol img 'gm-definitely-not-bound-xyz #:module mod)))
      (test-assert "unbound symbol is err" (err? r))
      (test-equal "unbound errno ENOENT" GM_ENOENT (kernel-error-errno (err-error r))))))

;;; --- Group 4: describe-module ---

(test-group "describe-module"
  (let ((img (make-live-image)))
    (let ((r (describe-module img '(guixmacs kernel reactor))))
      (test-assert "describe-module reactor ok" (ok? r))
      (let* ((d (ok-value r))
             (meta (description-meta d)))
        (test-equal "module kind" 'module (description-kind d))
        (test-equal "module name" '(guixmacs kernel reactor) (description-name d))
        (test-assert "exports contains close-fd!" (memq 'close-fd! (assq-ref meta 'exports)))
        (test-assert "procedures contains close-fd!" (memq 'close-fd! (assq-ref meta 'procedures)))
        (test-assert "uses non-empty" (pair? (assq-ref meta 'uses)))
        (test-assert "has slots" (pair? (description-slots d)))))

    ;; Passing a module object directly works via both describe-module and describe
    (let* ((mod (resolve-module '(guixmacs image)))
           (r (describe-module img mod))
           (d2 (describe img mod)))
      (test-assert "describe-module on module obj ok" (ok? r))
      (test-equal "describe on module obj kind" 'module (description-kind d2))
      (test-equal "describe on module obj name" '(guixmacs image) (description-name d2)))

    ;; Unloaded module returns err GM_ENOENT
    (let ((r (describe-module img '(gm-never-loaded-xyz foo))))
      (test-assert "unloaded module is err" (err? r))
      (test-equal "unloaded errno ENOENT" GM_ENOENT (kernel-error-errno (err-error r))))))

;;; --- Group 5: Generic SRFI-9 records & M0/M0.5 built-in custom describers ---

(define-record-type <sample-box>
  (make-sample-box title count)
  sample-box?
  (title sample-box-title)
  (count sample-box-count))

(define-contract <test-inspect-contract>
  (ping x)
  (pong x y))

(define-wire-schema %test-inspect-wire 2
  (hello (client #t #f) (note #f "hi")))

(test-group "records-and-builtin-describers"
  (let ((img (make-live-image)))
    ;; Generic SRFI-9 record
    (let* ((b (make-sample-box "hello" 42))
           (d (describe img b)))
      (test-equal "generic record kind" 'record (description-kind d))
      (test-equal "generic record name" '<sample-box> (description-name d))
      (test-equal "generic record signature" '(title count) (description-signature d))
      (test-equal "generic record slot count" 2 (length (description-slots d))))

    ;; Contract & wire-schema
    (let ((dc (describe img <test-inspect-contract>))
          (dw (describe img %test-inspect-wire)))
      (test-equal "contract kind" 'contract (description-kind dc))
      (test-equal "contract ops" '(ping pong) (assq-ref (description-meta dc) 'operations))
      (test-equal "wire-schema kind" 'wire-schema (description-kind dw))
      (test-equal "wire-schema version" 2 (assq-ref (description-meta dw) 'version))
      (test-equal "wire-schema tags" '(hello) (assq-ref (description-meta dw) 'tags)))

    ;; os-path, utf8-decoder, ok/err, runtime-env, live-image
    (let ((dp (describe img (string->os-path "/tmp/demo")))
          (dd (describe img (make-utf8-decoder #:mode 'strict)))
          (dok (describe img (ok 123)))
          (derr (describe img (err (make-kernel-error 'op GM_ENOENT "missing"))))
          (denv (describe img (detect-runtime-env)))
          (dimg (describe-image img)))
      (test-equal "os-path kind" 'os-path (description-kind dp))
      (test-equal "os-path display" "/tmp/demo" (assq-ref (description-meta dp) 'display))
      (test-equal "utf8-decoder kind" 'utf8-decoder (description-kind dd))
      (test-equal "utf8-decoder mode" 'strict (assq-ref (description-meta dd) 'mode))
      (test-equal "ok kind" 'ok (description-kind dok))
      (test-equal "err kind" 'err (description-kind derr))
      (test-equal "runtime-env kind" 'runtime-env (description-kind denv))
      (test-equal "live-image kind" 'image (description-kind dimg))
      (test-assert "live-image lists guixmacs modules"
                   (member '(guixmacs inspect)
                           (assq-ref (description-meta dimg) 'guixmacs-modules))))

    ;; Kernel resources (<event-signal>, <io-pool>, <pty>) inside Fibers
    (run-fibers
     (lambda ()
       (call-with-event-signal
        (lambda (ev)
          (let ((dev (describe img ev)))
            (test-equal "event-signal kind" 'event-signal (description-kind dev))
            (test-equal "event-signal open?" #t (assq-ref (description-meta dev) 'open?)))))
       (with-io-pool
        (lambda (pool)
          (let ((dpool (describe img pool)))
            (test-equal "io-pool kind" 'io-pool (description-kind dpool)))))
       (call-with-pty
        '("/bin/sh" "-c" "exit 0")
        (lambda (pty)
          (let ((dpty (describe img pty)))
            (test-equal "pty kind" 'pty (description-kind dpty))
            (test-assert "pty pid positive" (> (assq-ref (description-meta dpty) 'pid) 0)))
          (pty-wait pty))))
     #:parallelism 1 #:hz 0)))

;;; --- Group 6: Drill-down inspection (describe-object, inspect-slot, inspect-path) ---

(test-group "drill-down-inspection"
  (let* ((img (make-live-image))
         (mod (make-fresh-user-module))
         (res (image-eval-region
               img
               "(define (drill-inner x) (+ x \"bad\"))\n(define (drill-outer y)\n  (let ((needle (+ y 54314)))\n    (+ needle (drill-inner y))))\n(drill-outer 7)\n"
               #:module mod
               #:filename "drill.scm"
               #:line 10)))
    (test-assert "eval produced error" (err? res))
    (let* ((err-obj (err-error res))
           (err-ref (image-register-object! img err-obj))
           (err-id (object-ref-id err-ref))
           (d-err (result-unwrap! (describe-object img err-id))))
      (test-equal "eval-error kind" 'eval-error (description-kind d-err))
      ;; Drill into frames list via inspect-slot
      (let ((frames-desc (result-unwrap! (inspect-slot img err-id 'frames))))
        (test-equal "frames slot is pair" 'pair (description-kind frames-desc))
        (test-assert "frames has elements" (pair? (description-slots frames-desc))))
      ;; Find the frame index holding `needle' and drill with inspect-path!
      (let* ((frames (eval-error-frames err-obj))
             (hit-idx (list-index
                       (lambda (fr)
                         (any (lambda (b)
                                (let ((id (object-ref-id (cdr b))))
                                  (and id (equal? (image-object-ref img id) (ok 54321)))))
                              (stack-frame-bindings fr)))
                       frames)))
        (test-assert "found frame with needle 54321" (integer? hit-idx))
        (let* ((frame-desc (result-unwrap! (inspect-path img err-id (list 'frames hit-idx))))
               (local-label (car (find (lambda (s)
                                         (let ((id (object-ref-id (cdr s))))
                                           (and id (equal? (image-object-ref img id) (ok 54321)))))
                                       (description-slots frame-desc))))
               (val-desc (result-unwrap! (inspect-path img err-id (list 'frames hit-idx local-label)))))
          (test-equal "drilled stack-frame kind" 'stack-frame (description-kind frame-desc))
          (test-equal "drilled local kind" 'number (description-kind val-desc))
          (test-equal "drilled local summary" "number: 54321" (description-summary val-desc))))
      ;; Unknown slot & out-of-range index return clean err
      (let ((bad-key (inspect-slot img err-id 'no-such-slot))
            (bad-idx (inspect-slot img err-id 999)))
        (test-assert "unknown slot err ENOENT"
                     (and (err? bad-key) (= (kernel-error-errno (err-error bad-key)) GM_ENOENT)))
        (test-assert "out-of-range index err EINVAL"
                     (and (err? bad-idx) (= (kernel-error-errno (err-error bad-idx)) GM_EINVAL)))))))

;;; --- Group 7: Extensibility (register-describer! / priority / unregister) ---

(test-group "describer-extensibility"
  (let ((img (make-live-image))
        (b (make-sample-box "custom" 7)))
    (register-describer!
     'test:sample-low sample-box?
     (lambda (_img val ref)
       (make-description 'sample-low (sample-box-title val) #:object-ref ref))
     #:priority 10)
    (test-assert "registered-describers includes test:sample-low"
                 (memq 'test:sample-low (registered-describers)))
    (test-equal "low describer wins over generic record"
                'sample-low
                (description-kind (describe img b)))

    (register-describer!
     'test:sample-high sample-box?
     (lambda (_img val ref)
       (make-description 'sample-high (sample-box-title val) #:object-ref ref))
     #:priority 50)
    (test-equal "higher priority describer wins"
                'sample-high
                (description-kind (describe img b)))

    (test-equal "unregister high returns #t" #t (unregister-describer! 'test:sample-high))
    (test-equal "falls back to low describer" 'sample-low (description-kind (describe img b)))
    (test-equal "unregister low returns #t" #t (unregister-describer! 'test:sample-low))
    (test-equal "unregister missing returns #f" #f (unregister-describer! 'test:sample-low))
    (test-equal "restores generic record describer" 'record (description-kind (describe img b)))))

;;; --- Group 8: find-source & source-loc-excerpt ---

(test-group "find-source-and-excerpt"
  (let ((img (make-live-image)))
    ;; Core.go procedure via symbol and via $id
    (let* ((r1 (find-source img 'close-fd! #:module '(guixmacs kernel reactor)))
           (ref (image-register-object! img close-fd!))
           (r2 (find-source img (object-ref-id ref))))
      (test-assert "find-source symbol ok" (ok? r1))
      (test-assert "find-source $id ok" (ok? r2))
      (test-equal "same filename"
                  "guixmacs/kernel/reactor.scm"
                  (source-loc-filename (ok-value r1)))
      (test-equal "symbol and $id match line"
                  (source-loc-line (ok-value r1))
                  (source-loc-line (ok-value r2)))
      ;; Add scm/ to %load-path and verify source-loc-excerpt reads real lines
      (let ((old-lp %load-path))
        (with-exception-handler
          (lambda (ex) (set! %load-path old-lp) (raise-exception ex))
          (lambda ()
            (set! %load-path (cons (string-append (getcwd) "/scm") old-lp))
            (let ((ex (source-loc-excerpt (ok-value r1) #:before 1 #:after 2)))
              (test-assert "core.go source-loc-excerpt ok" (ok? ex))
              (test-assert "excerpt mentions close-fd!"
                           (any (lambda (ln) (string-contains (cdr ln) "close-fd!"))
                                (ok-value ex)))))
          #:unwind? #t)
        (set! %load-path old-lp)))

    ;; Core.go macro
    (let ((rm (find-source img 'define-contract #:module '(guixmacs contracts))))
      (test-assert "find-source macro ok" (ok? rm))
      (test-equal "macro filename" "guixmacs/contracts.scm" (source-loc-filename (ok-value rm))))

    ;; Temp file via image-eval-file-region + source-loc-excerpt
    (let* ((tmp-dir (make-temp-dir "gm-inspect-src"))
           (fpath (string-append tmp-dir "/demo.scm")))
      (with-exception-handler
        (lambda (ex) (rm-rf-temp! tmp-dir) (raise-exception ex))
        (lambda ()
          (write-text-file
           fpath
           ";; header\n(define (src-demo-fn n)\n  (+ n 100))\n;; footer\n")
          (let* ((mod (make-fresh-user-module))
                 (_ (image-load-file img fpath #:module mod))
                 (rloc (find-source img 'src-demo-fn #:module mod)))
            (test-assert "find-source loaded fn ok" (ok? rloc))
            (test-equal "loaded fn line" 2 (source-loc-line (ok-value rloc)))
            (let ((ex (source-loc-excerpt (ok-value rloc) #:before 1 #:after 1)))
              (test-assert "temp excerpt ok" (ok? ex))
              (test-equal "excerpt line numbers" '(1 2 3) (map car (ok-value ex)))
              (test-assert "line 2 contains src-demo-fn"
                           (string-contains (cdr (cadr (ok-value ex))) "src-demo-fn")))))
        #:unwind? #t)
      (rm-rf-temp! tmp-dir))

    ;; Primitive without source returns err ENOENT
    (let ((r (find-source img car)))
      (test-assert "car find-source is err" (err? r))
      (test-equal "car find-source ENOENT" GM_ENOENT (kernel-error-errno (err-error r))))))

;;; --- Group 9: apropos ---

(test-group "apropos"
  (let ((img (make-live-image)))
    ;; Single-module exact + substring search with regex-special chars (?, ->, !)
    (let ((hits (apropos img "close-fd!" #:module '(guixmacs kernel reactor))))
      (test-assert "apropos close-fd! finds exact hit" (pair? hits))
      (test-equal "exact match ranked first" 'close-fd! (apropos-hit-symbol (car hits)))
      (test-equal "hit exported?" #t (apropos-hit-exported? (car hits))))

    ;; Docstring matching
    (let ((hits (apropos img "fdes-finalizers"
                         #:module '(guixmacs kernel reactor)
                         #:include-docs? #t)))
      (test-assert "apropos matches docstring"
                   (any (lambda (h) (eq? (apropos-hit-symbol h) 'close-fd!)) hits)))

    ;; All-module search + limit cap + special chars
    (let ((hits (apropos img "os-path->" #:exported-only? #t #:limit 5)))
      (test-assert "all-module apropos finds os-path->*" (pair? hits))
      (test-assert "respects limit" (<= (length hits) 5))
      (test-assert "all exported?" (every apropos-hit-exported? hits))
      (test-assert "format-apropos-hits returns string"
                   (string? (format-apropos-hits hits))))))

;;; --- Group 10: Hostile inputs, wire round-trip, formatting & assertions ---

(test-group "hostile-inputs-wire-and-assertions"
  (let ((img (make-live-image)))
    ;; Cyclic list, improper list, 100 KB bytevector, 500-elem vector & hash-table
    (let* ((cyc (list 1 2 3))
           (_ (set-cdr! (cddr cyc) cyc))
           (imp (cons 'a (cons 'b 'tail-sym)))
           (big-bv (make-bytevector 100000 65))
           (big-vec (make-vector 500 7))
           (big-ht (let ((ht (make-hash-table 64)))
                     (do ((i 0 (+ i 1))) ((>= i 100) ht)
                       (hashv-set! ht i (* i i)))))
           (d-cyc (describe img cyc))
           (d-imp (describe img imp))
           (d-bv (describe img big-bv))
           (d-vec (describe img big-vec))
           (d-ht (describe img big-ht)))
      (test-equal "cyclic detected" #t (assq-ref (description-meta d-cyc) 'cyclic?))
      (test-assert "cyclic slots bounded" (<= (length (description-slots d-cyc)) 32))
      (test-equal "improper proper-list? #f" #f (assq-ref (description-meta d-imp) 'proper-list?))
      (test-assert "improper has tail slot" (pair? (assq 'tail (description-slots d-imp))))
      (test-equal "big bv total-length" 100000 (assq-ref (description-meta d-bv) 'total-length))
      (test-equal "big bv truncated?" #t (assq-ref (description-meta d-bv) 'truncated?))
      (test-equal "big vec total-length" 500 (assq-ref (description-meta d-vec) 'total-length))
      (test-equal "big vec slots capped at 32" 32 (length (description-slots d-vec)))
      (test-equal "big ht total-length" 100 (assq-ref (description-meta d-ht) 'total-length))
      (test-equal "big ht slots capped at 32" 32 (length (description-slots d-ht)))

      ;; Wire round-trip (write -> read) on rich descriptions, apropos hits, source-locs
      (let* ((d-proc (describe-procedure img close-fd!))
             (w-proc (description->wire d-proc))
             (w-cyc (description->wire d-cyc))
             (w-loc (source-loc->wire (description-source d-proc)))
             (hits (apropos img "close-fd!" #:module '(guixmacs kernel reactor)))
             (w-hit (apropos-hit->wire (car hits))))
        (test-equal "description->wire proc roundtrips" w-proc (wire-roundtrip w-proc))
        (test-equal "description->wire cyclic roundtrips" w-cyc (wire-roundtrip w-cyc))
        (test-equal "source-loc->wire roundtrips" w-loc (wire-roundtrip w-loc))
        (test-equal "apropos-hit->wire roundtrips" w-hit (wire-roundtrip w-hit))
        (test-assert "format-description produces non-empty string"
                     (> (string-length (format-description d-proc)) 10))))

    ;; Atomic box & port & unspecified
    (let ((da (describe img (make-atomic-box 'hello)))
          (du (describe img *unspecified*)))
      (test-equal "atomic-box kind" 'atomic-box (description-kind da))
      (test-equal "unspecified kind" 'unspecified (description-kind du)))

    ;; Invalid argument &assertion checks
    (test-assert "bad img on describe" (raises-assertion? (lambda () (describe 'bad 1))))
    (test-assert "bad sym on describe-symbol" (raises-assertion? (lambda () (describe-symbol img "not-sym"))))
    (test-assert "bad proc on describe-procedure" (raises-assertion? (lambda () (describe-procedure img 42))))
    (test-assert "bad macro on describe-macro" (raises-assertion? (lambda () (describe-macro img 42))))
    (test-assert "bad mod on describe-module" (raises-assertion? (lambda () (describe-module img "bad"))))
    (test-assert "bad rec on describe-record" (raises-assertion? (lambda () (describe-record img 42))))
    (test-assert "bad id on describe-object" (raises-assertion? (lambda () (describe-object img 0))))
    (test-assert "bad key on inspect-slot" (raises-assertion? (lambda () (inspect-slot img 1 -1))))
    (test-assert "bad keys on inspect-path" (raises-assertion? (lambda () (inspect-path img 1 'not-a-list))))
    (test-assert "bad pattern on apropos" (raises-assertion? (lambda () (apropos img 'not-str))))
    (test-assert "bad limit on apropos" (raises-assertion? (lambda () (apropos img "a" #:limit -1))))
    (test-assert "bad name on register-describer!" (raises-assertion? (lambda () (register-describer! "s" number? identity))))))

;;; --- Group 11: Adversarial hardening regressions ---

(define-record-type <throwing-print-rec>
  (make-throwing-print-rec x)
  throwing-print-rec?
  (x throwing-print-rec-x))

(set-record-type-printer!
 <throwing-print-rec>
 (lambda (_r _p)
   (error "boom-printer")))

(test-group "adversarial-hardening"
  (let ((img (make-live-image)))
    ;; 1. Exception values classify as 'exception (not 'record)
    (let* ((ex (make-exception (make-error) (make-exception-with-message "boom-msg")))
           (d (describe img ex)))
      (test-equal "exception classified as exception" 'exception (description-kind d))
      (test-assert "exception summary contains message"
                   (string-contains (description-summary d) "boom-msg"))
      (test-equal "exception meta error?" #t (assq-ref (description-meta d) 'error?)))

    ;; 2. Path traversal in find-source rejected & non-regular / oversized files rejected
    (let ((r-trav (find-source img '(.. .. etc passwd))))
      (test-assert "traversal module rejected" (err? r-trav))
      (test-equal "traversal errno EINVAL" GM_EINVAL (kernel-error-errno (err-error r-trav))))
    (let ((r-dir (source-loc-excerpt (make-source-loc "/tmp" #:resolved-path "/tmp"))))
      (test-assert "directory excerpt rejected" (err? r-dir))
      (test-equal "directory excerpt errno EINVAL" GM_EINVAL (kernel-error-errno (err-error r-dir))))
    ;; Oversized file (> 2 MiB) returns GM_EFBIG
    (let* ((tmp-dir (make-temp-dir "gm-inspect-big"))
           (big-path (string-append tmp-dir "/big.scm")))
      (with-exception-handler
        (lambda (ex) (rm-rf-temp! tmp-dir) (raise-exception ex))
        (lambda ()
          (call-with-output-file big-path
            (lambda (p)
              (let ((chunk (make-string 65536 #\a)))
                (do ((i 0 (+ i 1))) ((>= i 34))
                  (display chunk p)))))
          (let ((r-big (source-loc-excerpt (make-source-loc big-path #:resolved-path big-path))))
            (test-assert "oversized source rejected" (err? r-big))
            (test-equal "oversized errno EFBIG" GM_EFBIG (kernel-error-errno (err-error r-big)))))
        #:unwind? #t)
      (rm-rf-temp! tmp-dir))

    ;; 3. Read-only describe-symbol & find-source do not create missing modules
    (let ((missing '(gm-adv-never-existed-999)))
      (let ((rs (describe-symbol img 'foo #:module missing))
            (rf (find-source img 'foo #:module missing)))
        (test-assert "describe-symbol missing mod err" (err? rs))
        (test-equal "describe-symbol missing mod ENOENT" GM_ENOENT (kernel-error-errno (err-error rs)))
        (test-assert "find-source missing mod err" (err? rf))
        (test-equal "find-source missing mod ENOENT" GM_ENOENT (kernel-error-errno (err-error rf)))
        (test-equal "missing module was NOT created" #f (resolve-module missing #f #:ensure #f))))

    ;; 4. Hostile hash-table keys & description->wire DAG/bytevector/printer hardening
    (let ((ht (make-hash-table 8)))
      (hash-set! ht (make-string 50000 #\k) 1)
      (hash-set! ht (make-throwing-print-rec 9) 2)
      (let* ((d (describe img ht))
             (w (description->wire d)))
        (test-equal "hostile ht described" 'hash-table (description-kind d))
        (test-assert "hostile ht slot labels bounded"
                     (every (lambda (s) (<= (string-length (car s)) 90))
                            (description-slots d)))
        (test-equal "hostile ht wire roundtrips" w (wire-roundtrip w))))

    ;; DAG blowup + huge bytevector + huge string in meta bounded in description->wire
    (let* ((dag (let loop ((i 0) (node '(leaf)))
                  (if (>= i 22) node (loop (+ i 1) (cons node node)))))
           (d (make-description 'custom (make-string 4000 #\s)
                                #:doc (make-string 40000 #\d)
                                #:meta `((dag . ,dag)
                                         (bv . ,(make-bytevector 300000 1))
                                         (bigstr . ,(make-string 50000 #\z))
                                         (badrec . ,(make-throwing-print-rec 1)))))
           (w (description->wire d))
           (ws (call-with-output-string (lambda (p) (write w p)))))
      (test-assert "wire output bounded despite DAG + 300KB bv"
                   (< (string-length ws) 100000))
      (test-equal "hostile wire roundtrips" w (wire-roundtrip w)))

    ;; 5. Small object-limit: inspect-slot & inspect-path never self-evict
    (let* ((small-img (make-live-image #:object-limit 16))
           (ref (image-register-object! small-img (iota 32)))
           (id (object-ref-id ref))
           (s0 (inspect-slot small-img id 0))
           (s20 (inspect-slot small-img id 20)))
      (test-assert "small-limit inspect-slot 0 ok" (ok? s0))
      (test-equal "small-limit inspect-slot 0 value" "number: 0" (description-summary (ok-value s0)))
      (test-assert "small-limit inspect-slot 20 ok" (ok? s20))
      (test-equal "small-limit inspect-slot 20 value" "number: 20" (description-summary (ok-value s20))))

    ;; 6. Single object registration & describe-image recent-objects excludes self
    (let* ((fresh-img (make-live-image))
           (_ (image-register-object! fresh-img 'sentinel-obj))
           (d-img (describe-image fresh-img))
           (recent-slot (cdr (assq 'recent-objects (description-slots d-img))))
           (recent-list (ok-value (image-object-ref fresh-img (object-ref-id recent-slot)))))
      (test-equal "describe-image recent-objects has only sentinel"
                  1 (length recent-list)))
    (let* ((img2 (make-live-image))
           (d1 (describe img2 (ok 'v1)))
           (id1 (object-ref-id (description-object-ref d1)))
           (sid1 (object-ref-id (cdr (assq 'value (description-slots d1))))))
      (test-equal "ok inner registered exactly once (id+1)" (+ id1 1) sid1))

    ;; 7. apropos finds #:re-export symbols when exported-only? #f
    (let ((reexp-mod (make-fresh-user-module)))
      (image-eval-region
       img
       "(define-module (gm-adv-reexp-test) #:use-module ((guixmacs result) #:select (ok)) #:re-export (ok))"
       #:module reexp-mod)
      (let ((hits (apropos img "ok" #:module '(gm-adv-reexp-test) #:exported-only? #f)))
        (test-assert "apropos finds re-exported ok when exported-only? #f"
                     (any (lambda (h) (eq? (apropos-hit-symbol h) 'ok)) hits))))

    ;; 8. Throwing custom describer falls back cleanly & make-description validates slots
    (test-assert "make-description rejects malformed slots"
                 (raises-assertion?
                  (lambda () (make-description 'bad "bad" #:slots '((x . not-an-object-ref))))))
    (register-describer!
     'test:throwing-describer sample-box?
     (lambda (_img _val _ref) (error "custom describer exploded"))
     #:priority 999)
    (let ((d (describe img (make-sample-box "safe" 3))))
      (unregister-describer! 'test:throwing-describer)
      (test-equal "throwing describer falls back to record" 'record (description-kind d)))

    ;; 9. describe-symbol reports exported? #t on #:prefix imports
    (let ((pmod (make-fresh-user-module)))
      (image-eval-region
       img
       "(use-modules ((guixmacs result) #:prefix res:))"
       #:module pmod)
      (let ((r (describe-symbol img 'res:ok #:module pmod)))
        (test-assert "prefixed import describe-symbol ok" (ok? r))
        (test-equal "prefixed import exported? #t"
                    #t (assq-ref (description-meta (ok-value r)) 'exported?))))

    ;; 10. describe on interrupted vs completed <eval-handle>
    (run-fibers
     (lambda ()
       (let ((h-int (image-eval-async img "(use-modules (fibers timers)) (sleep 60)"
                                      #:module (make-fresh-user-module))))
         (sleep 0.01)
         (eval-handle-interrupt! h-int)
         (eval-handle-await h-int)
         (let* ((d-int (describe img h-int))
                (h-ok (image-eval-async img "(+ 20 22)"
                                        #:module (make-fresh-user-module))))
           (eval-handle-await h-ok)
           (let ((d-ok (describe img h-ok)))
             (test-assert "interrupted eval-handle summary says (interrupted)"
                          (and (string-contains (description-summary d-int) "(interrupted)") #t))
             (test-equal "interrupted eval-handle meta done? #t"
                         #t (assq-ref (description-meta d-int) 'done?))
             (test-equal "interrupted eval-handle meta interrupted? #t"
                         #t (assq-ref (description-meta d-int) 'interrupted?))
             (test-assert "completed eval-handle summary says (done)"
                          (and (string-contains (description-summary d-ok) "(done)") #t))
             (test-equal "completed eval-handle meta done? #t"
                         #t (assq-ref (description-meta d-ok) 'done?))
             (test-equal "completed eval-handle meta interrupted? #f"
                         #f (assq-ref (description-meta d-ok) 'interrupted?))))))
     #:parallelism 1 #:hz 100 #:drain? #f)))

;;; ============================================================================
;;; Exit with explicit status
;;; ============================================================================

(let* ((runner (test-runner-current))
       (fails (+ (test-runner-fail-count runner)
                 (test-runner-xpass-count runner))))
  (test-end "guixmacs-inspect")
  (exit (if (= fails 0) 0 1)))
