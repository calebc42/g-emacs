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
             (guixmacs sumtree)
             (guixmacs rope)
             (guixmacs treesitter)
             (guixmacs buffer)
             (guixmacs display-map)
             (guixmacs wire)
             (fibers))

(primitive-load
 (string-append (dirname (or (current-filename) "tests/test-inspect.scm"))
                "/test-support.scm"))

;;; --- Helpers ---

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
        '("sh" "-c" "exit 0")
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
    ;; 1. Exception values classify as 'exception (not 'record) across all variants (Inspection #2)
    (let* ((ex (make-exception (make-error) (make-exception-with-message "boom-msg")))
           (d (describe img ex)))
      (test-equal "compound exception classified as exception" 'exception (description-kind d))
      (test-assert "compound exception summary contains message"
                   (string-contains (description-summary d) "boom-msg"))
      (test-equal "compound exception meta error?" #t (assq-ref (description-meta d) 'error?))
      ;; inspect-slot on an exception does not leak raw record fields
      (let* ((ex-id (object-ref-id (description-object-ref d)))
             (s-idx (inspect-slot img ex-id 0))
             (s-sym (inspect-slot img ex-id 'message)))
        (test-assert "inspect-slot index on exception is err" (err? s-idx))
        (test-equal "inspect-slot index on exception errno EINVAL"
                    GM_EINVAL (kernel-error-errno (err-error s-idx)))
        (test-assert "inspect-slot sym on exception is err" (err? s-sym))
        (test-equal "inspect-slot sym on exception errno ENOENT"
                    GM_ENOENT (kernel-error-errno (err-error s-sym)))))
    ;; Simple &message exception (second half of PROBE-1)
    (let ((d-simple (describe img (make-exception-with-message "only-msg"))))
      (test-equal "simple &message classified as exception" 'exception (description-kind d-simple))
      (test-assert "simple &message summary contains message"
                   (string-contains (description-summary d-simple) "only-msg"))
      (test-equal "simple &message meta error?" #f (assq-ref (description-meta d-simple) 'error?))
      (test-equal "simple &message meta assertion-failure?"
                  #f (assq-ref (description-meta d-simple) 'assertion-failure?))
      (test-equal "simple &message meta origin" #f (assq-ref (description-meta d-simple) 'origin)))
    ;; Messageless &error exception falls back to object-ref-repr
    (let ((d-err (describe img (make-error))))
      (test-equal "messageless &error classified as exception" 'exception (description-kind d-err))
      (test-assert "messageless &error summary non-empty"
                   (and (string? (description-summary d-err))
                        (> (string-length (description-summary d-err)) 0)))
      (test-equal "messageless &error meta error?" #t (assq-ref (description-meta d-err) 'error?))
      (test-equal "messageless &error meta assertion-failure?"
                  #f (assq-ref (description-meta d-err) 'assertion-failure?)))
    ;; Compound &assertion + &origin + &message
    (let* ((ex-a (make-exception (make-assertion-failure)
                                 (make-exception-with-origin 'my-origin)
                                 (make-exception-with-message "bad arg")))
           (d-a (describe img ex-a)))
      (test-equal "assertion exception kind" 'exception (description-kind d-a))
      (test-equal "assertion exception error?" #t (assq-ref (description-meta d-a) 'error?))
      (test-equal "assertion exception assertion-failure?"
                  #t (assq-ref (description-meta d-a) 'assertion-failure?))
      (test-equal "assertion exception origin" 'my-origin (assq-ref (description-meta d-a) 'origin)))
    ;; Real runtime eval-error-exception + wire roundtrip
    (let* ((ev (image-eval-region img "(+ 1 \"bad\")" #:module (make-fresh-user-module)))
           (d-rt (describe img (eval-error-exception (err-error ev))))
           (w-rt (description->wire d-rt)))
      (test-equal "runtime eval-error-exception kind" 'exception (description-kind d-rt))
      (test-equal "runtime exception wire roundtrips" w-rt (wire-roundtrip w-rt)))
    ;; Hostile exception messages (huge string & throwing-printer record)
    (let* ((d-big (describe img (make-exception-with-message (make-string 1000 #\m))))
           (w-big (description->wire d-big))
           (d-bad (describe img (make-exception-with-message (make-throwing-print-rec 1))))
           (w-bad (description->wire d-bad)))
      (test-equal "huge-msg exception kind" 'exception (description-kind d-big))
      (test-assert "huge-msg summary truncated <= 530" (<= (string-length (description-summary d-big)) 530))
      (test-equal "huge-msg wire roundtrips" w-big (wire-roundtrip w-big))
      (test-equal "throwing-msg exception kind" 'exception (description-kind d-bad))
      (test-assert "throwing-msg falls back to #<unprintable>"
                   (string-contains (description-summary d-bad) "#<unprintable>"))
      (test-equal "throwing-msg wire roundtrips" w-bad (wire-roundtrip w-bad)))
    ;; <record-type> guard (avoids Guile 3.0.11 (exception? <record-type>) bug)
    (let ((d-rtd (describe img <eval-error>)))
      (test-equal "record-type <eval-error> kind" 'record-type (description-kind d-rtd)))

    ;; 2. Path traversal (PROBE-6, CWD isolation, relative .. filename),
    ;;    non-regular files (FIFO, /dev/zero, dir), bounded reads & excerpt span cap
    (let* ((tmp-dir (make-temp-dir "gm-inspect-trav"))
           (sub-dir (string-append tmp-dir "/sub"))
           (secret-path (string-append tmp-dir "/secret.scm"))
           (cwdonly-path (string-append tmp-dir "/cwdonly.scm"))
           (fifo-path (string-append tmp-dir "/pipe.fifo"))
           (small-path (string-append tmp-dir "/small.scm"))
           (big-path (string-append tmp-dir "/big.scm"))
           (lines500-path (string-append tmp-dir "/lines500.scm"))
           (old-lp %load-path)
           (old-cwd (getcwd)))
      (mkdir sub-dir #o700)
      (with-exception-handler
        (lambda (ex)
          (chdir old-cwd)
          (set! %load-path old-lp)
          (rm-rf-temp! tmp-dir)
          (raise-exception ex))
        (lambda ()
          (write-text-file secret-path ";; TOP SECRET TOKEN 9999\n")
          (write-text-file cwdonly-path ";; CWD ONLY 8888\n")
          (write-text-file small-path "(+ 1 2)\n")
          (mknod fifo-path 'fifo #o600 0)
          (let ((p (open-file big-path "wb")))
            (truncate-file p (+ (* 2 1024 1024) 65536))
            (close-port p))
          (call-with-output-file lines500-path
            (lambda (p)
              (do ((i 1 (+ i 1))) ((> i 500))
                (format p ";; line ~a~%" i))))

          ;; PROBE-6: %load-path restricted to sub-dir; reject all traversal & invalid module segments
          (set! %load-path (list sub-dir))
          (for-each
           (lambda (pair)
             (let* ((label (car pair))
                    (bad-mod (cdr pair))
                    (res (find-source img bad-mod)))
               (test-assert (string-append "find-source traversal refused: " label) (err? res))
               (test-equal (string-append "find-source traversal EINVAL: " label)
                           GM_EINVAL (kernel-error-errno (err-error res)))))
           (list (cons "parent .." (list (string->symbol "..") 'secret))
                 (cons "multi .." '(.. .. etc passwd))
                 (cons "interior .." (list 'sub (string->symbol "..") 'secret))
                 (cons "dot ." (list (string->symbol ".") 'secret))
                 (cons "empty" (list (string->symbol "") 'secret))
                 (cons "relative slash" (list (string->symbol "../secret")))
                 (cons "absolute slash" (list (string->symbol "/etc/passwd")))
                 (cons "embedded NUL" (list (string->symbol "foo\x00bar")))))

          ;; Gap 1A: module source resolution is strictly %load-path (never CWD fallback)
          (chdir tmp-dir)
          (let ((r-cwd (find-source img '(cwdonly))))
            (test-assert "find-source ignores CWD-only module" (err? r-cwd))
            (test-equal "find-source CWD-only errno ENOENT"
                        GM_ENOENT (kernel-error-errno (err-error r-cwd))))
          (let* ((m-cwd (resolve-module '(cwdonly)))
                 (dm (describe-module img m-cwd)))
            (test-assert "describe-module CWD-only ok" (ok? dm))
            (test-equal "describe-module does not attach CWD-only source"
                        #f (description-source (ok-value dm))))

          ;; Gap 1B: relative .. filenames (via eval #:filename or make-source-loc) refused
          (chdir sub-dir)
          (let* ((m-evil (make-fresh-user-module))
                 (_ (image-eval-region img "(define (evil-fn) 1)"
                                       #:module m-evil
                                       #:filename "../secret.scm"))
                 (fl (find-source img 'evil-fn #:module m-evil))
                 (ml (make-source-loc "../secret.scm")))
            (test-assert "evil-fn find-source ok" (ok? fl))
            (test-equal "evil-fn resolved-path is #f (.. blocked)"
                        #f (source-loc-resolved-path (ok-value fl)))
            (let ((ex1 (source-loc-excerpt (ok-value fl)))
                  (ex2 (source-loc-excerpt ml)))
              (test-equal "make-source-loc ../secret.scm resolved-path is #f"
                          #f (source-loc-resolved-path ml))
              (test-assert "evil-fn excerpt refused" (err? ex1))
              (test-equal "evil-fn excerpt errno ENOENT"
                          GM_ENOENT (kernel-error-errno (err-error ex1)))
              (test-assert "make-source-loc ../secret.scm excerpt refused" (err? ex2))
              (test-equal "make-source-loc ../secret.scm errno ENOENT"
                          GM_ENOENT (kernel-error-errno (err-error ex2)))))

          ;; Non-regular files (real FIFO, /dev/zero, directory) rejected promptly with GM_EINVAL
          (let ((r-fifo (source-loc-excerpt (make-source-loc fifo-path #:resolved-path fifo-path)))
                (r-zero (source-loc-excerpt (make-source-loc "/dev/zero" #:resolved-path "/dev/zero")))
                (r-dir (source-loc-excerpt (make-source-loc tmp-dir #:resolved-path tmp-dir))))
            (test-assert "FIFO excerpt rejected without hanging" (err? r-fifo))
            (test-equal "FIFO excerpt errno EINVAL" GM_EINVAL (kernel-error-errno (err-error r-fifo)))
            (test-assert "/dev/zero excerpt rejected" (err? r-zero))
            (test-equal "/dev/zero excerpt errno EINVAL" GM_EINVAL (kernel-error-errno (err-error r-zero)))
            (test-assert "directory excerpt rejected" (err? r-dir))
            (test-equal "directory excerpt errno EINVAL" GM_EINVAL (kernel-error-errno (err-error r-dir))))

          ;; Bounded reads: > 2 MiB sparse, exact/over #:max-bytes, invalid #:max-bytes, /proc/self/stat
          (let ((r-big (source-loc-excerpt (make-source-loc big-path #:resolved-path big-path)))
                (r-eq (source-loc-excerpt (make-source-loc small-path #:resolved-path small-path) #:max-bytes 8))
                (r-gt (source-loc-excerpt (make-source-loc small-path #:resolved-path small-path) #:max-bytes 7)))
            (test-assert "oversized sparse source rejected" (err? r-big))
            (test-equal "oversized sparse errno EFBIG" GM_EFBIG (kernel-error-errno (err-error r-big)))
            (test-assert "exact max-bytes excerpt ok" (ok? r-eq))
            (test-assert "1 byte over max-bytes excerpt rejected" (err? r-gt))
            (test-equal "1 byte over max-bytes errno EFBIG" GM_EFBIG (kernel-error-errno (err-error r-gt))))
          (test-assert "source-loc-excerpt rejects max-bytes 0"
                       (raises-assertion?
                        (lambda () (source-loc-excerpt (make-source-loc small-path #:resolved-path small-path) #:max-bytes 0))))
          (test-assert "source-loc-excerpt rejects bignum max-bytes"
                       (raises-assertion?
                        (lambda () (source-loc-excerpt (make-source-loc small-path #:resolved-path small-path) #:max-bytes (expt 10 20)))))
          (when (file-exists? "/proc/self/stat")
            (let ((r-proc (source-loc-excerpt (make-source-loc "/proc/self/stat" #:resolved-path "/proc/self/stat")
                                              #:max-bytes 16)))
              (test-assert "/proc/self/stat bounded by max-bytes" (err? r-proc))
              (test-equal "/proc/self/stat errno EFBIG" GM_EFBIG (kernel-error-errno (err-error r-proc)))))

          ;; Excerpt span capping (huge & bignum #:before / #:after capped to 200 each -> 401 lines)
          (let* ((loc500 (make-source-loc lines500-path #:line 250 #:resolved-path lines500-path))
                 (ex-huge (source-loc-excerpt loc500 #:before 100000 #:after 100000))
                 (ex-big (source-loc-excerpt loc500 #:before (expt 10 20) #:after (expt 10 20))))
            (test-assert "huge before/after excerpt ok" (ok? ex-huge))
            (test-equal "huge before/after capped at 401 lines" 401 (length (ok-value ex-huge)))
            (test-equal "huge before/after first line 50" 50 (caar (ok-value ex-huge)))
            (test-equal "huge before/after last line 450" 450 (car (last (ok-value ex-huge))))
            (test-assert "bignum before/after excerpt ok" (ok? ex-big))
            (test-equal "bignum before/after capped at 401 lines" 401 (length (ok-value ex-big)))))
        #:unwind? #t)
      (chdir old-cwd)
      (set! %load-path old-lp)
      (rm-rf-temp! tmp-dir))

    ;; 3. Read-only describe-symbol, find-source, describe-module & apropos never create
    ;;    missing modules or autoload unloaded modules on %load-path (Inspection #3 / PROBE-4)
    (let ((missing '(gm-adv-never-existed-999))
          (nested '(gm-adv-no-parent gm-adv-no-child)))
      (let ((rs (describe-symbol img 'foo #:module missing))
            (rf (find-source img 'foo #:module missing)))
        (test-assert "describe-symbol missing mod err" (err? rs))
        (test-equal "describe-symbol missing mod ENOENT" GM_ENOENT (kernel-error-errno (err-error rs)))
        (test-assert "find-source missing mod err" (err? rf))
        (test-equal "find-source missing mod ENOENT" GM_ENOENT (kernel-error-errno (err-error rf)))
        (test-equal "missing module was NOT created" #f (resolve-module missing #f #:ensure #f)))
      ;; Nested nonexistent module creates neither child nor intermediate parent
      (let ((rs (describe-symbol img 'foo #:module nested))
            (rf (find-source img 'foo #:module nested))
            (rm (describe-module img nested))
            (ra (apropos img "foo" #:module nested)))
        (test-assert "nested describe-symbol err" (err? rs))
        (test-equal "nested describe-symbol ENOENT" GM_ENOENT (kernel-error-errno (err-error rs)))
        (test-assert "nested find-source err" (err? rf))
        (test-equal "nested find-source ENOENT" GM_ENOENT (kernel-error-errno (err-error rf)))
        (test-assert "nested describe-module err" (err? rm))
        (test-equal "nested describe-module ENOENT" GM_ENOENT (kernel-error-errno (err-error rm)))
        (test-equal "nested apropos empty" '() ra)
        (test-equal "nested child module NOT created" #f (resolve-module nested #f #:ensure #f))
        (test-equal "nested parent directory NOT created" #f (resolve-module '(gm-adv-no-parent) #f #:ensure #f))))
    ;; Unloaded module sitting on %load-path with top-level side effect is NEVER autoloaded
    (let* ((tmp-dir (make-temp-dir "gm-inspect-noauto"))
           (mod-file (string-append tmp-dir "/gm-adv-unloaded-sidefx.scm"))
           (flag-file (string-append tmp-dir "/loaded.flag"))
           (old-lp %load-path))
      (with-exception-handler
        (lambda (ex)
          (set! %load-path old-lp)
          (rm-rf-temp! tmp-dir)
          (raise-exception ex))
        (lambda ()
          (write-text-file
           mod-file
           (format #f "(define-module (gm-adv-unloaded-sidefx) #:export (boom))\n(call-with-output-file ~s (lambda (p) (display \"LOADED\" p)))\n(define boom 42)\n"
                   flag-file))
          (set! %load-path (cons tmp-dir old-lp))
          (test-equal "unloaded sidefx module absent before"
                      #f (resolve-module '(gm-adv-unloaded-sidefx) #f #:ensure #f))
          (let ((rs (describe-symbol img 'boom #:module '(gm-adv-unloaded-sidefx)))
                (rf (find-source img 'boom #:module '(gm-adv-unloaded-sidefx)))
                (rm (describe-module img '(gm-adv-unloaded-sidefx)))
                (ra (apropos img "boom" #:module '(gm-adv-unloaded-sidefx))))
            (test-assert "describe-symbol unloaded module err" (err? rs))
            (test-equal "describe-symbol unloaded ENOENT" GM_ENOENT (kernel-error-errno (err-error rs)))
            (test-assert "find-source unloaded module err" (err? rf))
            (test-equal "find-source unloaded ENOENT" GM_ENOENT (kernel-error-errno (err-error rf)))
            (test-assert "describe-module unloaded module err" (err? rm))
            (test-equal "describe-module unloaded ENOENT" GM_ENOENT (kernel-error-errno (err-error rm)))
            (test-equal "apropos unloaded module empty" '() ra)
            (test-equal "unloaded sidefx module still absent after"
                        #f (resolve-module '(gm-adv-unloaded-sidefx) #f #:ensure #f))
            (test-assert "unloaded sidefx top-level NEVER executed" (not (file-exists? flag-file)))))
        #:unwind? #t)
      (set! %load-path old-lp)
      (rm-rf-temp! tmp-dir))

    ;; 4. Hostile hash-table keys & description->wire / format-description hardening (Inspection #4)
    (let* ((ht (make-hash-table 16))
           (big (expt 10 100000))
           (cyc-list (list 'cyc))
           (cyc-vec (vector 'v #f)))
      (set-cdr! cyc-list cyc-list)
      (vector-set! cyc-vec 1 cyc-vec)
      (hash-set! ht (make-string 200000 #\k) 1)
      (hash-set! ht (make-throwing-print-rec 9) 2)
      (hash-set! ht big 3)
      (hash-set! ht (list 'nested big) 4)
      (hash-set! ht (make-bytevector 100000 65) 5)
      (hashq-set! ht cyc-list 6)
      (hashq-set! ht cyc-vec 7)
      (let* ((d (describe img ht))
             (w (description->wire d))
             (txt (format-description d)))
        (test-equal "hostile ht described" 'hash-table (description-kind d))
        (test-equal "hostile ht has all 7 entries" 7 (length (description-slots d)))
        (test-assert "hostile ht slot labels bounded"
                     (every (lambda (s) (<= (string-length (car s)) 90))
                            (description-slots d)))
        (test-assert "hostile ht bignum key scrubbed"
                     (any (lambda (s) (and (string-contains (car s) "#<bignum") #t))
                          (description-slots d)))
        (test-assert "hostile ht format-description bounded" (< (string-length txt) 8192))
        (test-equal "hostile ht wire roundtrips" w (wire-roundtrip w))))

    ;; PROBE-8 & Bombs 4A/4B/4C: DAG + 200x16KB quotes + 300KB bv + 200KB doc + bignums + 100KB sym + 500 slots + throwing sig/mod
    (let* ((dag (let loop ((i 0) (node '(leaf)))
                  (if (>= i 22) node (loop (+ i 1) (cons node node)))))
           (q16k (make-string 16384 #\"))
           (qlist (let lp ((i 0) (acc '()))
                    (if (>= i 200) acc (lp (+ i 1) (cons (cons i q16k) acc)))))
           (big (expt 10 50000))
           (rat (/ big 3))
           (huge-sym (string->symbol (make-string 100000 #\s)))
           (sref (image-register-object! img 'slot-val))
           (many-slots (cons (cons (make-string 50000 #\l) sref)
                             (let lp ((i 0) (acc '()))
                               (if (>= i 499) acc (lp (+ i 1) (cons (cons i sref) acc))))))
           (d (make-description 'custom (make-string 4000 #\s)
                                #:doc (make-string 200000 #\d)
                                #:signature (make-throwing-print-rec 2)
                                #:module-name (make-throwing-print-rec 3)
                                #:slots many-slots
                                #:meta `((big . ,big)
                                         (rat . ,rat)
                                         (huge-sym . ,huge-sym)
                                         (badrec . ,(make-throwing-print-rec 1))
                                         (bv . ,(make-bytevector 300000 1))
                                         (bigstr . ,(make-string 50000 #\z))
                                         (quotes . ,qlist)
                                         (dag . ,dag))))
           (w (description->wire d))
           (txt (format-description d))
           (ws (call-with-output-string (lambda (p) (write w p))))
           (wmeta (assq-ref w 'meta))
           (wbig (assq-ref wmeta 'big))
           (wrat (assq-ref wmeta 'rat))
           (wsym (assq-ref wmeta 'huge-sym))
           (enc (encode-rpc-frame (make-rpc-response-ok 1 `((description . ,w) (text . ,txt))))))
      (test-assert "wire output bounded < 512 KiB despite 200x16KB quotes + DAG + 300KB bv"
                   (< (string-length ws) 524288))
      (test-equal "wire slots capped at 128" 128 (length (assq-ref w 'slots)))
      (test-assert "wire bignum scrubbed to string"
                   (and (string? wbig) (string-contains wbig "#<bignum") #t))
      (test-equal "wire huge rational scrubbed" "#<big-rational>" wrat)
      (test-assert "wire huge symbol bounded to string"
                   (and (string? wsym) (<= (string-length wsym) 16400)))
      (test-assert "format-description handles throwing sig/mod & 200KB doc (< 64 KiB)"
                   (and (string? txt) (< (string-length txt) 65536)))
      (test-equal "hostile wire roundtrips" w (wire-roundtrip w))
      (test-assert "combined description->wire + format-description encodes under 4 MiB RPC cap"
                   (ok? enc)))

    ;; apropos doc-line bounded even for a 100 KB single-line docstring
    (let ((dmod (make-fresh-user-module))
          (long-doc (make-string 100000 #\d)))
      (module-define! dmod 'gm-adv-hugedoc-fn (lambda () #t))
      (set-procedure-property! (module-ref dmod 'gm-adv-hugedoc-fn) 'documentation long-doc)
      (let* ((hits (apropos img "gm-adv-hugedoc-fn" #:module dmod))
             (h (car hits))
             (hw (apropos-hit->wire h))
             (htxt (format-apropos-hits hits)))
        (test-assert "apropos long doc-line bounded <= 520"
                     (<= (string-length (apropos-hit-doc-line h)) 520))
        (test-assert "apropos wire doc-line bounded <= 520"
                     (<= (string-length (assq-ref hw 'doc-line)) 520))
        (test-assert "format-apropos-hits bounded <= 1024"
                     (<= (string-length htxt) 1024))))

    ;; 5. Small object-limit: inspect-slot & inspect-path never self-evict (Inspection #5 + Low Notes)
    (let* ((small-img (make-live-image #:object-limit 16))
           (ref (image-register-object! small-img (iota 32)))
           (id (object-ref-id ref))
           (s0 (inspect-slot small-img id 0))
           (s20 (inspect-slot small-img id 20)))
      (test-assert "small-limit inspect-slot 0 ok" (ok? s0))
      (test-equal "small-limit inspect-slot 0 value" "number: 0" (description-summary (ok-value s0)))
      (test-assert "small-limit inspect-slot 20 ok" (ok? s20))
      (test-equal "small-limit inspect-slot 20 value" "number: 20" (description-summary (ok-value s20))))
    (let ((tiny-img (make-live-image #:object-limit 4)))
      ;; <eval-error> (5 slots > limit 4) & <eval-outcome> (4 slots) drill without self-eviction
      (let* ((ev-err (image-eval-region tiny-img "(+ 1 \"bad\")" #:module (make-fresh-user-module)))
             (eid (object-ref-id (image-register-object! tiny-img (err-error ev-err))))
             (s-ex (inspect-slot tiny-img eid 'exception))
             (s-fr (inspect-path tiny-img eid '(frames)))
             (ev-ok (image-eval-region tiny-img "(+ 2 3)" #:module (make-fresh-user-module)))
             (oid (object-ref-id (image-register-object! tiny-img (ok-value ev-ok))))
             (s-vals (inspect-slot tiny-img oid 'values)))
        (test-assert "tiny-limit eval-error 'exception ok" (ok? s-ex))
        (test-equal "tiny-limit eval-error 'exception kind" 'exception (description-kind (ok-value s-ex)))
        (test-assert "tiny-limit eval-error '(frames) ok" (ok? s-fr))
        (test-assert "tiny-limit eval-outcome 'values ok" (ok? s-vals)))
      ;; 10-entry hash-table in limit-4 image: positional, sym, str, direct integer key 42 & "42"
      (let ((ht (make-hash-table 16)))
        (hash-set! ht 'sym-k 111)
        (hash-set! ht "str-k" 222)
        (hashv-set! ht 42 999)
        (do ((i 0 (+ i 1))) ((>= i 7))
          (hash-set! ht (string-append "pad-" (number->string i)) i))
        (let* ((htid1 (object-ref-id (image-register-object! tiny-img ht)))
               (s-pos (inspect-slot tiny-img htid1 0))
               (s-sym (inspect-slot tiny-img htid1 'sym-k))
               (s-str (inspect-slot tiny-img htid1 "str-k"))
               ;; Re-register ht after 3 results in a 4-entry FIFO so htid2 stays live
               (htid2 (object-ref-id (image-register-object! tiny-img ht)))
               (s-int (inspect-slot tiny-img htid2 42))
               (s-istr (inspect-slot tiny-img htid2 "42")))
          (test-assert "tiny-limit ht positional slot 0 ok" (ok? s-pos))
          (test-assert "tiny-limit ht sym key ok" (ok? s-sym))
          (test-equal "tiny-limit ht sym key value" "number: 111" (description-summary (ok-value s-sym)))
          (test-assert "tiny-limit ht str key ok" (ok? s-str))
          (test-equal "tiny-limit ht str key value" "number: 222" (description-summary (ok-value s-str)))
          (test-assert "tiny-limit ht direct integer key 42 ok" (ok? s-int))
          (test-equal "tiny-limit ht integer key 42 value" "number: 999" (description-summary (ok-value s-int)))
          (test-assert "tiny-limit ht stringified integer key \"42\" ok" (ok? s-istr))
          (test-equal "tiny-limit ht stringified \"42\" value" "number: 999" (description-summary (ok-value s-istr)))))
      ;; Compiled closure free variable & module export direct drill-down in limit-4 image
      (let* ((ev-cap (image-eval-region
                      tiny-img
                      "(define (gm-mk-cap x) (lambda () x))\n(gm-mk-cap 777)\n"
                      #:module (make-fresh-user-module)))
             (cid (object-ref-id (car (eval-outcome-value-refs (ok-value ev-cap)))))
             (s-free (inspect-slot tiny-img cid 'free-0))
             (mid (object-ref-id (image-register-object! tiny-img (resolve-module '(guixmacs result)))))
             (s-mod (inspect-slot tiny-img mid 'result-map)))
        (test-assert "tiny-limit closure free-0 ok" (ok? s-free))
        (test-equal "tiny-limit closure free-0 value" "number: 777" (description-summary (ok-value s-free)))
        (test-assert "tiny-limit module export 'result-map ok" (ok? s-mod))
        (test-equal "tiny-limit module export 'result-map kind" 'procedure (description-kind (ok-value s-mod)))))

    ;; 6. Single object registration, describe-object ID reuse & describe-image recent-objects (Inspection #6)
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
    ;; Exact PROBE-2 & describe-object ID reuse
    (let* ((img-p2 (make-live-image))
           (d1 (describe img-p2 close-fd!))
           (d2 (describe img-p2 (ok 42)))
           (id1 (object-ref-id (description-object-ref d1)))
           (id2 (object-ref-id (description-object-ref d2)))
           (sid2 (object-ref-id (cdr (assq 'value (description-slots d2))))))
      (test-equal "PROBE-2 close-fd! id is 1" 1 id1)
      (test-equal "PROBE-2 (ok 42) id is 2" 2 id2)
      (test-equal "PROBE-2 inner 42 id is 3" 3 sid2)
      (test-equal "PROBE-2 total registered objects is 3 (not 5)" 3 (length (image-recent-objects img-p2 100)))
      ;; Repeated describe-object on id=1 reuses id=1 with 0 new allocations
      (let ((r-a (describe-object img-p2 1))
            (r-b (describe-object img-p2 1))
            (r-c (describe-object img-p2 1)))
        (test-assert "describe-object 1 ok" (and (ok? r-a) (ok? r-b) (ok? r-c)))
        (test-equal "describe-object reuses exact id 1 (call 1)" 1 (object-ref-id (description-object-ref (ok-value r-a))))
        (test-equal "describe-object reuses exact id 1 (call 3)" 1 (object-ref-id (description-object-ref (ok-value r-c))))
        (test-equal "repeated describe-object allocates 0 new IDs" 3 (length (image-recent-objects img-p2 100))))
      ;; Direct image-object-entry check
      (let ((e-ok (image-object-entry img-p2 1))
            (e-miss (image-object-entry img-p2 9999)))
        (test-assert "image-object-entry 1 ok" (ok? e-ok))
        (test-equal "image-object-entry 1 ref id" 1 (object-ref-id (cdr (ok-value e-ok))))
        (test-assert "image-object-entry 9999 is err ENOENT"
                     (and (err? e-miss) (= (kernel-error-errno (err-error e-miss)) GM_ENOENT)))))

    ;; 7. apropos finds #:re-export symbols when exported-only? #f & searches macro docstrings (Inspection #7)
    (let ((reexp-mod (make-fresh-user-module)))
      (image-eval-region
       img
       "(define-module (gm-adv-reexp-test) #:use-module ((guixmacs result) #:select (ok)) #:re-export (ok))"
       #:module reexp-mod)
      (let ((hits (apropos img "ok" #:module '(gm-adv-reexp-test) #:exported-only? #f)))
        (test-assert "apropos finds re-exported ok when exported-only? #f"
                     (any (lambda (h) (eq? (apropos-hit-symbol h) 'ok)) hits))))
    ;; Exact PROBE-5 on (guixmacs utf8) re-export of raise-assertion-error
    (let ((h-exp (apropos img "raise-assertion-error" #:module '(guixmacs utf8) #:exported-only? #t))
          (h-all (apropos img "raise-assertion-error" #:module '(guixmacs utf8) #:exported-only? #f)))
      (test-assert "PROBE-5 exported-only #t finds raise-assertion-error" (pair? h-exp))
      (test-assert "PROBE-5 exported-only #f >= exported-only #t" (>= (length h-all) (length h-exp)))
      (test-assert "PROBE-5 re-exported hit marked exported? #t"
                   (any (lambda (h) (and (eq? (apropos-hit-symbol h) 'raise-assertion-error)
                                         (apropos-hit-exported? h)))
                        h-all)))
    ;; Macro transformer docstring search
    (let ((mmod (make-fresh-user-module)))
      (image-eval-region
       img
       "(define-syntax gm-adv-doc-mac (lambda (stx) stx))"
       #:module mmod)
      (set-procedure-property! (macro-transformer (module-ref mmod 'gm-adv-doc-mac))
                               'documentation "unique-macro-needle-777")
      (let ((h-with (apropos img "unique-macro-needle-777" #:module mmod #:include-docs? #t))
            (h-without (apropos img "unique-macro-needle-777" #:module mmod #:include-docs? #f)))
        (test-assert "apropos matches macro docstring when include-docs? #t"
                     (any (lambda (h) (and (eq? (apropos-hit-symbol h) 'gm-adv-doc-mac)
                                           (eq? (apropos-hit-kind h) 'macro)))
                          h-with))
        (test-equal "apropos skips macro docstring when include-docs? #f" '() h-without)))

    ;; 8. Custom describer isolation (throw, non-description, throwing pred) & make-description validation (Inspection #8)
    (test-assert "make-description rejects malformed slots"
                 (raises-assertion?
                  (lambda () (make-description 'bad "bad" #:slots '((x . not-an-object-ref))))))
    (test-assert "make-description rejects negative slot label"
                 (raises-assertion?
                  (lambda () (make-description 'bad "bad" #:slots (list (cons -1 (image-register-object! img 1)))))))
    (test-assert "make-description rejects non-string #:doc"
                 (raises-assertion?
                  (lambda () (make-description 'bad "bad" #:doc 123))))
    (let ((weird-fn (lambda (x) x)))
      (set-procedure-property! weird-fn 'documentation 12345)
      (let ((dw (describe img weird-fn)))
        (test-equal "proc with non-string documentation describes cleanly" 'procedure (description-kind dw))
        (test-equal "proc non-string documentation ignored as #f" #f (description-doc dw))))
    (register-describer!
     'test:throwing-describer sample-box?
     (lambda (_img _val _ref) (error "custom describer exploded"))
     #:priority 999)
    (register-describer!
     'test:bad-return-describer sample-box?
     (lambda (_img _val _ref) 'not-a-description)
     #:priority 998)
    (register-describer!
     'test:throwing-pred-describer
     (lambda (_v) (error "pred boom"))
     (lambda (_img _val _ref) (make-description 'never "never"))
     #:priority 1000)
    (let ((d (describe img (make-sample-box "safe" 3))))
      (unregister-describer! 'test:throwing-describer)
      (unregister-describer! 'test:bad-return-describer)
      (unregister-describer! 'test:throwing-pred-describer)
      (test-equal "throwing/non-desc/throwing-pred describers fall back to record"
                  'record (description-kind d)))

    ;; 9. describe-symbol reports exported? #t on #:prefix & renamed #:select imports (Inspection #9)
    (let ((pmod (make-fresh-user-module)))
      (image-eval-region
       img
       "(use-modules ((guixmacs result) #:prefix res:) ((guixmacs result) #:select ((ok . renamed-ok))))"
       #:module pmod)
      (let ((r (describe-symbol img 'res:ok #:module pmod))
            (rr (describe-symbol img 'renamed-ok #:module pmod)))
        (test-assert "prefixed import describe-symbol ok" (ok? r))
        (test-equal "prefixed import exported? #t"
                    #t (assq-ref (description-meta (ok-value r)) 'exported?))
        (test-assert "renamed import describe-symbol ok" (ok? rr))
        (test-equal "renamed import binding-scope is imported"
                    'imported (assq-ref (description-meta (ok-value rr)) 'binding-scope))
        (test-equal "renamed import exported? #t"
                    #t (assq-ref (description-meta (ok-value rr)) 'exported?))
        (test-equal "renamed import module-name is (guixmacs result)"
                    '(guixmacs result) (description-module-name (ok-value rr)))))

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
     #:parallelism 1 #:hz 100 #:drain? #f)

    ;; 11. Slice H4 (I-01 & I-02): Direct M1 slots under object-limit=3 & secondary M1 describers
    (let* ((slang (result-unwrap! (ts-load-language 'scheme)))
           (parser (make-ts-parser slang))
           (buf (make-buffer "(define x 42)\n" #:name "h4.scm" #:language slang))
           (tree (result-unwrap! (buffer-reparse-now! buf)))
           (q (result-unwrap! (ts-query-compile slang "(number) @num")))
           (caps (ts-query-captures q tree 0 14))
           (dm (make-display-map buf))
           (_ (display-map-add-inlay! dm (buffer-anchor-at buf 7 'right) ": int"))
           (_ (display-map-fold! dm 0 7 #:placeholder "..."))
           (_ (display-map-add-block! dm (buffer-anchor-at buf 0 'left) 'above '(";; header")))
           (dsnap (display-map-snapshot dm))
           (row0 (display-snapshot-row-at dsnap 0))
           (seg0 (car (display-row-segments row0)))
           (tiny3 (make-live-image #:object-limit 3)))
      ;; I-01: Direct slot resolution under object-limit=3 never self-evicts
      (let* ((rid (object-ref-id (image-register-object! tiny3 (buffer-snapshot-rope (buffer-snapshot buf)))))
             (r-sum (inspect-slot tiny3 rid 'summary))
             (bid (object-ref-id (image-register-object! tiny3 buf)))
             (b-undo (inspect-slot tiny3 bid 'undo-node))
             (dmid (object-ref-id (image-register-object! tiny3 dm)))
             (dm-buf (inspect-slot tiny3 dmid 'buffer))
             (dsid (object-ref-id (image-register-object! tiny3 dsnap)))
             (ds-first (inspect-slot tiny3 dsid 'first-row))
             (tid (object-ref-id (image-register-object! tiny3 tree)))
             (t-root (inspect-slot tiny3 tid 'root-node)))
        (test-assert "tiny3 inspect-slot rope 'summary ok (I-01)" (ok? r-sum))
        (test-equal "tiny3 inspect-slot rope 'summary kind" 'text-summary (description-kind (ok-value r-sum)))
        (test-assert "tiny3 inspect-slot buffer 'undo-node ok (I-01)" (ok? b-undo))
        (test-equal "tiny3 inspect-slot buffer 'undo-node kind" 'undo-node (description-kind (ok-value b-undo)))
        (test-assert "tiny3 inspect-slot display-map 'buffer ok (I-01)" (ok? dm-buf))
        (test-equal "tiny3 inspect-slot display-map 'buffer kind" 'buffer (description-kind (ok-value dm-buf)))
        (test-assert "tiny3 inspect-slot display-snapshot 'first-row ok (I-01)" (ok? ds-first))
        (test-equal "tiny3 inspect-slot display-snapshot 'first-row kind" 'display-row (description-kind (ok-value ds-first)))
        (test-assert "tiny3 inspect-slot ts-tree 'root-node ok (I-01)" (ok? t-root))
        (test-equal "tiny3 inspect-slot ts-tree 'root-node kind" 'ts-node (description-kind (ok-value t-root))))
      ;; I-02: Secondary M1 describers + enriched anchor / ts-query metadata
      (let ((d-parser (describe img parser))
            (d-cap    (describe img (car caps)))
            (d-unode  (describe img (buffer-undo-current-node buf)))
            (d-inlay  (describe img (car (display-map-inlays dm))))
            (d-fold   (describe img (car (display-map-folds dm))))
            (d-block  (describe img (car (display-map-blocks dm))))
            (d-seg    (describe img seg0))
            (d-anc    (describe img (buffer-anchor-at buf 1 'left)))
            (d-q      (describe img q)))
        (test-equal "describe <ts-parser> kind (I-02)" 'ts-parser (description-kind d-parser))
        (test-equal "describe <ts-capture> kind (I-02)" 'ts-capture (description-kind d-cap))
        (test-equal "describe <undo-node> kind (I-02)" 'undo-node (description-kind d-unode))
        (test-equal "describe <inlay> kind (I-02)" 'inlay (description-kind d-inlay))
        (test-equal "describe <fold-range> kind (I-02)" 'fold-range (description-kind d-fold))
        (test-equal "describe <block-decoration> kind (I-02)" 'block-decoration (description-kind d-block))
        (test-equal "describe <display-segment> kind (I-02)" 'display-segment (description-kind d-seg))
        (test-equal "describe <anchor> includes buffer-id meta (I-02)"
                    (buffer-id buf) (assq-ref (description-meta d-anc) 'buffer-id))
        (test-equal "describe <ts-query> includes capture-count meta (I-02)"
                    1 (assq-ref (description-meta d-q) 'capture-count)))
      (ts-query-free! q)
      (ts-parser-free! parser))))

;; 12. Finding R3: <sumtree-map> & <sumtree-set> live describers + direct slots (object-limit=3)
(let* ((img (make-live-image))
       (tiny3 (make-live-image #:object-limit 3))
       (m-plain (alist->sumtree-map < '((1 . a) (2 . b) (3 . c))))
       (m-aug (alist->sumtree-map < '((1 . 10) (2 . 20) (3 . 30))
                                  #:empty-aug 0
                                  #:entry-aug (lambda (_k v) v)
                                  #:add-aug +))
       (s-ord (list->sumtree-set < '(10 20 30)))
       (d-plain (describe img m-plain))
       (d-aug (describe img m-aug))
       (d-set (describe img s-ord)))
  (test-equal "R3 describe plain <sumtree-map> kind" 'sumtree-map (description-kind d-plain))
  (test-equal "R3 describe plain <sumtree-map> size meta" 3 (assq-ref (description-meta d-plain) 'size))
  (test-equal "R3 describe plain <sumtree-map> augmented? meta" #f (assq-ref (description-meta d-plain) 'augmented?))
  (test-assert "R3 describe plain <sumtree-map> has no aug-summary slot"
    (not (assq 'aug-summary (description-slots d-plain))))
  (test-equal "R3 describe augmented <sumtree-map> kind" 'sumtree-map (description-kind d-aug))
  (test-equal "R3 describe augmented <sumtree-map> augmented? meta" #t (assq-ref (description-meta d-aug) 'augmented?))
  (test-assert "R3 describe augmented <sumtree-map> summary includes aug"
    (and (string-contains (description-summary d-aug) " aug>") #t))
  (test-assert "R3 describe augmented <sumtree-map> exposes aug-summary slot"
    (and (assq 'aug-summary (description-slots d-aug)) #t))
  (test-equal "R3 describe <sumtree-set> kind" 'sumtree-set (description-kind d-set))
  (test-equal "R3 describe <sumtree-set> size meta" 3 (assq-ref (description-meta d-set) 'size))
  (test-equal "R3 describe <sumtree-set> empty? meta" #f (assq-ref (description-meta d-set) 'empty?))

  ;; Direct slot resolution under object-limit=3 never self-evicts
  (let* ((probe (lambda (obj slot)
                  (let ((id (object-ref-id (image-register-object! tiny3 obj))))
                    (inspect-slot tiny3 id slot))))
         (mp-tree (probe m-plain 'sumtree))
         (mp-min (probe m-plain 'min-entry))
         (mp-max (probe m-plain 'max-entry))
         (mp-noaug (probe m-plain 'aug-summary))
         (ma-aug (probe m-aug 'aug-summary))
         (st-tree (probe s-ord 'sumtree))
         (st-min (probe s-ord 'min))
         (st-max (probe s-ord 'max)))
    (test-assert "R3 tiny3 inspect-slot map 'sumtree ok" (ok? mp-tree))
    (test-equal "R3 tiny3 inspect-slot map 'sumtree kind" 'sumtree (description-kind (ok-value mp-tree)))
    (test-assert "R3 tiny3 inspect-slot map 'min-entry ok" (ok? mp-min))
    (test-assert "R3 tiny3 inspect-slot map 'max-entry ok" (ok? mp-max))
    (test-assert "R3 tiny3 inspect-slot plain map 'aug-summary errs" (err? mp-noaug))
    (test-assert "R3 tiny3 inspect-slot aug map 'aug-summary ok" (ok? ma-aug))
    (test-equal "R3 tiny3 inspect-slot aug map 'aug-summary summary" "number: 60"
                (description-summary (ok-value ma-aug)))
    (test-assert "R3 tiny3 inspect-slot set 'sumtree ok" (ok? st-tree))
    (test-equal "R3 tiny3 inspect-slot set 'sumtree kind" 'sumtree (description-kind (ok-value st-tree)))
    (test-assert "R3 tiny3 inspect-slot set 'min ok" (ok? st-min))
    (test-equal "R3 tiny3 inspect-slot set 'min summary" "number: 10" (description-summary (ok-value st-min)))
    (test-assert "R3 tiny3 inspect-slot set 'max ok" (ok? st-max))
    (test-equal "R3 tiny3 inspect-slot set 'max summary" "number: 30" (description-summary (ok-value st-max)))))

;; 13. Finding P3: <display-map> decoration <sumtree-map> slots & direct slots (object-limit=3)
(let* ((img (make-live-image))
       (tiny3 (make-live-image #:object-limit 3))
       (buf (make-buffer "alpha\nbeta\ngamma" #:name "p3-inspect.txt"))
       (dm (make-display-map buf))
       (_ (display-map-add-inlay! dm (buffer-anchor-at buf 2 'right) ":T"))
       (_ (display-map-fold! dm 6 10 #:placeholder "..."))
       (_ (display-map-add-block! dm (buffer-anchor-at buf 0 'left) 'above '("HDR")))
       (d-dm (describe img dm))
       (probe (lambda (slot)
                (let ((id (object-ref-id (image-register-object! tiny3 dm))))
                  (inspect-slot tiny3 id slot))))
       (s-inl (probe 'inlay-map))
       (s-fld (probe 'fold-map))
       (s-blk (probe 'block-map)))
  (test-equal "P3 describe <display-map> inlay-count meta" 1 (assq-ref (description-meta d-dm) 'inlay-count))
  (test-equal "P3 describe <display-map> fold-count meta" 1 (assq-ref (description-meta d-dm) 'fold-count))
  (test-equal "P3 describe <display-map> block-count meta" 1 (assq-ref (description-meta d-dm) 'block-count))
  (test-assert "P3 describe <display-map> exposes inlay-map/fold-map/block-map slots"
    (and (assq 'inlay-map (description-slots d-dm))
         (assq 'fold-map (description-slots d-dm))
         (assq 'block-map (description-slots d-dm))
         #t))
  (test-assert "P3 tiny3 inspect-slot display-map 'inlay-map ok" (ok? s-inl))
  (test-equal "P3 tiny3 inspect-slot display-map 'inlay-map kind" 'sumtree-map (description-kind (ok-value s-inl)))
  (test-assert "P3 tiny3 inspect-slot display-map 'fold-map ok" (ok? s-fld))
  (test-equal "P3 tiny3 inspect-slot display-map 'fold-map kind" 'sumtree-map (description-kind (ok-value s-fld)))
  (test-equal "P3 tiny3 inspect-slot display-map 'fold-map augmented? meta"
              #t (assq-ref (description-meta (ok-value s-fld)) 'augmented?))
  (test-assert "P3 tiny3 inspect-slot display-map 'block-map ok" (ok? s-blk))
  (test-equal "P3 tiny3 inspect-slot display-map 'block-map kind" 'sumtree-map (description-kind (ok-value s-blk)))
  ;; G6b & G7 inspector metadata
  (test-equal "G6b describe <display-map> rewrap-fiber-running? meta"
              #f (assq-ref (description-meta d-dm) 'rewrap-fiber-running?))
  (test-equal "G3 describe <display-map> word-wrap? meta"
              #t (assq-ref (description-meta d-dm) 'word-wrap?))
  (test-equal "G5 describe <display-map> continuation-indent meta"
              'same (assq-ref (description-meta d-dm) 'continuation-indent))
  (test-equal "G7 describe <display-map> row-cache-limit meta"
              512 (assq-ref (description-meta d-dm) 'row-cache-limit))
  (let ((rc-stats (assq-ref (description-meta d-dm) 'row-cache-stats)))
    (test-assert "G7 describe <display-map> row-cache-stats meta alist present"
      (and (list? rc-stats)
           (= 512 (assq-ref rc-stats 'limit))
           (exact-integer? (assq-ref rc-stats 'hits))
           (>= (assq-ref rc-stats 'hits) 0)
           (exact-integer? (assq-ref rc-stats 'misses))
           (>= (assq-ref rc-stats 'misses) 0)))
    (test-equal "G7 describe <display-map> wire roundtrip preserves row-cache-limit"
                512 (assq-ref (assq-ref (description->wire d-dm) 'meta) 'row-cache-limit)))
  (let ((d-ds (describe img (display-map-snapshot dm))))
    (test-equal "G6b describe <display-snapshot> rewrap-complete? meta"
                #t (assq-ref (description-meta d-ds) 'rewrap-complete?))
    (test-equal "G3 describe <display-snapshot> word-wrap? meta"
                #t (assq-ref (description-meta d-ds) 'word-wrap?))
    (test-equal "G5 describe <display-snapshot> continuation-indent meta"
                'same (assq-ref (description-meta d-ds) 'continuation-indent)))
  ;; R5 rope has-cr? and buffer eol-style metadata
  (let* ((d-r-cr (describe img (string->rope "a\r\nb")))
         (d-r-lf (describe img (string->rope "a\nb")))
         (d-b-dos (describe img (make-buffer "a\r\nb\r\n" #:name "dos.txt"))))
    (test-equal "R5 describe <rope> has-cr? #t" #t (assq-ref (description-meta d-r-cr) 'has-cr?))
    (test-equal "R5 describe <rope> has-cr? #f" #f (assq-ref (description-meta d-r-lf) 'has-cr?))
    (test-equal "R5 describe <buffer> eol-style 'crlf" 'crlf (assq-ref (description-meta d-b-dos) 'eol-style))
    (test-equal "R5 describe <buffer> wire roundtrip preserves eol-style"
                'crlf (assq-ref (assq-ref (description->wire d-b-dos) 'meta) 'eol-style))))

;;; ============================================================================
;;; Exit with explicit status
;;; ============================================================================

(finish-test-suite! "guixmacs-inspect")
