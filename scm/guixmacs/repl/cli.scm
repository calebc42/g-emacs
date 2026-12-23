;;; guixmacs --- Interactive REPL CLI, meta-commands, stdin reader & daemon runners
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs repl cli)
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 binary-ports)
  #:use-module (ice-9 control)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module ((guixmacs kernel raw) #:select (GM_SIGINT
                                                GM_SIGTERM
                                                GM_SIGHUP
                                                GM_ENOENT
                                                gm-kernel-version))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:use-module (guixmacs env)
  #:use-module (guixmacs kernel reactor)
  #:use-module (guixmacs image)
  #:use-module (guixmacs inspect)
  #:use-module (guixmacs wire)
  #:use-module (guixmacs rpc)
  #:use-module (guixmacs repl transport)
  #:use-module (guixmacs repl server)
  #:use-module (guixmacs repl client)
  ;; INV-B5: strictly lazy Fibers & suspendable-ports autoloads
  #:autoload (fibers) (run-fibers spawn-fiber)
  #:autoload (fibers scheduler) (yield-current-task)
  #:autoload (fibers channels) (make-channel
                                put-operation
                                get-operation)
  #:autoload (fibers conditions) (make-condition
                                  signal-condition!
                                  wait-operation)
  #:autoload (fibers operations) (choice-operation
                                  wrap-operation
                                  perform-operation)
  #:autoload (ice-9 suspendable-ports) (install-suspendable-ports!
                                        current-read-waiter)
  #:export (run-interactive-repl
            run-repl-daemon
            run-repl-client
            run-repl-oneshot))

(define %repl-stdin-wb-tag (make-prompt-tag 'gm-repl-stdin-would-block))

;;; --- Shared Interactive REPL (local --repl & remote --connect) ---

(define (repl-trim-string s)
  (string-trim-both s))

(define (repl-sexp-incomplete? str)
  ;; Linear scan to detect unclosed lists, strings, or nested block comments.
  (let ((len (string-length str)))
    (let loop ((i 0) (depth 0) (mode 'normal) (bdepth 0))
      (if (>= i len)
          (or (> depth 0)
              (eq? mode 'string)
              (eq? mode 'block-comment)
              (eq? mode 'vbar-symbol)
              (eq? mode 'hash-brace-symbol))
          (let ((ch (string-ref str i)))
            (cond
             ((eq? mode 'string)
              (cond
               ((char=? ch #\\) (loop (+ i 2) depth 'string 0))
               ((char=? ch #\") (loop (+ i 1) depth 'normal 0))
               (else (loop (+ i 1) depth 'string 0))))
             ((eq? mode 'vbar-symbol)
              (cond
               ((char=? ch #\\) (loop (+ i 2) depth 'vbar-symbol 0))
               ((char=? ch #\|) (loop (+ i 1) depth 'normal 0))
               (else (loop (+ i 1) depth 'vbar-symbol 0))))
             ((eq? mode 'hash-brace-symbol)
              (cond
               ((char=? ch #\\) (loop (+ i 2) depth 'hash-brace-symbol 0))
               ((and (char=? ch #\}) (< (+ i 1) len) (char=? (string-ref str (+ i 1)) #\#))
                (loop (+ i 2) depth 'normal 0))
               (else (loop (+ i 1) depth 'hash-brace-symbol 0))))
             ((eq? mode 'line-comment)
              (if (char=? ch #\newline)
                  (loop (+ i 1) depth 'normal 0)
                  (loop (+ i 1) depth 'line-comment 0)))
             ((eq? mode 'block-comment)
              (let ((nxt (and (< (+ i 1) len) (string-ref str (+ i 1)))))
                (cond
                 ((and (char=? ch #\#) nxt (char=? nxt #\|))
                  (loop (+ i 2) depth 'block-comment (+ bdepth 1)))
                 ((and (char=? ch #\|) nxt (char=? nxt #\#))
                  (if (<= bdepth 1)
                      (loop (+ i 2) depth 'normal 0)
                      (loop (+ i 2) depth 'block-comment (- bdepth 1))))
                 (else (loop (+ i 1) depth 'block-comment bdepth)))))
             (else
              (cond
               ((char=? ch #\") (loop (+ i 1) depth 'string 0))
               ((char=? ch #\|) (loop (+ i 1) depth 'vbar-symbol 0))
               ((char=? ch #\;) (loop (+ i 1) depth 'line-comment 0))
               ((and (char=? ch #\#) (< (+ i 1) len))
                (let ((nch (string-ref str (+ i 1))))
                  (cond
                   ((char=? nch #\|) (loop (+ i 2) depth 'block-comment 1))
                   ((char=? nch #\{) (loop (+ i 2) depth 'hash-brace-symbol 0))
                   ((char=? nch #\\)
                    (let ((after (+ i 2)))
                      (if (>= after len)
                          (loop len depth 'normal 0)
                          (let skip ((j (+ after 1)))
                            (if (and (< j len)
                                     (let ((c (string-ref str j)))
                                       (not (or (char-whitespace? c)
                                                (memv c '(#\( #\) #\[ #\] #\" #\; #\|))))))
                                (skip (+ j 1))
                                (loop j depth 'normal 0))))))
                   (else (loop (+ i 1) depth 'normal 0)))))
               ((or (char=? ch #\() (char=? ch #\[))
                (loop (+ i 1) (+ depth 1) 'normal 0))
               ((or (char=? ch #\)) (char=? ch #\]))
                (loop (+ i 1) (max 0 (- depth 1)) 'normal 0))
               (else (loop (+ i 1) depth 'normal 0))))))))))

(define (repl-parse-dollar-id str)
  (and (> (string-length str) 1)
       (char=? (string-ref str 0) #\$)
       (let ((n (string->number (substring str 1))))
         (and (exact-pos-int? n) n))))

(define (repl-parse-sexp-arg str)
  (with-exception-handler
    (lambda (_ex) (err "invalid Scheme datum"))
    (lambda ()
      (let* ((p (open-input-string str))
             (d (read p)))
        (close-port p)
        (if (eof-object? d) (err "empty argument") (ok d))))
    #:unwind? #t))

(define (repl-split-meta-command line)
  (let* ((trimmed (repl-trim-string line))
         (sp (string-index trimmed (lambda (c) (char-whitespace? c)))))
    (if sp
        (cons (substring trimmed 0 sp)
              (repl-trim-string (substring trimmed (+ sp 1))))
        (cons trimmed ""))))

(define (repl-split-ws-tokens str)
  (let ((len (string-length str)))
    (let loop ((i 0) (acc '()))
      (let skip ((j i))
        (cond
         ((>= j len) (reverse acc))
         ((char-whitespace? (string-ref str j)) (skip (+ j 1)))
         (else
          (let take ((k j))
            (if (or (>= k len) (char-whitespace? (string-ref str k)))
                (loop k (cons (substring str j k) acc))
                (take (+ k 1))))))))))

(define (repl-parse-slot-key tok)
  (let ((n (string->number tok)))
    (if (exact-nonneg-int? n)
        n
        (string->symbol tok))))

(define (repl-print-eval-result res last-err-box)
  (cond
   ((ok? res)
    (let* ((data (ok-value res))
           (out (assq-ref data 'stdout))
           (err-out (assq-ref data 'stderr))
           (warns (assq-ref data 'warnings))
           (vals (assq-ref data 'values)))
      (when (and (string? out) (> (string-length out) 0))
        (display out)
        (unless (char=? (string-ref out (- (string-length out) 1)) #\newline)
          (newline)))
      (when (and (string? err-out) (> (string-length err-out) 0))
        (display err-out (current-error-port))
        (unless (char=? (string-ref err-out (- (string-length err-out) 1)) #\newline)
          (newline (current-error-port))))
      (when (and (string? warns) (> (string-length warns) 0))
        (display warns (current-error-port)))
      (for-each
       (lambda (vref)
         (let ((vid (assq-ref vref 'id))
               (repr (assq-ref vref 'repr)))
           (if vid
               (format #t "$~a = ~a~%" vid repr)
               (format #t "=> ~a~%" repr))))
       vals)
      (force-output)))
   (else
    (let ((e (err-error res)))
      (when (rpc-error? e)
        (let* ((d (rpc-error-data e))
               (eid (and (list? d) (assq-ref d 'error-object-id))))
          (when eid
            (atomic-box-set! last-err-box eid))
          (when (and (list? d) (string? (assq-ref d 'stdout))
                     (> (string-length (assq-ref d 'stdout)) 0))
            (display (assq-ref d 'stdout)))
          (format (current-error-port) "ERROR (~a): ~a~a~%"
                  (rpc-error-code e)
                  (rpc-error-message e)
                  (if eid (format #f "  [error $~a; use ,bt or ,locals]" eid) ""))))
      (unless (rpc-error? e)
        (format (current-error-port) "ERROR: ~a~%" (repl-format-any-error e)))
      (force-output (current-error-port))))))

(define (repl-print-meta-help)
  (display
   (string-append
    "guixmacs REPL meta-commands:\n"
    "  ,d TARGET             Describe symbol, $object-id, or (module ...)\n"
    "  ,dm (MOD ...)         Describe loaded module\n"
    "  ,di                   Describe live Lisp image\n"
    "  ,i $ID [KEY ...]      Inspect object or drill down through slot keys\n"
    "  ,a PATTERN            Apropos search across loaded modules\n"
    "  ,src TARGET           Show source location & excerpt for symbol/$id/(mod)\n"
    "  ,m (MOD ...)          Switch current REPL module\n"
    "  ,reload (MOD ...)     Hot-reload module from source\n"
    "  ,load PATH            Load & evaluate Scheme source file\n"
    "  ,region PATH S E      Evaluate 1-based lines S..E of PATH\n"
    "  ,bt                   Show backtrace of last eval error\n"
    "  ,locals [FRAME]       Inspect local bindings of last error frame (default 0)\n"
    "  ,evals                List active concurrent evaluations\n"
    "  ,cancel ID            Interrupt active evaluation ID\n"
    "  ,help                 Show this help\n"
    "  ,q                    Quit REPL\n"))
  (force-output))

;; Backend record shared between local (--repl) and remote (--connect).
(define-record-type <repl-backend>
  (%make-repl-backend get-module set-module! eval-region eval-file-region
                      eval-list cancel-eval! reload-module! load-file!
                      describe inspect-slot apropos find-source)
  repl-backend?
  (get-module repl-be-get-module)
  (set-module! repl-be-set-module!)
  (eval-region repl-be-eval-region)
  (eval-file-region repl-be-eval-file-region)
  (eval-list repl-be-eval-list)
  (cancel-eval! repl-be-cancel-eval!)
  (reload-module! repl-be-reload-module!)
  (load-file! repl-be-load-file!)
  (describe repl-be-describe)
  (inspect-slot repl-be-inspect-slot)
  (apropos repl-be-apropos)
  (find-source repl-be-find-source))

(define (repl-make-local-backend img initial-mod)
  (let ((mod-box (make-atomic-box initial-mod)))
    (define (wrap-eval-res res)
      (cond
       ((ok? res) (ok (repl-eval-outcome->wire (ok-value res))))
       ((eval-error? (err-error res))
        (let* ((ev-err (err-error res))
               (kind (eval-error-kind ev-err)))
          (if (eq? kind 'interrupted)
              (err (make-rpc-error RPC_ERR_CANCELLED "request-cancelled"))
              (let* ((ref (image-register-object! img ev-err))
                     (code (case kind
                             ((read-error) RPC_ERR_EVAL_READ)
                             ((compile-error) RPC_ERR_EVAL_COMPILE)
                             (else RPC_ERR_EVAL_RUNTIME))))
                (err (make-rpc-error
                      code
                      (eval-error-message ev-err)
                      #:data `((kind . ,kind)
                               (error-object-id . ,(object-ref-id ref))
                               (stdout . ,(eval-error-stdout ev-err))
                               (stderr . ,(eval-error-stderr ev-err))
                               (frames . ,(map repl-stack-frame->wire
                                               (eval-error-frames ev-err))))))))))
       ((kernel-error? (err-error res))
        (let ((ke (err-error res)))
          (err (make-rpc-error (if (= (kernel-error-errno ke) GM_ENOENT)
                                   RPC_ERR_NOT_FOUND
                                   RPC_ERR_INVALID_PARAMS)
                               (kernel-error-message ke)))))
       (else
        (err (make-rpc-error RPC_ERR_INTERNAL (repl-format-any-error (err-error res)))))))
    (%make-repl-backend
     ;; get-module
     (lambda () (atomic-box-ref mod-box))
     ;; set-module!
     (lambda (mname)
       (with-exception-handler
         (lambda (ex)
           (err (make-rpc-error RPC_ERR_NOT_FOUND
                                (if (exception-with-message? ex)
                                    (exception-message ex)
                                    (format #f "~s" ex)))))
         (lambda ()
           (let ((m (resolve-user-module! mname)))
             (atomic-box-set! mod-box (module-name m))
             (ok `((module . ,(module-name m))))))
         #:unwind? #t))
     ;; eval-region
     (lambda (code cancel-op)
       (let ((h (image-eval-async img code #:module (atomic-box-ref mod-box))))
         (let ((res
                (if (not cancel-op)
                    (eval-handle-await h)
                    (let ((first (perform-operation
                                  (choice-operation
                                   (eval-handle-operation h)
                                   (wrap-operation cancel-op (lambda () 'cancel))))))
                      (if (eq? first 'cancel)
                          (begin
                            (eval-handle-interrupt! h)
                            (eval-handle-await h))
                          first)))))
           (wrap-eval-res res))))
     ;; eval-file-region
     (lambda (path s e)
       (wrap-eval-res (image-eval-file-region img path s e
                                              #:module (atomic-box-ref mod-box))))
     ;; eval-list
     (lambda ()
       (ok `((evals . ,(map (lambda (h)
                              `((id . ,(eval-handle-id h))
                                (module . ,(eval-handle-module-name h))
                                (filename . ,(eval-handle-filename h))
                                (line . ,(eval-handle-line h))
                                (done? . ,(eval-handle-done? h))
                                (interrupted? . ,(eval-handle-interrupted? h))))
                            (image-active-evals img))))))
     ;; cancel-eval!
     (lambda (eid)
       (let ((h (image-lookup-eval img eid)))
         (when h (eval-handle-interrupt! h))
         (ok (and h #t))))
     ;; reload-module!
     (lambda (mname)
       (let ((res (image-reload-module! img mname)))
         (if (ok? res)
             (let ((rep (ok-value res)))
               (ok `((module . ,(reload-report-module-name rep))
                     (forms-count . ,(reload-report-forms-count rep))
                     (added-exports . ,(reload-report-added-exports rep))
                     (removed-exports . ,(reload-report-removed-exports rep)))))
             (wrap-eval-res res))))
     ;; load-file!
     (lambda (path)
       (wrap-eval-res (image-load-file img path #:module (atomic-box-ref mod-box))))
     ;; describe
     (lambda (kind arg)
       (let ((dres
              (case kind
                ((image) (ok (describe-image img)))
                ((object) (describe-object img arg))
                ((module) (describe-module img arg))
                ((symbol) (describe-symbol img arg #:module (atomic-box-ref mod-box))))))
         (if (ok? dres)
             (let ((d (ok-value dres)))
               (ok `((description . ,(description->wire d))
                     (text . ,(format-description d)))))
             (wrap-eval-res dres))))
     ;; inspect-slot
     (lambda (obj-id path)
       (let ((dres (inspect-path img obj-id path)))
         (if (ok? dres)
             (let ((d (ok-value dres)))
               (ok `((description . ,(description->wire d))
                     (text . ,(format-description d)))))
             (wrap-eval-res dres))))
     ;; apropos
     (lambda (pattern)
       (let ((hits (apropos img pattern #:limit 50)))
         (ok `((hits . ,(map apropos-hit->wire hits))
               (text . ,(format-apropos-hits hits))
               (count . ,(length hits))))))
     ;; find-source
     (lambda (_kind arg)
       (let* ((ctx (atomic-box-ref mod-box))
              (sres (find-source img arg #:module ctx)))
         (if (err? sres)
             (wrap-eval-res sres)
             (let* ((loc (ok-value sres))
                    (ex (source-loc-excerpt loc #:before 2 #:after 8)))
               (ok `((source . ,(source-loc->wire loc))
                     (text . ,(format-source-loc loc))
                     (excerpt . ,(and (ok? ex) (ok-value ex))))))))))))

(define (repl-make-remote-backend client)
  (let* ((info (repl-client-server-info client))
         (init-mod (or (and (list? info) (assq-ref info 'module)) '(guile-user)))
         (mod-box (make-atomic-box init-mod)))
    (%make-repl-backend
     ;; get-module
     (lambda () (atomic-box-ref mod-box))
     ;; set-module!
     (lambda (mname)
       (let ((res (repl-client-set-module! client mname)))
         (when (ok? res)
           (atomic-box-set! mod-box (assq-ref (ok-value res) 'module)))
         res))
     ;; eval-region
     (lambda (code cancel-op)
       (repl-client-eval-region client code
                                #:module (atomic-box-ref mod-box)
                                #:cancel-operation cancel-op))
     ;; eval-file-region
     (lambda (path s e)
       (repl-client-eval-file-region client path s e
                                     #:module (atomic-box-ref mod-box)))
     ;; eval-list
     (lambda () (repl-client-eval-list client))
     ;; cancel-eval!
     (lambda (eid)
       (repl-client-notify! client 'rpc/cancel `((eval-id . ,eid))))
     ;; reload-module!
     (lambda (mname) (repl-client-reload-module! client mname))
     ;; load-file!
     (lambda (path) (repl-client-load-file! client path #:module (atomic-box-ref mod-box)))
     ;; describe
     (lambda (kind arg)
       (case kind
         ((image) (repl-client-describe client #:target 'image))
         ((object) (repl-client-describe client #:object-id arg))
         ((module) (repl-client-describe client #:module arg))
         ((symbol) (repl-client-describe client #:symbol arg
                                         #:module (atomic-box-ref mod-box)))))
     ;; inspect-slot
     (lambda (obj-id path)
       (repl-client-inspect-slot client obj-id #:path path))
     ;; apropos
     (lambda (pattern)
       (repl-client-apropos client pattern #:limit 50))
     ;; find-source
     (lambda (kind arg)
       (case kind
         ((object) (repl-client-find-source client #:object-id arg #:excerpt? #t))
         ((module) (repl-client-find-source client #:module arg #:excerpt? #t))
         ((symbol) (repl-client-find-source client #:symbol arg
                                            #:context-module (atomic-box-ref mod-box)
                                            #:excerpt? #t)))))))

(define (repl-parse-region-args arg)
  ;; Accepts either:
  ;;   "path with spaces.scm" START END
  ;; or:
  ;;   path with spaces.scm START END
  ;; Returns (list path start end) or #f.
  (let* ((trimmed (repl-trim-string arg))
         (len (string-length trimmed)))
    (cond
     ((= len 0) #f)
     ((char=? (string-ref trimmed 0) #\")
      (with-exception-handler
        (lambda (_ex) #f)
        (lambda ()
          (let* ((p (open-input-string trimmed))
                 (path (read p))
                 (rest (let loop ((chars '()))
                         (let ((ch (read-char p)))
                           (if (eof-object? ch)
                               (list->string (reverse chars))
                               (loop (cons ch chars)))))))
            (close-port p)
            (let ((toks (repl-split-ws-tokens rest)))
              (and (string? path)
                   (> (string-length path) 0)
                   (= (length toks) 2)
                   (let ((s (string->number (car toks)))
                         (e (string->number (cadr toks))))
                     (and (repl-i32-pos? s) (repl-i32-pos? e) (>= e s)
                          (list path s e)))))))
        #:unwind? #t))
     (else
      (let find-ws ((i (- len 1)))
        (cond
         ((< i 0) #f)
         ((char-whitespace? (string-ref trimmed i))
          (let* ((e-tok (substring trimmed (+ i 1) len))
                 (end1 (let skip ((j i))
                         (if (and (>= j 0) (char-whitespace? (string-ref trimmed j)))
                             (skip (- j 1))
                             (+ j 1)))))
            (let find-ws2 ((k (- end1 1)))
              (cond
               ((< k 0) #f)
               ((char-whitespace? (string-ref trimmed k))
                (let* ((s-tok (substring trimmed (+ k 1) end1))
                       (path-end (let skip ((j k))
                                   (if (and (>= j 0) (char-whitespace? (string-ref trimmed j)))
                                       (skip (- j 1))
                                       (+ j 1))))
                       (path (substring trimmed 0 path-end))
                       (s (string->number s-tok))
                       (e (string->number e-tok)))
                  (and (> (string-length path) 0)
                       (repl-i32-pos? s) (repl-i32-pos? e) (>= e s)
                       (list path s e))))
               (else (find-ws2 (- k 1)))))))
         (else (find-ws (- i 1)))))))))

(define (repl-print-description-result res)
  (if (ok? res)
      (display (assq-ref (ok-value res) 'text))
      (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res))))
  (force-output))

(define (repl-dispatch-meta-command! be line last-err-box)
  ;; Returns 'quit to exit REPL, or 'continue.
  (let* ((pair (repl-split-meta-command line))
         (cmd (car pair))
         (arg (cdr pair)))
    (cond
     ((or (string=? cmd ",q") (string=? cmd ",quit"))
      'quit)
     ((or (string=? cmd ",help") (string=? cmd ",?"))
      (repl-print-meta-help)
      'continue)
     ((or (string=? cmd ",di") (string=? cmd ",describe-image"))
      (repl-print-description-result ((repl-be-describe be) 'image #f))
      'continue)
     ((or (string=? cmd ",dm") (string=? cmd ",describe-module"))
      (let ((d (if (string-null? arg)
                   (ok ((repl-be-get-module be)))
                   (repl-parse-sexp-arg arg))))
        (if (and (ok? d) (valid-module-name? (ok-value d)))
            (repl-print-description-result ((repl-be-describe be) 'module (ok-value d)))
            (format #t "Usage: ,dm (module name ...)~%")))
      (force-output)
      'continue)
     ((or (string=? cmd ",d") (string=? cmd ",describe"))
      (cond
       ((string-null? arg)
        (format #t "Usage: ,d SYMBOL | $ID | (MODULE ...)~%"))
       ((repl-parse-dollar-id arg) =>
        (lambda (oid)
          (repl-print-description-result ((repl-be-describe be) 'object oid))))
       ((char=? (string-ref arg 0) #\()
        (let ((d (repl-parse-sexp-arg arg)))
          (if (and (ok? d) (valid-module-name? (ok-value d)))
              (repl-print-description-result ((repl-be-describe be) 'module (ok-value d)))
              (format #t "Invalid module name: ~a~%" arg))))
       (else
        (let ((d (repl-parse-sexp-arg arg)))
          (if (and (ok? d) (symbol? (ok-value d)))
              (repl-print-description-result ((repl-be-describe be) 'symbol (ok-value d)))
              (format #t "Invalid symbol: ~a~%" arg)))))
      (force-output)
      'continue)
     ((or (string=? cmd ",i") (string=? cmd ",inspect"))
      (let ((toks (repl-split-ws-tokens arg)))
        (if (null? toks)
            (format #t "Usage: ,i $ID [SLOT-KEY ...]~%")
            (let ((oid (or (repl-parse-dollar-id (car toks))
                           (let ((n (string->number (car toks))))
                             (and (exact-pos-int? n) n)))))
              (if (not oid)
                  (format #t "Expected object id like $1, got ~a~%" (car toks))
                  (if (null? (cdr toks))
                      (repl-print-description-result ((repl-be-describe be) 'object oid))
                      (repl-print-description-result
                       ((repl-be-inspect-slot be) oid
                        (map repl-parse-slot-key (cdr toks)))))))))
      (force-output)
      'continue)
     ((or (string=? cmd ",a") (string=? cmd ",apropos"))
      (if (string-null? arg)
          (format #t "Usage: ,a PATTERN~%")
          (let ((res ((repl-be-apropos be) arg)))
            (if (ok? res)
                (let ((txt (assq-ref (ok-value res) 'text)))
                  (if (string-null? txt)
                      (format #t "(no matches for ~s)~%" arg)
                      (display txt)))
                (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res))))))
      (force-output)
      'continue)
     ((or (string=? cmd ",src") (string=? cmd ",source"))
      (if (string-null? arg)
          (format #t "Usage: ,src SYMBOL | $ID | (MODULE ...)~%")
          (let ((sres
                 (cond
                  ((repl-parse-dollar-id arg) =>
                   (lambda (oid) ((repl-be-find-source be) 'object oid)))
                  ((char=? (string-ref arg 0) #\()
                   (let ((d (repl-parse-sexp-arg arg)))
                     (if (and (ok? d) (valid-module-name? (ok-value d)))
                         ((repl-be-find-source be) 'module (ok-value d))
                         (err (make-rpc-error RPC_ERR_INVALID_PARAMS "invalid module name")))))
                  (else
                   (let ((d (repl-parse-sexp-arg arg)))
                     (if (and (ok? d) (symbol? (ok-value d)))
                         ((repl-be-find-source be) 'symbol (ok-value d))
                         (err (make-rpc-error RPC_ERR_INVALID_PARAMS "invalid symbol"))))))))
            (if (ok? sres)
                (let ((txt (assq-ref (ok-value sres) 'text))
                      (ex (assq-ref (ok-value sres) 'excerpt)))
                  (format #t "~a~%" txt)
                  (when (list? ex)
                    (for-each (lambda (p) (format #t "  ~a | ~a~%" (car p) (cdr p))) ex)))
                (format #t "ERROR: ~a~%" (repl-format-any-error (err-error sres))))))
      (force-output)
      'continue)
     ((or (string=? cmd ",m") (string=? cmd ",module"))
      (if (string-null? arg)
          (format #t "Current module: ~s~%" ((repl-be-get-module be)))
          (let ((d (repl-parse-sexp-arg arg)))
            (if (and (ok? d) (valid-module-name? (ok-value d)))
                (let ((res ((repl-be-set-module! be) (ok-value d))))
                  (if (ok? res)
                      (format #t "Module set to ~s~%" (assq-ref (ok-value res) 'module))
                      (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res)))))
                (format #t "Usage: ,m (module name ...)~%"))))
      (force-output)
      'continue)
     ((string=? cmd ",reload")
      (let ((d (if (string-null? arg)
                   (ok ((repl-be-get-module be)))
                   (repl-parse-sexp-arg arg))))
        (if (and (ok? d) (valid-module-name? (ok-value d)))
            (let ((res ((repl-be-reload-module! be) (ok-value d))))
              (if (ok? res)
                  (let ((v (ok-value res)))
                    (format #t "Reloaded ~s (~a forms, +~a/-~a exports)~%"
                            (assq-ref v 'module)
                            (assq-ref v 'forms-count)
                            (length (or (assq-ref v 'added-exports) '()))
                            (length (or (assq-ref v 'removed-exports) '()))))
                  (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res)))))
            (format #t "Usage: ,reload (module name ...)~%")))
      (force-output)
      'continue)
     ((string=? cmd ",load")
      (if (string-null? arg)
          (format #t "Usage: ,load PATH~%")
          (repl-print-eval-result ((repl-be-load-file! be) arg) last-err-box))
      'continue)
     ((string=? cmd ",region")
      (let ((parsed (repl-parse-region-args arg)))
        (if parsed
            (repl-print-eval-result
             ((repl-be-eval-file-region be) (car parsed) (cadr parsed) (caddr parsed))
             last-err-box)
            (format #t "Usage: ,region PATH START-LINE END-LINE~%")))
      (force-output)
      'continue)
     ((string=? cmd ",bt")
      (let ((eid (atomic-box-ref last-err-box)))
        (if (not eid)
            (format #t "(no recent eval error)~%")
            (repl-print-description-result ((repl-be-describe be) 'object eid))))
      (force-output)
      'continue)
     ((string=? cmd ",locals")
      (let ((eid (atomic-box-ref last-err-box))
            (idx (if (string-null? arg)
                     0
                     (let ((n (string->number arg)))
                       (if (exact-nonneg-int? n) n -1)))))
        (cond
         ((not eid) (format #t "(no recent eval error)~%"))
         ((< idx 0) (format #t "Usage: ,locals [FRAME-INDEX]~%"))
         (else
          (repl-print-description-result
           ((repl-be-inspect-slot be) eid (list 'frames idx))))))
      (force-output)
      'continue)
     ((string=? cmd ",evals")
      (let ((res ((repl-be-eval-list be))))
        (if (ok? res)
            (let ((evs (assq-ref (ok-value res) 'evals)))
              (if (null? evs)
                  (format #t "(no active evaluations)~%")
                  (for-each
                   (lambda (ev)
                     (format #t "  #~a in ~s (~a:~a)~%"
                             (assq-ref ev 'id)
                             (assq-ref ev 'module)
                             (assq-ref ev 'filename)
                             (assq-ref ev 'line)))
                   evs)))
            (format #t "ERROR: ~a~%" (repl-format-any-error (err-error res)))))
      (force-output)
      'continue)
     ((string=? cmd ",cancel")
      (let ((n (string->number arg)))
        (if (exact-pos-int? n)
            (begin
              ((repl-be-cancel-eval! be) n)
              (format #t "Cancel requested for eval #~a~%" n))
            (format #t "Usage: ,cancel EVAL-ID~%")))
      (force-output)
      'continue)
     (else
      (format #t "Unknown meta-command ~a (try ,help)~%" cmd)
      (force-output)
      'continue))))

;;; --- Non-blocking & regular-file stdin line reader ---

(define (repl-stdin-regular-file? in-fd)
  (if (not in-fd)
      #t
      (let ((st (false-if-exception (stat in-fd))))
        (and st (eq? (stat:type st) 'regular)))))

(define (repl-make-stdin-read-op stdin-mfd in-port buf)
  (make-managed-fd-operation
   stdin-mfd
   'read
   'repl-stdin-read
   (lambda (_fd)
     (call-with-prompt %repl-stdin-wb-tag
       (lambda ()
         (parameterize ((current-read-waiter
                         (lambda (_p) (abort-to-prompt %repl-stdin-wb-tag 'would-block))))
           (catch 'system-error
             (lambda ()
               (let ((n (get-bytevector-some! in-port
                                              buf 0 (bytevector-length buf))))
                 (if (eof-object? n)
                     (ok 0)
                     (ok n))))
             (lambda args
               (let ((eno (system-error-errno args)))
                 (if (or (= eno EAGAIN) (= eno EWOULDBLOCK) (= eno EINTR))
                     'would-block
                     (err (errno->kernel-error 'repl-stdin-read eno))))))))
       (lambda (_k _reason) 'would-block)))))

(define (repl-start-stdin-reader! line-chan stop-cond stop-box)
  (let* ((in-port (current-input-port))
         (in-fd (and (file-port? in-port)
                     (false-if-exception (fileno in-port))))
         (regular? (repl-stdin-regular-file? in-fd))
         (orig-flags (and in-fd
                          (not regular?)
                          (false-if-exception (fcntl in-fd F_GETFL))))
         (stdin-mfd (and in-fd
                         (not regular?)
                         (begin
                           (install-suspendable-ports!)
                           (when orig-flags
                             (false-if-exception
                              (fcntl in-fd F_SETFL (logior orig-flags O_NONBLOCK))))
                           (make-managed-fd in-fd #:guarded? #f)))))
    (define (restore-stdin!)
      (when (and in-fd orig-flags (not regular?))
        (false-if-exception (fcntl in-fd F_SETFL orig-flags))))
    (spawn-fiber
     (lambda ()
       (let ((dec (make-utf8-decoder #:mode 'lossy))
             (buf (make-bytevector 4096 0))
             (stop-op (wrap-operation (wait-operation stop-cond) (lambda () 'stopped)))
             (stopped? #f)
             (carry ""))
         (define (stopping?)
           (or stopped? (atomic-box-ref stop-box)))
         (define (emit-item! item)
           (if (stopping?)
               (begin
                 (set! stopped? #t)
                 #f)
               (let ((ev (perform-operation
                          (choice-operation
                           (wrap-operation (put-operation line-chan item) (lambda () 'sent))
                           stop-op))))
                 (if (eq? ev 'stopped)
                     (begin
                       (set! stopped? #t)
                       #f)
                     #t))))
         (define (push-text! text)
           (let ((combined (if (string-null? carry) text (string-append carry text))))
             (let split ((pos 0))
               (if (stopping?)
                   #f
                   (let ((nl (string-index combined #\newline pos)))
                     (if nl
                         (if (emit-item! (cons 'line (substring combined pos nl)))
                             (split (+ nl 1))
                             #f)
                         (begin
                           (set! carry (substring combined pos))
                           #t)))))))
         (with-exception-handler
           (lambda (_ex)
             (restore-stdin!)
             (emit-item! 'eof))
           (lambda ()
             (if regular?
                 (let loop ()
                   (unless (stopping?)
                     (let ((n (get-bytevector-some! in-port
                                                    buf 0 (bytevector-length buf))))
                       (cond
                        ((eof-object? n)
                         (let ((fin (utf8-decoder-finish! dec)))
                           (when (ok? fin) (push-text! (ok-value fin))))
                         (unless (or (stopping?) (string-null? carry))
                           (emit-item! (cons 'line carry))
                           (set! carry ""))
                         (unless (stopping?)
                           (emit-item! 'eof)))
                        (else
                         (let ((s (utf8-decoder-feed! dec buf 0 n)))
                           (when (ok? s) (push-text! (ok-value s))))
                         (unless (stopping?)
                           (yield-current-task)
                           (loop)))))))
                 (let loop ()
                   (unless (stopping?)
                     (let ((r (perform-operation
                               (choice-operation (repl-make-stdin-read-op stdin-mfd in-port buf)
                                                 stop-op))))
                       (cond
                        ((eq? r 'stopped) (set! stopped? #t) #t)
                        ((or (err? r) (= (ok-value r) 0))
                         (let ((fin (utf8-decoder-finish! dec)))
                           (when (ok? fin) (push-text! (ok-value fin))))
                         (unless (or (stopping?) (string-null? carry))
                           (emit-item! (cons 'line carry))
                           (set! carry ""))
                         (unless (stopping?)
                           (emit-item! 'eof)))
                        (else
                         (let ((s (utf8-decoder-feed! dec buf 0 (ok-value r))))
                           (when (ok? s) (push-text! (ok-value s))))
                         (unless (stopping?)
                           (loop)))))))))
           #:unwind? #t)
         (restore-stdin!))))
    restore-stdin!))

(define (repl-run-session-loop! be banner stop-cond extra-stop-op)
  (let* ((tty? (false-if-exception (isatty? (current-input-port))))
         (line-chan (make-channel))
         (sigint-chan (make-channel))
         (stop-box (make-atomic-box #f))
         (last-err-box (make-atomic-box #f))
         (active-cancel-box (make-atomic-box #f))
         (watcher-res (make-signal-watcher (list GM_SIGINT GM_SIGTERM GM_SIGHUP)))
         (watcher (and (ok? watcher-res) (ok-value watcher-res)))
         (restore-stdin! (repl-start-stdin-reader! line-chan stop-cond stop-box)))
    (define (trigger-stop!)
      (atomic-box-set! stop-box #t)
      (signal-condition! stop-cond))
    (when watcher
      (spawn-fiber
       (lambda ()
         (let ((stop-op (wrap-operation (wait-operation stop-cond) (lambda () 'stopped))))
           (let loop ()
             (let ((s (perform-operation
                       (choice-operation (signal-watcher-operation watcher) stop-op))))
               (cond
                ((or (eq? s 'stopped) (err? s)) #t)
                (else
                 (let ((sig (signal-info-signo (ok-value s))))
                   (cond
                    ((= sig GM_SIGINT)
                     (let ((ccond (atomic-box-ref active-cancel-box)))
                       (if ccond
                           (signal-condition! ccond)
                           (perform-operation
                            (choice-operation (put-operation sigint-chan 'sigint)
                                              stop-op))))
                     (loop))
                    (else
                     (trigger-stop!))))))))))))
    (when (and tty? banner)
      (display banner)
      (newline)
      (force-output))
    (define (print-prompt! continuation?)
      (when tty?
        (if continuation?
            (display "... ")
            (format #t "guixmacs@~s> " ((repl-be-get-module be))))
        (force-output)))
    (let ((stop-op (wrap-operation (wait-operation stop-cond) (lambda () 'stopped))))
      (define (next-event)
        (if extra-stop-op
            (perform-operation
             (choice-operation (get-operation line-chan)
                               (get-operation sigint-chan)
                               stop-op
                               extra-stop-op))
            (perform-operation
             (choice-operation (get-operation line-chan)
                               (get-operation sigint-chan)
                               stop-op))))
      (let ((stopped-by-remote? #f))
        (with-exception-handler
          (lambda (ex)
            (trigger-stop!)
            (restore-stdin!)
            (when watcher (close-signal-watcher! watcher))
            (raise-exception ex))
          (lambda ()
            (let loop ((accum ""))
              (print-prompt! (not (string-null? accum)))
              (let ((ev (next-event)))
                (cond
                 ((eq? ev 'eof)
                  (unless (string-null? (repl-trim-string accum))
                    (repl-print-eval-result ((repl-be-eval-region be) accum #f) last-err-box))
                  (when tty? (newline) (force-output)))
                 ((eq? ev 'stopped)
                  (set! stopped-by-remote? #t)
                  (when tty? (newline) (force-output)))
                 ((eq? ev 'sigint)
                  (when tty? (display "\n(interrupted)\n") (force-output))
                  (loop ""))
                 ((and (pair? ev) (eq? (car ev) 'line))
                  (let* ((line (cdr ev))
                         (trimmed (repl-trim-string line)))
                    (cond
                     ((and (string-null? accum) (string-null? trimmed))
                      (loop ""))
                     ((and (string-null? accum) (char=? (string-ref trimmed 0) #\,))
                      (if (eq? (repl-dispatch-meta-command! be trimmed last-err-box) 'quit)
                          (trigger-stop!)
                          (loop "")))
                     (else
                      (let ((next-accum (if (string-null? accum)
                                            line
                                            (string-append accum "\n" line))))
                        (if (repl-sexp-incomplete? next-accum)
                            (loop next-accum)
                            (let ((ccond (make-condition)))
                              (atomic-box-set! active-cancel-box ccond)
                              (let ((res ((repl-be-eval-region be)
                                          next-accum (wait-operation ccond))))
                                (atomic-box-set! active-cancel-box #f)
                                (repl-print-eval-result res last-err-box))
                              (loop ""))))))))
                 (else (loop accum))))))
          #:unwind? #t)
        (trigger-stop!)
        (restore-stdin!)
        (when watcher (close-signal-watcher! watcher))
        (if (and stopped-by-remote? (not tty?)) 1 0)))))

;;; --- Top-level CLI runners ---

(define* (run-interactive-repl #:key (image #f) (socket-path #f) (module '(guile-user)))
  (repl-warn-zero-rttime-once!)
  (let ((exit-code 0))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex)
           (format (current-error-port) "guixmacs: fatal error: ~s~%" ex)
           (set! exit-code 1))
         (lambda ()
           (repl-ignore-sigpipe!)
           (let* ((img (or image (make-live-image)))
                  (stop-cond (make-condition))
                  (srv-res (and socket-path
                                (start-repl-server #:image img
                                                   #:socket-path socket-path))))
             (cond
              ((and srv-res (err? srv-res))
               (format (current-error-port)
                       "guixmacs: failed to start REPL socket server: ~a~%"
                       (repl-format-any-error (err-error srv-res)))
               (set! exit-code 1))
              (else
               (let* ((srv (and srv-res (ok-value srv-res)))
                      (be (repl-make-local-backend img module))
                      (banner (format #f "guixmacs ~a (Guile ~a, ~a)~a — type ,help for commands"
                                      (gm-kernel-version)
                                      (effective-version)
                                      (gc-backend)
                                      (if srv
                                          (format #f " [socket: ~a]" (repl-server-socket-path srv))
                                          ""))))
                 (set! exit-code (repl-run-session-loop! be banner stop-cond #f))
                 (when srv
                   (stop-repl-server! srv)
                   (perform-operation (repl-server-stopped-operation srv))))))))
         #:unwind? #t))
     #:drain? #f)
    exit-code))

(define* (run-repl-daemon #:key (image #f) (socket-path #f))
  (repl-warn-zero-rttime-once!)
  (let ((exit-code 0))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex)
           (format (current-error-port) "guixmacs: fatal error: ~s~%" ex)
           (set! exit-code 1))
         (lambda ()
           (repl-ignore-sigpipe!)
           (let* ((img (or image (make-live-image)))
                  (path (or socket-path (default-repl-socket-path)))
                  (watcher-res (make-signal-watcher (list GM_SIGINT GM_SIGTERM GM_SIGHUP)))
                  (watcher (and (ok? watcher-res) (ok-value watcher-res))))
             (with-exception-handler
               (lambda (ex)
                 (when watcher (false-if-exception (close-signal-watcher! watcher)))
                 (raise-exception ex))
               (lambda ()
                 (let ((srv-res (start-repl-server #:image img #:socket-path path)))
                   (if (err? srv-res)
                       (begin
                         (when watcher (close-signal-watcher! watcher))
                         (format (current-error-port)
                                 "guixmacs: daemon failed to listen on ~a: ~a~%"
                                 path (repl-format-any-error (err-error srv-res)))
                         (set! exit-code 1))
                       (let ((srv (ok-value srv-res)))
                         (format #t "guixmacs daemon listening on ~a (pid ~a)~%"
                                 (repl-server-socket-path srv) (getpid))
                         (force-output)
                         (let ((ev (if watcher
                                       (perform-operation
                                        (choice-operation
                                         (wrap-operation (repl-server-stopped-operation srv)
                                                         (lambda () 'server-stopped))
                                         (wrap-operation (signal-watcher-operation watcher)
                                                         (lambda (_s) 'signal))))
                                       (begin
                                         (perform-operation (repl-server-stopped-operation srv))
                                         'server-stopped))))
                           (when (eq? ev 'signal)
                             (stop-repl-server! srv)
                             (perform-operation (repl-server-stopped-operation srv)))
                           (when watcher (close-signal-watcher! watcher))
                           (set! exit-code 0))))))
               #:unwind? #t)))
         #:unwind? #t))
     #:drain? #f)
    exit-code))

(define* (run-repl-client #:key (socket-path #f))
  (repl-warn-zero-rttime-once!)
  (let ((exit-code 0))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex)
           (format (current-error-port) "guixmacs: fatal error: ~s~%" ex)
           (set! exit-code 1))
         (lambda ()
           (let* ((path (or socket-path (default-repl-socket-path)))
                  (cres (repl-connect
                         path
                         #:client-name "guixmacs-cli"
                         #:on-error (lambda (e)
                                      (format (current-error-port)
                                              "guixmacs: server error: ~a~%"
                                              (repl-format-any-error e))
                                      (force-output (current-error-port))))))
             (if (err? cres)
                 (begin
                   (format (current-error-port)
                           "guixmacs: failed to connect to ~a: ~a~%"
                           path (repl-format-any-error (err-error cres)))
                   (set! exit-code 1))
                 (let* ((client (ok-value cres))
                        (info (repl-client-server-info client))
                        (be (repl-make-remote-backend client))
                        (stop-cond (make-condition))
                        (closed-op (wrap-operation (repl-client-closed-operation client)
                                                   (lambda () 'stopped)))
                        (banner (format #f "connected to guixmacs ~a (Guile ~a, ~a) at ~a — type ,help"
                                        (or (and (list? info) (assq-ref info 'guixmacs-version)) "?")
                                        (or (and (list? info) (assq-ref info 'guile-version)) "?")
                                        (or (and (list? info) (assq-ref info 'gc-backend)) "?")
                                        path)))
                   (let ((rc (repl-run-session-loop! be banner stop-cond closed-op)))
                     (set! exit-code
                           (if (and (= rc 0) (repl-client-last-error client)) 1 rc)))
                   (repl-client-close! client)))))
         #:unwind? #t))
     #:drain? #f)
    exit-code))

(define* (run-repl-oneshot #:key
                           (socket-path #f)
                           (mode 'eval)
                           (code #f)
                           (module '(guile-user))
                           (sexp? #f)
                           (method #f)
                           (params '()))
  "Run a one-shot RPC request (`mode = 'rpc') or remote evaluation (`mode = 'eval')
against a running guixmacs daemon without touching stdin or leaving hanging Fibers."
  (let ((exit-code 0))
    (run-fibers
     (lambda ()
       (with-exception-handler
         (lambda (ex)
           (format (current-error-port) "guixmacs: fatal error: ~s~%" ex)
           (set! exit-code 1))
         (lambda ()
           (repl-ignore-sigpipe!)
           (let* ((path (or socket-path (default-repl-socket-path)))
                  (watcher-res (make-signal-watcher (list GM_SIGINT GM_SIGTERM GM_SIGHUP)))
                  (watcher (and (ok? watcher-res) (ok-value watcher-res)))
                  (cancel-cond (make-condition))
                  (done-cond (make-condition))
                  (interrupted-box (make-atomic-box #f)))
             (when watcher
               (spawn-fiber
                (lambda ()
                  (let ((ev (perform-operation
                             (choice-operation
                              (wrap-operation (wait-operation done-cond) (lambda () 'done))
                              (wrap-operation (signal-watcher-operation watcher)
                                              (lambda (_s) 'signal))))))
                    (when (eq? ev 'signal)
                      (atomic-box-set! interrupted-box #t)
                      (signal-condition! cancel-cond))))))
             (let ((res
                    (with-exception-handler
                      (lambda (ex)
                        (signal-condition! done-cond)
                        (when watcher (false-if-exception (close-signal-watcher! watcher)))
                        (raise-exception ex))
                      (lambda ()
                        (call-with-repl-client
                         (lambda (client)
                           (let ((cancel-op (wait-operation cancel-cond)))
                             (if (eq? mode 'rpc)
                                 (repl-client-request client method params
                                                      #:cancel-operation cancel-op)
                                 (repl-client-eval-region client code
                                                          #:module module
                                                          #:cancel-operation cancel-op))))
                         path
                         #:client-name "guixmacs-oneshot"))
                      #:unwind? #t)))
               (signal-condition! done-cond)
               (when watcher (false-if-exception (close-signal-watcher! watcher)))
               (cond
                ((ok? res)
                 (let ((val (ok-value res)))
                   (cond
                    ((or (eq? mode 'rpc) sexp?)
                     (write val)
                     (newline)
                     (force-output))
                    (else
                     (repl-print-eval-result res (make-atomic-box #f)))))
                 (set! exit-code 0))
                (else
                 (let ((e (err-error res)))
                   (if (and (eq? mode 'eval) (not sexp?))
                       (repl-print-eval-result res (make-atomic-box #f))
                       (begin
                         (if sexp?
                             (begin
                               (write (if (rpc-error? e)
                                          `(err (code . ,(rpc-error-code e))
                                                (message . ,(rpc-error-message e))
                                                (data . ,(rpc-error-data e)))
                                          `(err (message . ,(repl-format-any-error e))))
                                      (current-error-port))
                               (newline (current-error-port)))
                             (format (current-error-port)
                                     "guixmacs: ~a~%"
                                     (repl-format-any-error e)))
                         (force-output (current-error-port)))))
                 (set! exit-code (if (atomic-box-ref interrupted-box) 130 1)))))))
         #:unwind? #t))
     #:drain? #f)
    exit-code))
