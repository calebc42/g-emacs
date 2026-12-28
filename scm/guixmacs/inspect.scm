;;; guixmacs --- Data-first extensible introspection, describe-*, apropos & find-source
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs inspect)
  #:use-module ((srfi srfi-1) #:select (every filter))
  #:use-module ((srfi srfi-4) #:select (u32vector-ref))
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module ((guixmacs kernel raw) #:select (GM_ENOENT GM_EINVAL GM_EFBIG))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs util)
  #:use-module (guixmacs env)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs sumtree)
  #:use-module (guixmacs rope)
  #:use-module (guixmacs treesitter)
  #:use-module (guixmacs buffer)
  #:use-module (guixmacs display-map)
  #:use-module (guixmacs compose snapshot)
  #:use-module (guixmacs compose slot-table)
  #:use-module (guixmacs compose changelist)
  #:use-module (guixmacs compose runtime)
  #:use-module (guixmacs ui design)
  #:use-module (guixmacs tty surface)
  #:use-module (guixmacs tty ansi)
  #:use-module (guixmacs tty input)
  #:use-module ((guixmacs ui modifier)
                #:select (modifier?
                          modifier-elements
                          modifier-element-count
                          modifier-element?
                          me-type-tag
                          me-caps
                          me-props
                          modifier-node-chain?
                          modifier-chain-count
                          modifier-chain-attached?
                          modifier-chain-aggregate-mask
                          modifier-chain-modifier
                          modifier-chain->list
                          modifier-chain-owner))
  #:use-module ((guixmacs ui layout)
                #:select (layout-node?
                          layout-node-id
                          layout-node-tag
                          layout-node-attached?
                          layout-node-measured?
                          layout-node-placed?
                          layout-node-x
                          layout-node-y
                          layout-node-width
                          layout-node-height
                          layout-node-inner-width
                          layout-node-inner-height
                          layout-node-layout-dirty?
                          layout-node-child-layout-dirty?
                          layout-node-draw-dirty?
                          layout-node-child-draw-dirty?
                          layout-node-subtree-cap-mask
                          layout-node-children
                          layout-node-parent
                          layout-node-modifier-chain
                          layout-node-subcompose-state
                          focus-current-id))
  #:use-module ((guixmacs ui editor-surface)
                #:select (editor-view-state?
                          editor-view-buffer
                          editor-view-display-map
                          editor-view-display-snapshot
                          editor-view-point-anchor
                          editor-view-mark-anchor
                          editor-view-highlight-query
                          editor-view-point-offset
                          editor-view-point-display-point
                          editor-view-selection-range
                          editor-view-scroll-row
                          editor-view-scroll-col
                          editor-view-gutter-mode
                          editor-view-wrap-lines?
                          editor-view-cursor-shape
                          editor-view-cursor-visible?
                          editor-view-composable-block-count))
  #:use-module ((guixmacs applier headless)
                #:select (headless-session?
                          headless-session-disposed?
                          headless-width
                          headless-height
                          headless-focus-manager
                          headless-encoder
                          headless-theme
                          headless-stats
                          headless-lines
                          headless-cursor
                          headless-composition
                          headless-root
                          headless-surface
                          headless-input-parser))
  #:use-module (guixmacs kernel reactor)
  #:use-module (guixmacs kernel pool)
  #:use-module (guixmacs kernel pty)
  #:use-module ((guixmacs applier tty)
                #:select (tty-session?
                          tty-session-running?
                          tty-session-closed?
                          tty-session-fd
                          tty-session-raw-mode?
                          tty-session-width
                          tty-session-height
                          tty-session-headless
                          tty-session-composition
                          tty-session-root
                          tty-session-surface
                          tty-session-encoder
                          tty-session-focus-manager
                          tty-session-theme
                          tty-session-cursor-blink-visible?
                          tty-session-stats))
  #:use-module (guixmacs image)
  #:autoload (system vm program) (program?
                                  program-code
                                  program-source
                                  program-arguments-alist
                                  program-num-free-variables
                                  program-free-variable-ref)
  #:autoload (system vm debug) (find-program-arities
                                arity-nreq
                                arity-nopt
                                arity-has-rest?)
  #:export (;; Source locations
            <source-loc>
            make-source-loc
            source-loc?
            source-loc-filename
            source-loc-line
            source-loc-col
            source-loc-resolved-path
            format-source-loc
            source-loc->wire
            source-loc-excerpt
            ;; Structured descriptions
            <description>
            make-description
            description?
            description-kind
            description-name
            description-summary
            description-doc
            description-signature
            description-source
            description-module-name
            description-object-ref
            description-slots
            description-meta
            format-description
            description->wire
            ;; Apropos hits
            <apropos-hit>
            apropos-hit?
            apropos-hit-module
            apropos-hit-symbol
            apropos-hit-kind
            apropos-hit-exported?
            apropos-hit-summary
            apropos-hit-doc-line
            format-apropos-hits
            apropos-hit->wire
            ;; Extensible describer registry
            register-describer!
            unregister-describer!
            registered-describers
            ;; Core describe-* & inspection APIs
            describe
            describe-symbol
            describe-procedure
            describe-macro
            describe-module
            describe-record
            describe-object
            describe-image
            inspect-slot
            inspect-path
            find-source
            apropos))

;;; --- Constants ---

(define %inspect-max-collection-slots 32)
(define %inspect-max-module-slots 64)
(define %inspect-max-free-var-slots 32)
(define %inspect-max-list-scan 4096)
(define %inspect-max-source-bytes (* 2 1024 1024))
(define %inspect-max-i32 2147483647)
(define %inspect-max-excerpt-context 200)
(define %inspect-max-wire-nodes 2048)
(define %inspect-max-wire-string 16384)
(define %inspect-max-summary-string 1024)
(define %inspect-max-doc-string 16384)
(define %inspect-max-wire-bytes 262144)
(define %inspect-max-wire-slots 128)
(define %inspect-max-wire-symbol-chars 512)
(define %inspect-max-doc-line-chars 512)
(define %inspect-not-found (list 'gm-inspect-not-found))

;;; --- Record definitions ---

(define-hot-record-type <source-loc>
  (%make-source-loc filename line col resolved-path)
  source-loc?
  (filename source-loc-filename)
  (line source-loc-line)
  (col source-loc-col)
  (resolved-path source-loc-resolved-path))

(define-hot-record-type <description>
  (%make-description kind name summary doc signature source module-name
                     object-ref slots meta)
  description?
  (kind description-kind)
  (name description-name)
  (summary description-summary)
  (doc description-doc)
  (signature description-signature)
  (source description-source)
  (module-name description-module-name)
  (object-ref description-object-ref)
  (slots description-slots)
  (meta description-meta))

(define-hot-record-type <apropos-hit>
  (%make-apropos-hit module symbol kind exported? summary doc-line)
  apropos-hit?
  (module apropos-hit-module)
  (symbol apropos-hit-symbol)
  (kind apropos-hit-kind)
  (exported? apropos-hit-exported?)
  (summary apropos-hit-summary)
  (doc-line apropos-hit-doc-line))

;;; --- Validation & utility helpers ---

(define (inspect-assert-image who img)
  (unless (live-image? img)
    (raise-assertion-error who (format #f "expected live-image, got ~s" img))))

(define (inspect-assert-module-spec who mod)
  (unless (or (not mod) (module? mod) (symbol-list-nonempty? mod))
    (raise-assertion-error
     who
     (format #f "module must be #f, a module, or a non-empty list of symbols, got ~s" mod))))

(define (inspect-assert-source-loc who loc)
  (unless (source-loc? loc)
    (raise-assertion-error who (format #f "expected source-loc, got ~s" loc))))

(define (inspect-assert-description who desc)
  (unless (description? desc)
    (raise-assertion-error who (format #f "expected description, got ~s" desc))))

(define (inspect-first-line s)
  (and (string? s)
       (let* ((nl (string-index s #\newline))
              (line (if nl (substring s 0 nl) s)))
         (truncate-string line %inspect-max-doc-line-chars))))

(define (inspect-sort-symbols syms)
  (sort syms (lambda (a b)
               (string<? (symbol->string a) (symbol->string b)))))

(define (inspect-safe-repr val max-width)
  (safe-value-repr val
                   #:max-width max-width
                   #:max-string-chars 256
                   #:summarize-bytevectors? #t
                   #:truncate-output? #t))

(define (inspect-slot-cap img default-cap)
  (min default-cap (max 1 (- (live-image-object-limit img) 2))))

(define (inspect-resolve-module-source-path rel)
  (and (string? rel)
       (not (string-null? rel))
       (not (string-index rel #\nul))
       (search-path %load-path rel)))

(define (inspect-has-dotdot-segment? path)
  (let ((len (string-length path)))
    (let loop ((i 0))
      (if (>= i len)
          #f
          (let* ((slash (string-index path #\/ i))
                 (end (or slash len)))
            (if (and (= (- end i) 2)
                     (char=? (string-ref path i) #\.)
                     (char=? (string-ref path (+ i 1)) #\.))
                #t
                (if slash (loop (+ slash 1)) #f)))))))

(define (inspect-resolve-source-path filename)
  (and (string? filename)
       (not (string-null? filename))
       (not (string-index filename #\nul))
       (not (inspect-has-dotdot-segment? filename))
       (if (char=? (string-ref filename 0) #\/)
           (and (file-exists? filename) filename)
           (or (search-path %load-path filename)
               (and (file-exists? filename) filename)))))

(define (inspect-register-maybe img val)
  (if (unspecified? val)
      #f
      (image-register-object! img val)))

(define (inspect-make-slot img label val)
  (cons label (image-register-object! img val)))

;;; --- <source-loc> construction, formatting & excerpt reading ---

(define* (make-source-loc filename #:key (line #f) (col #f) (resolved-path #f))
  (unless (and (string? filename) (not (string-index filename #\nul)))
    (raise-assertion-error
     'make-source-loc
     (format #f "filename must be a NUL-free string, got ~s" filename)))
  (when (and line (not (exact-pos-int? line)))
    (raise-assertion-error
     'make-source-loc
     (format #f "line must be #f or a positive exact integer, got ~s" line)))
  (when (and col (not (exact-nonneg-int? col)))
    (raise-assertion-error
     'make-source-loc
     (format #f "col must be #f or a non-negative exact integer, got ~s" col)))
  (when (and resolved-path (not (and (string? resolved-path)
                                     (not (string-index resolved-path #\nul)))))
    (raise-assertion-error
     'make-source-loc
     (format #f "resolved-path must be #f or a NUL-free string, got ~s" resolved-path)))
  (%make-source-loc filename
                    line
                    col
                    (or resolved-path (inspect-resolve-source-path filename))))

(define (inspect-raw-src->source-loc src)
  (call-with-values (lambda () (extract-guile-source-loc src))
    (lambda (file line col)
      (and file
           (make-source-loc file #:line line #:col col)))))

(define (format-source-loc loc)
  (inspect-assert-source-loc 'format-source-loc loc)
  (let ((f (source-loc-filename loc))
        (l (source-loc-line loc))
        (c (source-loc-col loc)))
    (cond
     ((and l c) (format #f "~a:~a:~a" f l c))
     (l (format #f "~a:~a" f l))
     (else f))))

(define (source-loc->wire loc)
  (inspect-assert-source-loc 'source-loc->wire loc)
  `((filename . ,(bound-wire-string (source-loc-filename loc) 4096))
    (line . ,(source-loc-line loc))
    (col . ,(source-loc-col loc))
    (resolved-path . ,(and (source-loc-resolved-path loc)
                           (bound-wire-string (source-loc-resolved-path loc) 4096)))))

(define (inspect-slice-lines text lo hi)
  (let ((len (string-length text)))
    (let loop ((pos 0) (line-no 1) (acc '()))
      (if (or (>= pos len) (> line-no hi))
          (reverse acc)
          (let* ((nl (string-index text #\newline pos))
                 (line-end (or nl len))
                 (next-pos (if nl (+ nl 1) len)))
            (loop next-pos
                  (+ line-no 1)
                  (if (>= line-no lo)
                      (cons (cons line-no (substring text pos line-end)) acc)
                      acc)))))))

(define* (source-loc-excerpt loc #:key (before 2) (after 8) (max-bytes %inspect-max-source-bytes))
  (inspect-assert-source-loc 'source-loc-excerpt loc)
  (unless (exact-nonneg-int? before)
    (raise-assertion-error
     'source-loc-excerpt
     (format #f "before must be a non-negative exact integer, got ~s" before)))
  (unless (exact-nonneg-int? after)
    (raise-assertion-error
     'source-loc-excerpt
     (format #f "after must be a non-negative exact integer, got ~s" after)))
  (unless (and (exact-pos-int? max-bytes) (<= max-bytes %inspect-max-i32))
    (raise-assertion-error
     'source-loc-excerpt
     (format #f "max-bytes must be an exact integer in [1, ~a], got ~s"
             %inspect-max-i32 max-bytes)))
  (let ((path (or (source-loc-resolved-path loc)
                  (inspect-resolve-source-path (source-loc-filename loc)))))
    (if (not path)
        (err (make-kernel-error 'source-loc-excerpt
                                GM_ENOENT
                                (format #f "source file not found: ~a"
                                        (source-loc-filename loc))))
        (result-and-then
         (read-regular-file-utf8 'source-loc-excerpt path max-bytes)
         (lambda (text)
           (let* ((center (or (source-loc-line loc) 1))
                  (capped-before (min before %inspect-max-excerpt-context))
                  (capped-after (min after %inspect-max-excerpt-context))
                  (lo (max 1 (- center capped-before)))
                  (hi (+ center capped-after)))
             (ok (inspect-slice-lines text lo hi))))))))

;;; --- <description> constructor & wire sanitization ---

(define* (make-description kind summary
                           #:key
                           (name #f)
                           (doc #f)
                           (signature #f)
                           (source #f)
                           (module-name #f)
                           (object-ref #f)
                           (slots '())
                           (meta '()))
  (unless (symbol? kind)
    (raise-assertion-error 'make-description
                           (format #f "kind must be a symbol, got ~s" kind)))
  (unless (string? summary)
    (raise-assertion-error 'make-description
                           (format #f "summary must be a string, got ~s" summary)))
  (when (and doc (not (string? doc)))
    (raise-assertion-error 'make-description
                           (format #f "doc must be #f or a string, got ~s" doc)))
  (when (and source (not (source-loc? source)))
    (raise-assertion-error 'make-description
                           (format #f "source must be #f or a source-loc, got ~s" source)))
  (when (and object-ref (not (object-ref? object-ref)))
    (raise-assertion-error 'make-description
                           (format #f "object-ref must be #f or an object-ref, got ~s" object-ref)))
  (unless (and (list? slots)
               (every (lambda (s)
                        (and (pair? s)
                             (or (symbol? (car s))
                                 (string? (car s))
                                 (exact-nonneg-int? (car s)))
                             (object-ref? (cdr s))))
                      slots))
    (raise-assertion-error
     'make-description
     (format #f "slots must be a list of (label . <object-ref>) pairs, got ~s" slots)))
  (unless (list? meta)
    (raise-assertion-error 'make-description
                           (format #f "meta must be a list, got ~s" meta)))
  (%make-description kind name summary doc signature source module-name
                     object-ref slots meta))

(define (inspect-object-ref->wire ref)
  (and ref (object-ref->wire ref #:max-repr-bytes 512)))

(define (inspect-wire-charge-bytes! budget n)
  (set-cdr! budget (max 0 (- (cdr budget) n))))

(define (inspect-wire-sanitize-string s budget)
  (let ((rem (cdr budget)))
    (if (<= rem 0)
        "#<truncated>"
        (call-with-values
          (lambda () (bound-wire-string/used s (min %inspect-max-wire-string rem)))
          (lambda (res used)
            (inspect-wire-charge-bytes! budget used)
            res)))))

(define (inspect-wire-sanitize val depth budget)
  (cond
   ((or (<= (car budget) 0) (<= (cdr budget) 0)) "#<truncated>")
   (else
    (set-car! budget (- (car budget) 1))
    (cond
     ((>= depth 8)
      (inspect-wire-charge-bytes! budget 8)
      "#<...>")
     ((string? val)
      (inspect-wire-sanitize-string val budget))
     ((or (boolean? val) (null? val) (char? val))
      (inspect-wire-charge-bytes! budget 8)
      val)
     ((symbol? val)
      (let* ((s (symbol->string val))
             (slen (string-length s)))
        (if (and (<= slen %inspect-max-wire-symbol-chars)
                 (<= (* slen 4) (cdr budget)))
            (begin
              (inspect-wire-charge-bytes! budget (max 4 (+ slen 2)))
              val)
            (inspect-wire-sanitize-string s budget))))
     ((number? val)
      (let ((huge (huge-number-repr val)))
        (cond
         (huge
          (inspect-wire-charge-bytes! budget (+ (string-length huge) 2))
          huge)
         ((and (real? val) (finite? val))
          (inspect-wire-charge-bytes! budget 24)
          val)
         (else
          (inspect-wire-sanitize-string (inspect-safe-repr val 120) budget)))))
     ((bytevector? val)
      (let ((s (format #f "#vu8(~a bytes)" (bytevector-length val))))
        (inspect-wire-charge-bytes! budget (+ (string-length s) 2))
        s))
     ((source-loc? val)
      (inspect-wire-charge-bytes! budget 256)
      (source-loc->wire val))
     ((object-ref? val)
      (inspect-wire-charge-bytes! budget 256)
      (inspect-object-ref->wire val))
     ((os-path? val)
      (inspect-wire-sanitize-string (os-path->display-string val) budget))
     ((pair? val)
      (inspect-wire-charge-bytes! budget 4)
      (let loop ((cur val) (n 0) (acc '()))
        (cond
         ((null? cur) (reverse acc))
         ((or (<= (car budget) 0) (<= (cdr budget) 0)) (reverse (cons '... acc)))
         ((>= n 128) (reverse (cons '... acc)))
         ((pair? cur)
          (loop (cdr cur)
                (+ n 1)
                (cons (inspect-wire-sanitize (car cur) (+ depth 1) budget) acc)))
         (else
          (let ((tail (inspect-wire-sanitize cur (+ depth 1) budget)))
            (let build ((rev acc) (res tail))
              (if (null? rev)
                  res
                  (build (cdr rev) (cons (car rev) res)))))))))
     ((vector? val)
      (inspect-wire-charge-bytes! budget 4)
      (let ((len (min (vector-length val) 64)))
        (let loop ((i 0) (acc '()))
          (cond
           ((>= i len) (reverse acc))
           ((or (<= (car budget) 0) (<= (cdr budget) 0)) (reverse (cons '... acc)))
           (else
            (loop (+ i 1)
                  (cons (inspect-wire-sanitize (vector-ref val i) (+ depth 1) budget) acc)))))))
     (else
      (inspect-wire-sanitize-string (inspect-safe-repr val 120) budget))))))

(define (description->wire desc)
  (inspect-assert-description 'description->wire desc)
  (let ((budget (cons %inspect-max-wire-nodes %inspect-max-wire-bytes))
        (wire-slots (inspect-take-up-to %inspect-max-wire-slots (description-slots desc))))
    `((kind . ,(description-kind desc))
      (name . ,(inspect-wire-sanitize (description-name desc) 0 budget))
      (summary . ,(bound-wire-string (description-summary desc) %inspect-max-summary-string))
      (doc . ,(and (description-doc desc)
                   (bound-wire-string (description-doc desc) %inspect-max-doc-string)))
      (signature . ,(inspect-wire-sanitize (description-signature desc) 0 budget))
      (source . ,(and (description-source desc)
                      (source-loc->wire (description-source desc))))
      (module-name . ,(inspect-wire-sanitize (description-module-name desc) 0 budget))
      (object-ref . ,(inspect-object-ref->wire (description-object-ref desc)))
      (slots . ,(map (lambda (pair)
                       (cons (inspect-wire-sanitize (car pair) 0 budget)
                             (inspect-object-ref->wire (cdr pair))))
                     wire-slots))
      (meta . ,(inspect-wire-sanitize (description-meta desc) 0 budget)))))

(define (apropos-hit->wire hit)
  (unless (apropos-hit? hit)
    (raise-assertion-error 'apropos-hit->wire
                           (format #f "expected apropos-hit, got ~s" hit)))
  `((module . ,(apropos-hit-module hit))
    (symbol . ,(apropos-hit-symbol hit))
    (kind . ,(apropos-hit-kind hit))
    (exported? . ,(apropos-hit-exported? hit))
    (summary . ,(bound-wire-string (apropos-hit-summary hit) %inspect-max-doc-line-chars))
    (doc-line . ,(and (apropos-hit-doc-line hit)
                      (bound-wire-string (apropos-hit-doc-line hit) %inspect-max-doc-line-chars)))))

;;; --- Extensible describer registry ---

(define-hot-record-type <describer-entry>
  (%make-describer-entry name priority seq pred handler)
  describer-entry?
  (name describer-entry-name)
  (priority describer-entry-priority)
  (seq describer-entry-seq)
  (pred describer-entry-pred)
  (handler describer-entry-handler))

;; Single lock-free atomic box holding `(seq . sorted-entries)' (INV-F1)
(define-once %describer-state-box (make-atomic-box (cons 0 '())))

(define (inspect-sort-describers entries)
  (sort entries
        (lambda (a b)
          (let ((pa (describer-entry-priority a))
                (pb (describer-entry-priority b)))
            (if (= pa pb)
                (< (describer-entry-seq a) (describer-entry-seq b))
                (> pa pb))))))

(define* (register-describer! name pred handler #:key (priority 0))
  (unless (symbol? name)
    (raise-assertion-error 'register-describer!
                           (format #f "name must be a symbol, got ~s" name)))
  (unless (procedure? pred)
    (raise-assertion-error 'register-describer!
                           (format #f "pred must be a procedure, got ~s" pred)))
  (unless (procedure? handler)
    (raise-assertion-error 'register-describer!
                           (format #f "handler must be a procedure, got ~s" handler)))
  (unless (and (integer? priority) (exact? priority))
    (raise-assertion-error 'register-describer!
                           (format #f "priority must be an exact integer, got ~s" priority)))
  (let loop ()
    (let* ((st (atomic-box-ref %describer-state-box))
           (seq (+ (car st) 1))
           (cur (cdr st))
           (filtered (filter (lambda (e) (not (eq? (describer-entry-name e) name))) cur))
           (entry (%make-describer-entry name priority seq pred handler))
           (next (cons seq (inspect-sort-describers (cons entry filtered)))))
      (unless (eq? (atomic-box-compare-and-swap! %describer-state-box st next) st)
        (loop))))
  name)

(define (unregister-describer! name)
  (unless (symbol? name)
    (raise-assertion-error 'unregister-describer!
                           (format #f "name must be a symbol, got ~s" name)))
  (let loop ()
    (let* ((st (atomic-box-ref %describer-state-box))
           (cur (cdr st))
           (before (length cur))
           (after (filter (lambda (e) (not (eq? (describer-entry-name e) name))) cur))
           (removed? (< (length after) before)))
      (if (not removed?)
          #f
          (let ((next (cons (car st) after)))
            (if (eq? (atomic-box-compare-and-swap! %describer-state-box st next) st)
                #t
                (loop)))))))

(define (registered-describers)
  (map describer-entry-name (cdr (atomic-box-ref %describer-state-box))))

(define (inspect-lookup-describer-entry val)
  (let loop ((rest (cdr (atomic-box-ref %describer-state-box))))
    (if (null? rest)
        #f
        (let ((e (car rest)))
          (if (false-if-exception ((describer-entry-pred e) val))
              e
              (loop (cdr rest)))))))

(define (inspect-try-custom-describers img val ref)
  (let loop ((rest (cdr (atomic-box-ref %describer-state-box))))
    (if (null? rest)
        #f
        (let ((e (car rest)))
          (if (false-if-exception ((describer-entry-pred e) val))
              (let ((res (with-exception-handler
                           (lambda (_ex) #f)
                           (lambda ()
                             (let ((d ((describer-entry-handler e) img val ref)))
                               (and (description? d) d)))
                           #:unwind? #t)))
                (or res (loop (cdr rest))))
              (loop (cdr rest)))))))

;;; --- Procedure, Macro, Module & Record describers ---

(define (inspect-procedure-signature proc)
  (let ((alist (and (program? proc)
                    (false-if-exception (program-arguments-alist proc)))))
    (if alist
        alist
        (let ((arities (and (program? proc)
                            (false-if-exception (find-program-arities (program-code proc))))))
          (if (and (list? arities) (not (null? arities)))
              (map (lambda (ar)
                     `((required . ,(arity-nreq ar))
                       (optional . ,(arity-nopt ar))
                       (rest? . ,(arity-has-rest? ar))))
                   arities)
              (let ((min-ar (false-if-exception (procedure-minimum-arity proc))))
                (and min-ar
                     `((required . ,(car min-ar))
                       (optional . ,(cadr min-ar))
                       (rest? . ,(caddr min-ar))))))))))

(define (inspect-procedure-free-var-slots img proc)
  (if (not (program? proc))
      '()
      (let ((n (or (false-if-exception (program-num-free-variables proc)) 0)))
        (let ((cap (min n (inspect-slot-cap img %inspect-max-free-var-slots))))
          (let loop ((i 0) (acc '()))
            (if (>= i cap)
                (reverse acc)
                (let* ((val (with-exception-handler
                              (lambda (_ex) #f)
                              (lambda () (program-free-variable-ref proc i))
                              #:unwind? #t))
                       (label (string->symbol (format #f "free-~a" i))))
                  (loop (+ i 1)
                        (cons (inspect-make-slot img label val) acc)))))))))

(define (inspect-describe-procedure/ref img proc ref)
  (let* ((pname (false-if-exception (procedure-name proc)))
         (raw-doc (false-if-exception (procedure-documentation proc)))
         (doc (and (string? raw-doc) raw-doc))
         (sig (inspect-procedure-signature proc))
         (raw-src (and (program? proc)
                       (false-if-exception (program-source proc 0))))
         (loc (and raw-src (inspect-raw-src->source-loc raw-src)))
         (fvars (inspect-procedure-free-var-slots img proc))
         (nfree (if (program? proc)
                    (or (false-if-exception (program-num-free-variables proc)) 0)
                    0)))
    (make-description
     'procedure
     (if pname
         (format #f "procedure ~a" pname)
         (object-ref-repr ref))
     #:name pname
     #:doc doc
     #:signature sig
     #:source loc
     #:object-ref ref
     #:slots fvars
     #:meta `((program? . ,(program? proc))
              (free-variables . ,nfree)))))

(define (describe-procedure img proc)
  (inspect-assert-image 'describe-procedure img)
  (unless (procedure? proc)
    (raise-assertion-error 'describe-procedure
                           (format #f "expected procedure, got ~s" proc)))
  (inspect-describe-procedure/ref img proc (image-register-object! img proc)))

(define (inspect-describe-macro/ref img mac ref)
  (let* ((mname (false-if-exception (macro-name mac)))
         (mtype (false-if-exception (macro-type mac)))
         (tf (false-if-exception (macro-transformer mac)))
         (raw-src (and (procedure? tf)
                       (program? tf)
                       (false-if-exception (program-source tf 0))))
         (loc (and raw-src (inspect-raw-src->source-loc raw-src)))
         (raw-doc (and (procedure? tf)
                       (false-if-exception (procedure-documentation tf))))
         (doc (and (string? raw-doc) raw-doc))
         (slots (if tf
                    (list (inspect-make-slot img 'transformer tf))
                    '())))
    (make-description
     'macro
     (if mname
         (format #f "macro ~a (~a)" mname mtype)
         (format #f "macro (~a)" mtype))
     #:name mname
     #:doc doc
     #:source loc
     #:object-ref ref
     #:slots slots
     #:meta `((macro-type . ,mtype)))))

(define (describe-macro img mac)
  (inspect-assert-image 'describe-macro img)
  (unless (macro? mac)
    (raise-assertion-error 'describe-macro
                           (format #f "expected macro, got ~s" mac)))
  (inspect-describe-macro/ref img mac (image-register-object! img mac)))

(define (inspect-binding-kind val)
  (cond
   ((macro? val) 'macro)
   ((procedure? val) 'procedure)
   ((contract? val) 'contract)
   ((wire-schema? val) 'wire-schema)
   (else 'value)))

(define (inspect-module-binding-names mod)
  (if (not mod)
      '()
      (inspect-sort-symbols
       (hash-map->list (lambda (sym _var) sym) (module-obarray mod)))))

(define (inspect-module-exports mod)
  (let ((iface (module-public-interface mod)))
    (if iface
        (inspect-module-binding-names iface)
        '())))

(define (inspect-describe-module/ref img mod ref)
  (let* ((mname (module-name mod))
         (rel (and (symbol-list-nonempty? mname)
                   (module-name->rel-path mname)))
         (resolved (and rel (inspect-resolve-module-source-path rel)))
         (loc (and resolved (make-source-loc rel #:resolved-path resolved)))
         (uses (filter (lambda (n) (and n (not (equal? n mname))))
                       (map module-name (module-uses mod))))
         (exports (inspect-module-exports mod))
         (locals (inspect-module-binding-names mod))
         (export-set (let ((ht (make-hash-table (max 16 (length exports)))))
                       (for-each (lambda (s) (hashq-set! ht s #t)) exports)
                       ht))
         (internal-only (filter (lambda (s) (not (hashq-ref export-set s))) locals))
         (slot-cap (inspect-slot-cap img %inspect-max-module-slots))
         (cat-procs '())
         (cat-macros '())
         (cat-contracts '())
         (cat-vals '())
         (slots '())
         (slot-count 0))
    (for-each
     (lambda (sym)
       (let ((var (module-variable mod sym)))
         (when (and var (variable-bound? var))
           (let* ((val (variable-ref var))
                  (k (inspect-binding-kind val)))
             (case k
               ((procedure) (set! cat-procs (cons sym cat-procs)))
               ((macro) (set! cat-macros (cons sym cat-macros)))
               ((contract) (set! cat-contracts (cons sym cat-contracts)))
               (else (set! cat-vals (cons sym cat-vals))))
             (when (< slot-count slot-cap)
               (set! slots (cons (inspect-make-slot img sym val) slots))
               (set! slot-count (+ slot-count 1)))))))
     exports)
    (let* ((reloads (live-image-reloads img))
           (reload-entry (and mname (assoc mname reloads)))
           (reload-rep (and reload-entry (cdr reload-entry)))
           (final-slots (let ((base (reverse slots)))
                          (if reload-rep
                              (cons (inspect-make-slot img 'last-reload reload-rep) base)
                              base))))
      (make-description
       'module
       (format #f "module ~s (~a exports, ~a internals)"
               mname (length exports) (length internal-only))
       #:name mname
       #:source loc
       #:module-name mname
       #:object-ref ref
       #:slots final-slots
       #:meta `((uses . ,uses)
                (export-count . ,(length exports))
                (internal-count . ,(length internal-only))
                (exports . ,exports)
                (internals . ,internal-only)
                (procedures . ,(reverse cat-procs))
                (macros . ,(reverse cat-macros))
                (contracts . ,(reverse cat-contracts))
                (values . ,(reverse cat-vals))
                (truncated-slots? . ,(> (length exports) slot-cap))
                (reloaded? . ,(and reload-rep #t)))))))

(define (describe-module img mod-or-name)
  (inspect-assert-image 'describe-module img)
  (cond
   ((module? mod-or-name)
    (ok (inspect-describe-module/ref img mod-or-name (image-register-object! img mod-or-name))))
   ((symbol-list-nonempty? mod-or-name)
    (let ((mod (resolve-module mod-or-name #f #:ensure #f)))
      (if mod
          (ok (inspect-describe-module/ref img mod (image-register-object! img mod)))
          (err (make-kernel-error 'describe-module
                                  GM_ENOENT
                                  (format #f "module ~s is not loaded" mod-or-name))))))
   (else
    (raise-assertion-error
     'describe-module
     (format #f "expected module or non-empty symbol list, got ~s" mod-or-name)))))

(define (inspect-describe-record/ref img rec ref)
  (let* ((rtd (record-type-descriptor rec))
         (rname (or (false-if-exception (record-type-name rtd)) 'record))
         (fields (or (false-if-exception (record-type-fields rtd)) '()))
         (cap (inspect-slot-cap img (length fields)))
         (slots (let loop ((rest fields) (i 0) (acc '()))
                  (if (or (null? rest) (>= i cap))
                      (reverse acc)
                      (let* ((fname (car rest))
                             (acc-fn (record-accessor rtd fname))
                             (val (with-exception-handler
                                    (lambda (_ex) "#<unreadable>")
                                    (lambda () (acc-fn rec))
                                    #:unwind? #t)))
                        (loop (cdr rest) (+ i 1)
                              (cons (inspect-make-slot img fname val) acc)))))))
    (make-description
     'record
     (format #f "record ~a (~a fields)" rname (length fields))
     #:name rname
     #:signature fields
     #:object-ref ref
     #:slots slots
     #:meta `((record-type . ,rname)
              (field-count . ,(length fields))))))

(define (describe-record img rec)
  (inspect-assert-image 'describe-record img)
  (unless (and (record? rec) (not (record-type? rec)))
    (raise-assertion-error 'describe-record
                           (format #f "expected record instance, got ~s" rec)))
  (inspect-describe-record/ref img rec (image-register-object! img rec)))

;;; --- Cycle-safe collection & generic value describers ---

(define (inspect-describe-pair img val ref)
  ;; Tortoise/hare + bounded slot capture: terminates in O(1) on cyclic or huge lists.
  (let ((slot-cap (inspect-slot-cap img %inspect-max-collection-slots)))
    (let loop ((cur val) (slow val) (step 0) (slots '()))
      (cond
       ((null? cur)
        (make-description
         'pair
         (format #f "list (length ~a)" step)
         #:object-ref ref
         #:slots (reverse slots)
         #:meta `((proper-list? . #t)
                  (cyclic? . #f)
                  (total-length . ,step)
                  (truncated? . ,(> step slot-cap)))))
       ((not (pair? cur))
        (let ((final-slots (if (< step slot-cap)
                               (reverse (cons (inspect-make-slot img 'tail cur) slots))
                               (reverse slots))))
          (make-description
           'pair
           (format #f "improper list (~a pairs + tail)" step)
           #:object-ref ref
           #:slots final-slots
           #:meta `((proper-list? . #f)
                    (cyclic? . #f)
                    (total-length . ,step)
                    (truncated? . ,(> step slot-cap))))))
       ((and (> step 0) (eq? cur slow))
        (make-description
         'pair
         (format #f "cyclic list (detected within ~a steps)" step)
         #:object-ref ref
         #:slots (reverse slots)
         #:meta `((proper-list? . #f)
                  (cyclic? . #t)
                  (truncated? . #t))))
       ((>= step %inspect-max-list-scan)
        (make-description
         'pair
         (format #f "list (length >= ~a)" step)
         #:object-ref ref
         #:slots (reverse slots)
         #:meta `((proper-list? . unknown)
                  (cyclic? . unknown)
                  (scanned-length . ,step)
                  (truncated? . #t))))
       (else
        (let ((next-slots (if (< step slot-cap)
                              (cons (inspect-make-slot img step (car cur)) slots)
                              slots))
              (next-slow (if (and (odd? step) (pair? slow))
                             (cdr slow)
                             slow)))
          (loop (cdr cur) next-slow (+ step 1) next-slots)))))))

(define (inspect-describe-vector img vec ref)
  (let* ((len (vector-length vec))
         (cap (min len (inspect-slot-cap img %inspect-max-collection-slots)))
         (slots (let loop ((i 0) (acc '()))
                  (if (>= i cap)
                      (reverse acc)
                      (loop (+ i 1)
                            (cons (inspect-make-slot img i (vector-ref vec i)) acc))))))
    (make-description
     'vector
     (format #f "vector (length ~a)" len)
     #:object-ref ref
     #:slots slots
     #:meta `((total-length . ,len)
              (truncated? . ,(> len cap))))))

(define (inspect-describe-bytevector img bv ref)
  (let* ((len (bytevector-length bv))
         (cap (min len (inspect-slot-cap img %inspect-max-collection-slots)))
         (slots (let loop ((i 0) (acc '()))
                  (if (>= i cap)
                      (reverse acc)
                      (loop (+ i 1)
                            (cons (inspect-make-slot img i (bytevector-u8-ref bv i)) acc))))))
    (make-description
     'bytevector
     (format #f "bytevector (~a bytes)" len)
     #:object-ref ref
     #:slots slots
     #:meta `((total-length . ,len)
              (utf8-valid? . ,(utf8-valid? bv))
              (truncated? . ,(> len cap))))))

(define (inspect-describe-hash-table img ht ref)
  (let ((cap (inspect-slot-cap img %inspect-max-collection-slots))
        (pairs '())
        (total 0))
    (hash-for-each
     (lambda (k v)
       (when (< total cap)
         (set! pairs (cons (cons (inspect-safe-repr k 80) (image-register-object! img v)) pairs)))
       (set! total (+ total 1)))
     ht)
    (make-description
     'hash-table
     (format #f "hash-table (~a entries)" total)
     #:object-ref ref
     #:slots (reverse pairs)
     #:meta `((total-length . ,total)
              (truncated? . ,(> total cap))))))

;;; --- Built-in M0 & M0.5 custom describers ---

(define (inspect-loaded-guixmacs-modules)
  (let ((root (resolve-module '(guixmacs) #f #:ensure #f))
        (visited (make-hash-table 32))
        (acc '()))
    (define (walk mod)
      (when (and mod (not (hashq-ref visited mod)))
        (hashq-set! visited mod #t)
        (let ((mname (module-name mod)))
          (when (symbol-list-nonempty? mname)
            (set! acc (cons mname acc))))
        (hash-for-each (lambda (_k sub) (walk sub)) (module-submodules mod))))
    (when root (walk root))
    (map cdr
         (sort (map (lambda (m) (cons (format #f "~s" m) m)) acc)
               (lambda (a b) (string<? (car a) (car b)))))))

(define (inspect-describe-image/ref img target-img ref recent)
  (let* ((env (detect-runtime-env))
         (uptime-ms (/ (live-image-uptime-ns target-img) 1000000.0))
         (active (image-active-evals target-img))
         (reloads (live-image-reloads target-img))
         (gm-mods (inspect-loaded-guixmacs-modules))
         (hook (live-image-debugger-hook target-img)))
    (make-description
     'image
     (format #f "guixmacs ~a live image (Guile ~a, ~a, ~a active evals)"
             (runtime-env-version env)
             (runtime-env-guile-version env)
             (runtime-env-gc-backend env)
             (length active))
     #:name 'live-image
     #:object-ref ref
     #:slots (list (inspect-make-slot img 'runtime-env env)
                   (inspect-make-slot img 'active-evals active)
                   (inspect-make-slot img 'reloads reloads)
                   (inspect-make-slot img 'recent-objects recent)
                   (inspect-make-slot img 'debugger-hook hook))
     #:meta `((version . ,(runtime-env-version env))
              (guile-version . ,(runtime-env-guile-version env))
              (gc-backend . ,(runtime-env-gc-backend env))
              (kernel-abi . ,(runtime-env-kernel-abi env))
              (uptime-ms . ,uptime-ms)
              (object-limit . ,(live-image-object-limit target-img))
              (active-eval-count . ,(length active))
              (reloaded-module-count . ,(length reloads))
              (guixmacs-modules . ,gm-mods)))))

(define (describe-image img)
  (inspect-assert-image 'describe-image img)
  ;; Snapshot recent objects BEFORE registering img itself.
  (let* ((recent (image-recent-objects img 10))
         (ref (image-register-object! img img)))
    (inspect-describe-image/ref img img ref recent)))

(define (inspect-register-builtin-describers!)
  (register-describer!
   'guixmacs:live-image live-image?
   (lambda (img val ref)
     (let* ((rid (and ref (object-ref-id ref)))
            (raw-recent (image-recent-objects val 11))
            (recent (if (and rid (eq? img val))
                        (inspect-take-up-to
                         10
                         (filter (lambda (r) (not (equal? (object-ref-id r) rid)))
                                 raw-recent))
                        (inspect-take-up-to 10 raw-recent))))
       (inspect-describe-image/ref img val ref recent)))
   #:priority 100)

  (register-describer!
   'guixmacs:eval-handle eval-handle?
   (lambda (img val ref)
     (make-description
      'eval-handle
      (format #f "eval #~a in ~s (~a)"
              (eval-handle-id val)
              (eval-handle-module-name val)
              (cond
               ((eval-handle-interrupted? val) "interrupted")
               ((eval-handle-done? val) "done")
               (else "running")))
      #:name (eval-handle-id val)
      #:source (make-source-loc (eval-handle-filename val)
                                #:line (+ (eval-handle-line val) 1))
      #:module-name (eval-handle-module-name val)
      #:object-ref ref
      #:meta `((id . ,(eval-handle-id val))
               (done? . ,(eval-handle-done? val))
               (interrupted? . ,(eval-handle-interrupted? val))
               (started-ns . ,(eval-handle-started-ns val)))))
   #:priority 100)

  (register-describer!
   'guixmacs:eval-outcome eval-outcome?
   (lambda (img val ref)
     (make-description
      'eval-outcome
      (format #f "eval-outcome (~a forms, ~a values, ~a ms)"
              (eval-outcome-forms-count val)
              (length (eval-outcome-values val))
              (/ (round (/ (eval-outcome-elapsed-ns val) 10000.0)) 100.0))
      #:module-name (eval-outcome-module-name val)
      #:object-ref ref
      #:slots (list (inspect-make-slot img 'values (eval-outcome-values val))
                    (inspect-make-slot img 'stdout (eval-outcome-stdout val))
                    (inspect-make-slot img 'stderr (eval-outcome-stderr val))
                    (inspect-make-slot img 'warnings (eval-outcome-warnings val)))
      #:meta `((forms-count . ,(eval-outcome-forms-count val))
               (elapsed-ns . ,(eval-outcome-elapsed-ns val)))))
   #:priority 100)

  (register-describer!
   'guixmacs:eval-error eval-error?
   (lambda (img val ref)
     (let* ((frames (eval-error-frames val))
            (ex (eval-error-exception val))
            (top-loc (and (pair? frames)
                          (stack-frame-filename (car frames))
                          (make-source-loc (stack-frame-filename (car frames))
                                           #:line (stack-frame-line (car frames))
                                           #:col (stack-frame-col (car frames)))))
            (base-slots (list (inspect-make-slot img 'frames frames)
                              (inspect-make-slot img 'stdout (eval-error-stdout val))
                              (inspect-make-slot img 'stderr (eval-error-stderr val))
                              (inspect-make-slot img 'warnings (eval-error-warnings val))))
            (slots (if ex
                       (cons (inspect-make-slot img 'exception ex) base-slots)
                       base-slots)))
       (make-description
        'eval-error
        (format #f "~a: ~a" (eval-error-kind val) (eval-error-message val))
        #:name (eval-error-kind val)
        #:source top-loc
        #:object-ref ref
        #:slots slots
        #:meta `((kind . ,(eval-error-kind val))
                 (message . ,(eval-error-message val))
                 (frame-count . ,(length frames))
                 (elapsed-ns . ,(eval-error-elapsed-ns val))))))
   #:priority 100)

  (register-describer!
   'guixmacs:stack-frame stack-frame?
   (lambda (img val ref)
     (let* ((fname (stack-frame-filename val))
            (loc (and fname
                      (make-source-loc fname
                                       #:line (stack-frame-line val)
                                       #:col (stack-frame-col val))))
            (bindings (stack-frame-bindings val)))
       (make-description
        'stack-frame
        (format #f "frame #~a: ~a~a"
                (stack-frame-index val)
                (or (stack-frame-proc-name val) "<anonymous>")
                (if loc (format #f " at ~a" (format-source-loc loc)) ""))
        #:name (stack-frame-proc-name val)
        #:source loc
        #:object-ref ref
        #:slots bindings
        #:meta `((index . ,(stack-frame-index val))
                 (binding-count . ,(length bindings))))))
   #:priority 100)

  (register-describer!
   'guixmacs:reload-report reload-report?
   (lambda (img val ref)
     (let* ((p (reload-report-path val))
            (pstr (os-path->display-string p)))
       (make-description
        'reload-report
        (format #f "reload ~s (~a forms, +~a/-~a exports)"
                (reload-report-module-name val)
                (reload-report-forms-count val)
                (length (reload-report-added-exports val))
                (length (reload-report-removed-exports val)))
        #:name (reload-report-module-name val)
        #:source (make-source-loc pstr #:resolved-path pstr)
        #:module-name (reload-report-module-name val)
        #:object-ref ref
        #:slots (list (inspect-make-slot img 'path p)
                      (inspect-make-slot img 'added-exports (reload-report-added-exports val))
                      (inspect-make-slot img 'removed-exports (reload-report-removed-exports val)))
        #:meta `((forms-count . ,(reload-report-forms-count val))
                 (previous-exports . ,(reload-report-previous-exports val))
                 (current-exports . ,(reload-report-current-exports val))
                 (added-exports . ,(reload-report-added-exports val))
                 (removed-exports . ,(reload-report-removed-exports val))
                 (elapsed-ns . ,(reload-report-elapsed-ns val))))))
   #:priority 100)

  (register-describer!
   'guixmacs:contract contract?
   (lambda (img val ref)
     (make-description
      'contract
      (format #f "contract ~a (~a ops)"
              (contract-name val)
              (length (contract-operations val)))
      #:name (contract-name val)
      #:signature (contract-specs val)
      #:object-ref ref
      #:meta `((operations . ,(contract-operations val))
               (specs . ,(contract-specs val)))))
   #:priority 100)

  (register-describer!
   'guixmacs:implementation implementation?
   (lambda (img val ref)
     (let ((c (implementation-contract val)))
       (make-description
        'implementation
        (format #f "implementation ~a of ~a"
                (implementation-name val)
                (contract-name c))
        #:name (implementation-name val)
        #:object-ref ref
        #:slots (list (inspect-make-slot img 'contract c))
        #:meta `((contract . ,(contract-name c))
                 (operations . ,(contract-operations c))))))
   #:priority 100)

  (register-describer!
   'guixmacs:wire-schema wire-schema?
   (lambda (img val ref)
     (let ((tags (wire-schema-tags val)))
       (make-description
        'wire-schema
        (format #f "wire-schema ~a v~a (~a tags)"
                (wire-schema-name val)
                (wire-schema-version val)
                (length tags))
        #:name (wire-schema-name val)
        #:signature tags
        #:object-ref ref
        #:meta `((version . ,(wire-schema-version val))
                 (tags . ,(map car tags))))))
   #:priority 100)

  (register-describer!
   'guixmacs:wire-unknown wire-unknown?
   (lambda (img val ref)
     (make-description
      'wire-unknown
      (format #f "wire-unknown ~a (v~a)"
              (wire-unknown-tag val)
              (wire-unknown-version val))
      #:name (wire-unknown-tag val)
      #:object-ref ref
      #:slots (list (inspect-make-slot img 'payload (wire-unknown-payload val)))
      #:meta `((tag . ,(wire-unknown-tag val))
               (version . ,(wire-unknown-version val)))))
   #:priority 100)

  (register-describer!
   'guixmacs:ok ok?
   (lambda (img val ref)
     (let ((vref (image-register-object! img (ok-value val))))
       (make-description
        'ok
        (format #f "(ok ~a)" (object-ref-repr vref))
        #:object-ref ref
        #:slots (list (cons 'value vref)))))
   #:priority 100)

  (register-describer!
   'guixmacs:err err?
   (lambda (img val ref)
     (let ((eref (image-register-object! img (err-error val))))
       (make-description
        'err
        (format #f "(err ~a)" (object-ref-repr eref))
        #:object-ref ref
        #:slots (list (cons 'error eref)))))
   #:priority 100)

  (register-describer!
   'guixmacs:kernel-error kernel-error?
   (lambda (_img val ref)
     (make-description
      'kernel-error
      (format #f "~a failed (errno ~a): ~a"
              (kernel-error-op val)
              (kernel-error-errno val)
              (kernel-error-message val))
      #:name (kernel-error-op val)
      #:object-ref ref
      #:meta `((op . ,(kernel-error-op val))
               (errno . ,(kernel-error-errno val))
               (message . ,(kernel-error-message val)))))
   #:priority 100)

  (register-describer!
   'guixmacs:utf8-error utf8-error?
   (lambda (_img val ref)
     (make-description
      'utf8-error
      (format #f "~a failed at byte ~a: ~a"
              (utf8-error-op val)
              (utf8-error-offset val)
              (utf8-error-message val))
      #:name (utf8-error-op val)
      #:object-ref ref
      #:meta `((op . ,(utf8-error-op val))
               (offset . ,(utf8-error-offset val))
               (message . ,(utf8-error-message val)))))
   #:priority 100)

  (register-describer!
   'guixmacs:os-path os-path?
   (lambda (img val ref)
     (make-description
      'os-path
      (format #f "<os-path ~s (~a bytes, ~a)>"
              (os-path->display-string val)
              (os-path-byte-length val)
              (if (os-path-utf8? val) "utf-8" "raw-bytes"))
      #:object-ref ref
      #:slots (list (inspect-make-slot img 'bytes (os-path-bytes val)))
      #:meta `((display . ,(os-path->display-string val))
               (byte-length . ,(os-path-byte-length val))
               (utf8? . ,(os-path-utf8? val)))))
   #:priority 100)

  (register-describer!
   'guixmacs:utf8-decoder utf8-decoder?
   (lambda (_img val ref)
     (make-description
      'utf8-decoder
      (format #f "<utf8-decoder mode=~a pending=~a>"
              (utf8-decoder-mode val)
              (utf8-decoder-pending-count val))
      #:object-ref ref
      #:meta `((mode . ,(utf8-decoder-mode val))
               (pending-count . ,(utf8-decoder-pending-count val)))))
   #:priority 100)

   (register-describer!
    'guixmacs:runtime-env runtime-env?
    (lambda (_img val ref)
      (make-description
       'runtime-env
       (format #f "guixmacs ~a (Guile ~a, ~a, abi ~a)"
               (runtime-env-version val)
               (runtime-env-guile-version val)
               (runtime-env-gc-backend val)
               (runtime-env-kernel-abi val))
       #:object-ref ref
       #:meta `((version . ,(runtime-env-version val))
                (guile-version . ,(runtime-env-guile-version val))
                (guile-effective-version . ,(runtime-env-guile-effective-version val))
                (gc-backend . ,(runtime-env-gc-backend val))
                (whippet? . ,(runtime-env-whippet? val))
                (kernel-abi . ,(runtime-env-kernel-abi val))
                (wsl2? . ,(runtime-env-wsl2? val))
                (wslg? . ,(runtime-env-wslg? val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:sumtree sumtree?
    (lambda (img val ref)
      (make-description
       'sumtree
       (format #f "<sumtree height=~a items=~a>"
               (sumtree-height val)
               (sumtree-item-count val))
       #:object-ref ref
       #:slots (list (inspect-make-slot img 'summary (sumtree-summary val))
                     (inspect-make-slot img 'first-item (sumtree-first-item val))
                     (inspect-make-slot img 'last-item (sumtree-last-item val)))
       #:meta `((height . ,(sumtree-height val))
                (item-count . ,(sumtree-item-count val))
                (empty? . ,(sumtree-empty? val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:sumtree-map sumtree-map?
    (lambda (img val ref)
      (let* ((tree (sumtree-map-tree val))
             (aug? (sumtree-map-augmented? val))
             (base-slots
              (list (inspect-make-slot img 'sumtree tree)
                    (inspect-make-slot img 'min-entry (sumtree-map-min-entry val))
                    (inspect-make-slot img 'max-entry (sumtree-map-max-entry val)))))
        (make-description
         'sumtree-map
         (format #f "<sumtree-map size=~a height=~a~a>"
                 (sumtree-map-size val)
                 (sumtree-height tree)
                 (if aug? " aug" ""))
         #:object-ref ref
         #:slots (if aug?
                     (append base-slots
                             (list (inspect-make-slot img 'aug-summary
                                                      (sumtree-map-aug-summary val))))
                     base-slots)
         #:meta `((size . ,(sumtree-map-size val))
                  (height . ,(sumtree-height tree))
                  (empty? . ,(sumtree-map-empty? val))
                  (augmented? . ,aug?)))))
    #:priority 100)

   (register-describer!
    'guixmacs:sumtree-set sumtree-set?
    (lambda (img val ref)
      (let ((tree (sumtree-set-tree val)))
        (make-description
         'sumtree-set
         (format #f "<sumtree-set size=~a height=~a>"
                 (sumtree-set-size val)
                 (sumtree-height tree))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'sumtree tree)
                       (inspect-make-slot img 'min (sumtree-set-min val))
                       (inspect-make-slot img 'max (sumtree-set-max val)))
         #:meta `((size . ,(sumtree-set-size val))
                  (height . ,(sumtree-height tree))
                  (empty? . ,(sumtree-set-empty? val))))))
    #:priority 100)

   (register-describer!
    'guixmacs:text-summary text-summary?
    (lambda (_img val ref)
      (make-description
       'text-summary
       (format #f "<text-summary ~aB ~aC ~aU16 lines=~a col=~a longest=(~a,~a)>"
               (text-summary-bytes val)
               (text-summary-chars val)
               (text-summary-utf16 val)
               (text-summary-lines-row val)
               (text-summary-lines-col-bytes val)
               (text-summary-longest-row val)
               (text-summary-longest-row-chars val))
       #:object-ref ref
       #:meta `((bytes . ,(text-summary-bytes val))
                (chars . ,(text-summary-chars val))
                (utf16 . ,(text-summary-utf16 val))
                (lines-row . ,(text-summary-lines-row val))
                (lines-col-bytes . ,(text-summary-lines-col-bytes val))
                (first-line-chars . ,(text-summary-first-line-chars val))
                (last-line-chars . ,(text-summary-last-line-chars val))
                (last-line-utf16 . ,(text-summary-last-line-utf16 val))
                (longest-row . ,(text-summary-longest-row val))
                (longest-row-chars . ,(text-summary-longest-row-chars val))
                (flags . ,(text-summary-flags val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:rope rope?
    (lambda (img val ref)
      (let* ((s (rope-summary val))
             (preview-bytes (min 96 (text-summary-bytes s)))
             (preview (if (> preview-bytes 0)
                          (rope-slice->string val 0 preview-bytes #:lossy? #t)
                          "")))
        (make-description
         'rope
         (format #f "<rope ~aB ~aC ~aL~a>"
                 (text-summary-bytes s)
                 (text-summary-chars s)
                 (+ (text-summary-lines-row s) 1)
                 (if (rope-has-raw-bytes? val) " raw-bytes" ""))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'summary s)
                       (inspect-make-slot img 'sumtree (rope-sumtree val))
                       (inspect-make-slot img 'preview preview))
         #:meta `((bytes . ,(text-summary-bytes s))
                  (chars . ,(text-summary-chars s))
                  (utf16 . ,(text-summary-utf16 s))
                  (lines . ,(+ (text-summary-lines-row s) 1))
                  (chunks . ,(sumtree-item-count (rope-sumtree val)))
                  (height . ,(sumtree-height (rope-sumtree val)))
                  (has-raw-bytes? . ,(rope-has-raw-bytes? val))
                  (has-tabs? . ,(rope-has-tabs? val))
                  (has-cr? . ,(rope-has-cr? val))))))
    #:priority 100)

   (register-describer!
    'guixmacs:rope-edit-delta rope-edit-delta?
    (lambda (_img val ref)
      (make-description
       'rope-edit-delta
       (format #f "<rope-edit-delta [~a..~a) -> ~a>"
               (rope-edit-delta-start-byte val)
               (rope-edit-delta-old-end-byte val)
               (rope-edit-delta-new-end-byte val))
       #:object-ref ref
       #:meta `((start-byte . ,(rope-edit-delta-start-byte val))
                (old-end-byte . ,(rope-edit-delta-old-end-byte val))
                (new-end-byte . ,(rope-edit-delta-new-end-byte val))
                (start-point . ,(rope-edit-delta-start-point val))
                (old-end-point . ,(rope-edit-delta-old-end-point val))
                (new-end-point . ,(rope-edit-delta-new-end-point val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:ts-language ts-language?
    (lambda (_img val ref)
      (make-description
       'ts-language
       (format #f "<ts-language ~a (abi ~a, ~a)>"
               (ts-language-name val)
               (ts-language-abi-version val)
               (ts-language-soname val))
       #:object-ref ref
       #:meta `((name . ,(ts-language-name val))
                (soname . ,(ts-language-soname val))
                (symbol . ,(ts-language-symbol val))
                (id . ,(ts-language-id val))
                (abi-version . ,(ts-language-abi-version val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:ts-parser ts-parser?
    (lambda (img val ref)
      (let ((lang (ts-parser-language val))
            (alive? (ts-parser-alive? val)))
        (make-description
         'ts-parser
         (format #f "<ts-parser ~a ~a>"
                 (if lang (ts-language-name lang) 'none)
                 (if alive? 'alive 'freed))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'language lang))
         #:meta `((language . ,(and lang (ts-language-name lang)))
                  (alive? . ,alive?)))))
    #:priority 100)

   (register-describer!
    'guixmacs:ts-tree ts-tree?
    (lambda (img val ref)
      (let* ((alive? (ts-tree-alive? val))
             (root (and alive? (false-if-exception (ts-tree-root-node val))))
             (lang (ts-tree-language val)))
        (make-description
         'ts-tree
         (if (and alive? root)
             (format #f "<ts-tree ~a root=~a [~a..~a)~a>"
                     (ts-language-name lang)
                     (ts-node-type root)
                     (ts-node-start-byte root)
                     (ts-node-end-byte root)
                     (if (ts-node-has-error? root) " ERROR" ""))
             (format #f "<ts-tree ~a freed>" (ts-language-name lang)))
         #:object-ref ref
         #:slots (if root
                     (list (inspect-make-slot img 'language lang)
                           (inspect-make-slot img 'root-node root))
                     (list (inspect-make-slot img 'language lang)))
         #:meta `((language . ,(ts-language-name lang))
                  (alive? . ,alive?)
                  (has-error? . ,(and root (ts-node-has-error? root)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:ts-node ts-node?
    (lambda (img val ref)
      (let* ((tree (ts-node-tree val))
             (alive? (ts-tree-alive? tree))
             (r (and alive? (false-if-exception (ts-node-range val)))))
        (if (not r)
            (make-description
             'ts-node
             (if alive? "<ts-node (stale)>" "<ts-node (freed tree)>")
             #:object-ref ref
             #:slots (list (inspect-make-slot img 'tree tree)))
            (let* ((sb (u32vector-ref r 0))
                   (eb (u32vector-ref r 1))
                   (sp (cons (u32vector-ref r 2) (u32vector-ref r 3)))
                   (ep (cons (u32vector-ref r 4) (u32vector-ref r 5)))
                   (nc (ts-node-named-child-count val))
                   (children (let lp ((i 0) (acc '()))
                               (if (or (>= i nc) (>= i 16))
                                   (reverse acc)
                                   (lp (+ i 1) (cons (ts-node-named-child val i) acc))))))
              (make-description
               'ts-node
               (format #f "<ts-node ~a [~a..~a) (~a:~a..~a:~a) named-children=~a>"
                       (ts-node-type val) sb eb
                       (car sp) (cdr sp) (car ep) (cdr ep) nc)
               #:object-ref ref
               #:slots (list (inspect-make-slot img 'tree tree)
                             (inspect-make-slot img 'named-children children)
                             (inspect-make-slot img 'sexp
                                                (truncate-string (ts-node-sexp val) 256)))
               #:meta `((type . ,(ts-node-type val))
                        (named? . ,(ts-node-named? val))
                        (has-error? . ,(ts-node-has-error? val))
                        (start-byte . ,sb)
                        (end-byte . ,eb)
                        (start-point . ,sp)
                        (end-point . ,ep)
                        (child-count . ,(ts-node-child-count val))
                        (named-child-count . ,nc)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:ts-query ts-query?
    (lambda (img val ref)
      (let ((lang (ts-query-language val))
            (alive? (ts-query-alive? val))
            (cap-names (ts-query-capture-names val))
            (pats (ts-query-pattern-count val)))
        (make-description
         'ts-query
         (format #f "<ts-query ~a patterns=~a captures=~a~a>"
                 (ts-language-name lang)
                 pats
                 (vector-length cap-names)
                 (if alive? "" " freed"))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'language lang)
                       (inspect-make-slot img 'capture-names cap-names))
         #:meta `((language . ,(ts-language-name lang))
                  (alive? . ,alive?)
                  (pattern-count . ,pats)
                  (capture-count . ,(vector-length cap-names))))))
    #:priority 100)

   (register-describer!
    'guixmacs:ts-capture ts-capture?
    (lambda (_img val ref)
      (make-description
       'ts-capture
       (format #f "<ts-capture @~a [~a..~a) pat=~a>"
               (ts-capture-name val)
               (ts-capture-start-byte val)
               (ts-capture-end-byte val)
               (ts-capture-pattern-index val))
       #:object-ref ref
       #:meta `((pattern-index . ,(ts-capture-pattern-index val))
                (index . ,(ts-capture-index val))
                (name . ,(ts-capture-name val))
                (start-byte . ,(ts-capture-start-byte val))
                (end-byte . ,(ts-capture-end-byte val))
                (start-point . ,(ts-capture-start-point val))
                (end-point . ,(ts-capture-end-point val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:buffer buffer?
    (lambda (img val ref)
      (let* ((snap (buffer-snapshot val))
             (rope (buffer-snapshot-rope snap))
             (lang (buffer-snapshot-language snap))
             (unode (buffer-undo-current-node val))
             (can-undo? (and unode (undo-node-parent-id unode) #t))
             (can-redo? (and unode (undo-node-active-child-id unode) #t)))
        (make-description
         'buffer
         (format #f "<buffer ~s v~a ~aB ~aL~a>"
                 (buffer-name val)
                 (buffer-snapshot-version snap)
                 (rope-byte-length rope)
                 (rope-line-count rope)
                 (if lang (format #f " ~a" (ts-language-name lang)) ""))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'snapshot snap)
                       (inspect-make-slot img 'rope rope)
                       (inspect-make-slot img 'syntax-tree (buffer-snapshot-syntax-tree snap))
                       (inspect-make-slot img 'undo-node unode))
         #:meta `((id . ,(buffer-id val))
                  (name . ,(buffer-name val))
                  (eol-style . ,(buffer-eol-style val))
                  (version . ,(buffer-snapshot-version snap))
                  (bytes . ,(rope-byte-length rope))
                  (lines . ,(rope-line-count rope))
                  (can-undo? . ,can-undo?)
                  (can-redo? . ,can-redo?)
                  (syntax-version . ,(buffer-snapshot-syntax-version snap))
                  (syntax-fiber-running? . ,(buffer-syntax-fiber-running? val))))))
    #:priority 100)

   (register-describer!
    'guixmacs:undo-node undo-node?
    (lambda (_img val ref)
      (make-description
       'undo-node
       (format #f "<undo-node #~a ~a v~a->v~a children=~a>"
               (undo-node-id val)
               (undo-node-label val)
               (undo-node-version-before val)
               (undo-node-version-after val)
               (length (undo-node-children-ids val)))
       #:object-ref ref
       #:meta `((id . ,(undo-node-id val))
                (parent-id . ,(undo-node-parent-id val))
                (children-ids . ,(undo-node-children-ids val))
                (active-child-id . ,(undo-node-active-child-id val))
                (label . ,(undo-node-label val))
                (version-before . ,(undo-node-version-before val))
                (version-after . ,(undo-node-version-after val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:buffer-snapshot buffer-snapshot?
    (lambda (img val ref)
      (let ((rope (buffer-snapshot-rope val)))
        (make-description
         'buffer-snapshot
         (format #f "<buffer-snapshot buf=~a v~a ~aB syn=v~a>"
                 (buffer-snapshot-buffer-id val)
                 (buffer-snapshot-version val)
                 (rope-byte-length rope)
                 (buffer-snapshot-syntax-version val))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'rope rope)
                       (inspect-make-slot img 'fragments (buffer-snapshot-fragments val))
                       (inspect-make-slot img 'syntax-tree (buffer-snapshot-syntax-tree val)))
         #:meta `((buffer-id . ,(buffer-snapshot-buffer-id val))
                  (version . ,(buffer-snapshot-version val))
                  (bytes . ,(rope-byte-length rope))
                  (syntax-version . ,(buffer-snapshot-syntax-version val))))))
    #:priority 100)

   (register-describer!
    'guixmacs:anchor anchor?
    (lambda (_img val ref)
      (let ((bid (anchor-buffer-id val)))
        (make-description
         'anchor
         (format #f "<anchor buf=~a bias=~a>" (or bid 'any) (anchor-bias val))
         #:object-ref ref
         #:meta `((buffer-id . ,bid)
                  (bias . ,(anchor-bias val))))))
    #:priority 100)

   (register-describer!
    'guixmacs:inlay inlay?
    (lambda (img val ref)
      (make-description
       'inlay
       (format #f "<inlay #~a ~a ~a ~s>"
               (inlay-id val)
               (inlay-side val)
               (inlay-kind val)
               (truncate-string (inlay-text val) 48))
       #:object-ref ref
       #:slots (list (inspect-make-slot img 'anchor (inlay-anchor val)))
       #:meta `((id . ,(inlay-id val))
                (side . ,(inlay-side val))
                (kind . ,(inlay-kind val))
                (text . ,(inlay-text val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:fold-range fold-range?
    (lambda (img val ref)
      (make-description
       'fold-range
       (format #f "<fold-range #~a ~s>"
               (fold-range-id val)
               (truncate-string (fold-range-placeholder val) 48))
       #:object-ref ref
       #:slots (list (inspect-make-slot img 'start-anchor (fold-range-start-anchor val))
                     (inspect-make-slot img 'end-anchor (fold-range-end-anchor val)))
       #:meta `((id . ,(fold-range-id val))
                (placeholder . ,(fold-range-placeholder val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:block-decoration block-decoration?
    (lambda (img val ref)
      (make-description
       'block-decoration
       (format #f "<block-decoration #~a ~a>"
               (block-decoration-id val)
               (block-decoration-placement val))
       #:object-ref ref
       #:slots (list (inspect-make-slot img 'anchor (block-decoration-anchor val)))
       #:meta `((id . ,(block-decoration-id val))
                (placement . ,(block-decoration-placement val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:display-segment display-segment?
    (lambda (_img val ref)
      (make-description
       'display-segment
       (format #f "<display-segment ~a [~a..~a) cols=[~a..~a) ~s>"
               (display-segment-kind val)
               (display-segment-buffer-start-byte val)
               (display-segment-buffer-end-byte val)
               (display-segment-display-start-col val)
               (display-segment-display-end-col val)
               (truncate-string (display-segment-text val) 48))
       #:object-ref ref
       #:meta `((kind . ,(display-segment-kind val))
                (text . ,(display-segment-text val))
                (buffer-start-byte . ,(display-segment-buffer-start-byte val))
                (buffer-end-byte . ,(display-segment-buffer-end-byte val))
                (display-start-col . ,(display-segment-display-start-col val))
                (display-end-col . ,(display-segment-display-end-col val))
                (meta . ,(display-segment-meta val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:display-map display-map?
    (lambda (img val ref)
      (let ((snap (display-map-snapshot val))
            (in-cnt (display-map-inlay-count val))
            (fl-cnt (display-map-fold-count val))
            (bl-cnt (display-map-block-count val)))
        (make-description
         'display-map
         (format #f "<display-map ~s rows=~a tab=~a wrap=~a inlays=~a folds=~a blocks=~a>"
                 (buffer-name (display-map-buffer val))
                 (display-snapshot-row-count snap)
                 (display-map-tab-width val)
                 (display-map-wrap-width val)
                 in-cnt
                 fl-cnt
                 bl-cnt)
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'buffer (display-map-buffer val))
                       (inspect-make-slot img 'snapshot snap)
                       (inspect-make-slot img 'inlays (display-map-inlays val))
                       (inspect-make-slot img 'folds (display-map-folds val))
                       (inspect-make-slot img 'blocks (display-map-blocks val))
                       (inspect-make-slot img 'inlay-map (display-map-inlay-map val))
                       (inspect-make-slot img 'fold-map (display-map-fold-map val))
                       (inspect-make-slot img 'block-map (display-map-block-map val)))
         #:meta `((tab-width . ,(display-map-tab-width val))
                  (wrap-width . ,(display-map-wrap-width val))
                  (word-wrap? . ,(and (display-map-break-opportunities-fn val) #t))
                  (continuation-indent . ,(display-map-continuation-indent val))
                  (inlay-count . ,in-cnt)
                  (fold-count . ,fl-cnt)
                  (block-count . ,bl-cnt)
                  (rewrap-fiber-running? . ,(display-map-rewrap-fiber-running? val))
                  (row-cache-limit . ,(display-map-row-cache-limit val))
                  (row-cache-stats . ,(display-map-row-cache-stats val))))))
    #:priority 100)

   (register-describer!
    'guixmacs:display-snapshot display-snapshot?
    (lambda (img val ref)
      (let* ((tree (display-snapshot-rows-sumtree val))
             (bsnap (display-snapshot-buffer-snapshot val))
             (rcount (display-snapshot-row-count val)))
        (make-description
         'display-snapshot
         (format #f "<display-snapshot v~a rows=~a max-cols=~a tab=~a wrap=~a>"
                 (buffer-snapshot-version bsnap)
                 rcount
                 (display-snapshot-max-cols val)
                 (display-snapshot-tab-width val)
                 (display-snapshot-wrap-width val))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'buffer-snapshot bsnap)
                       (inspect-make-slot img 'rows-sumtree tree)
                       (inspect-make-slot img 'first-row (and (> rcount 0) (display-snapshot-row-at val 0)))
                       (inspect-make-slot img 'last-row (and (> rcount 0) (display-snapshot-row-at val (- rcount 1)))))
         #:meta `((buffer-version . ,(buffer-snapshot-version bsnap))
                  (row-count . ,rcount)
                  (max-cols . ,(display-snapshot-max-cols val))
                  (tab-width . ,(display-snapshot-tab-width val))
                  (wrap-width . ,(display-snapshot-wrap-width val))
                  (word-wrap? . ,(and (display-snapshot-break-opportunities-fn val) #t))
                  (continuation-indent . ,(display-snapshot-continuation-indent val))
                  (rewrap-complete? . ,(display-snapshot-rewrap-complete? val))))))
    #:priority 100)

   (register-describer!
    'guixmacs:display-row display-row?
    (lambda (img val ref)
      (make-description
       'display-row
       (format #f "<display-row #~a ~a buf-row=~a [~a..~a] cols=~a>"
               (display-row-index val)
               (display-row-kind val)
               (display-row-buffer-row val)
               (display-row-buffer-start-byte val)
               (display-row-buffer-end-byte val)
               (display-row-display-cols val))
       #:object-ref ref
       #:slots (list (inspect-make-slot img 'text (display-row-text val))
                     (inspect-make-slot img 'segments (display-row-segments val)))
       #:meta `((index . ,(display-row-index val))
                (kind . ,(display-row-kind val))
                (buffer-row . ,(display-row-buffer-row val))
                (buffer-start-byte . ,(display-row-buffer-start-byte val))
                (buffer-end-byte . ,(display-row-buffer-end-byte val))
                (display-cols . ,(display-row-display-cols val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:display-point display-point?
    (lambda (_img val ref)
      (make-description
       'display-point
       (format #f "<display-point ~a:~a>"
               (display-point-row val)
               (display-point-col val))
       #:object-ref ref
       #:meta `((row . ,(display-point-row val))
                (col . ,(display-point-col val)))))
    #:priority 100)

   (register-describer!
    'guixmacs:snapshot-id-set snapshot-id-set?
    (lambda (img val ref)
      (let ((ids (snapshot-id-set->list val))
            (lo (snapshot-id-set-lowest val)))
        (make-description
         'snapshot-id-set
         (format #f "<snapshot-id-set count=~a lowest=~a>"
                 (length ids) lo)
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'ids ids))
         #:meta `((empty? . ,(snapshot-id-set-empty? val))
                  (count . ,(length ids))
                  (lowest . ,lo)))))
    #:priority 100)

   (register-describer!
    'guixmacs:state-object state-object?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let* ((pol (state-object-policy val))
                (pname (merge-policy-name pol))
                (rc (state-record-count val))
                (arc (state-active-record-count val))
                (cur (with-exception-handler
                       (lambda (_ex) "#<unreadable>")
                       (lambda () (state-peek val))
                       #:unwind? #t)))
           (make-description
            'state-object
            (format #f "<state-object #~a policy=~a records=~a/~a>"
                    (state-object-id val) pname arc rc)
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'value cur)
                          (inspect-make-slot img 'policy pname))
            #:meta `((id . ,(state-object-id val))
                     (policy . ,pname)
                     (record-count . ,rc)
                     (active-record-count . ,arc)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:derived-state derived-state?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let* ((pname (merge-policy-name (derived-state-policy val)))
                (cached? (with-exception-handler
                           (lambda (_ex) #f)
                           (lambda () (derived-state-cached? val))
                           #:unwind? #t))
                (cur (with-exception-handler
                       (lambda (_ex) "#<unreadable>")
                       (lambda () (derived-state-peek-cached val "#<uncached>"))
                       #:unwind? #t))
                (deps (with-exception-handler
                        (lambda (_ex) '())
                        (lambda () (derived-state-cached-dependencies val))
                        #:unwind? #t))
                (recomps (derived-state-recompute-count val)))
           (make-description
            'derived-state
            (format #f "<derived-state #~a ~acached deps=~a recomputes=~a>"
                    (derived-state-id val)
                    (if cached? "" "un")
                    (length deps)
                    recomps)
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'value cur)
                          (inspect-make-slot img 'dependencies deps))
            #:meta `((id . ,(derived-state-id val))
                     (policy . ,pname)
                     (cached? . ,cached?)
                     (dependency-count . ,(length deps))
                     (recompute-count . ,recomps)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:snapshot snapshot?
    (lambda (img val ref)
      (let* ((id (snapshot-id val))
             (kind (snapshot-kind val))
             (ro? (snapshot-read-only? val))
             (disp? (snapshot-disposed? val))
             (wc (snapshot-write-count val))
             (mod (snapshot-modified val)))
        (make-description
         'snapshot
         (format #f "<snapshot #~a ~a~a writes=~a>"
                 id kind (if disp? " disposed" "") wc)
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'invalid-set (snapshot-invalid-set val))
                       (inspect-make-slot img 'modified mod))
         #:meta `((id . ,id)
                  (kind . ,kind)
                  (read-only? . ,ro?)
                  (disposed? . ,disp?)
                  (write-count . ,wc)
                  (modified-count . ,(length mod))))))
    #:priority 100)

   (register-describer!
    'guixmacs:snapshot-apply-failure snapshot-apply-failure?
    (lambda (img val ref)
      (let ((conflicts (snapshot-apply-failure-conflicts val)))
        (make-description
         'snapshot-apply-failure
         (format #f "<snapshot-apply-failure conflicts=~a>" (length conflicts))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'conflicts conflicts))
         #:meta `((conflict-count . ,(length conflicts))))))
    #:priority 100)

   (register-describer!
    'guixmacs:snapshot-observer snapshot-observer?
    (lambda (_img val ref)
      (let ((run? (snapshot-observer-running? val)))
        (make-description
         'snapshot-observer
         (format #f "<snapshot-observer running?=~a>" run?)
         #:object-ref ref
         #:meta `((running? . ,run?)))))
    #:priority 100)

   (register-describer!
    'guixmacs:frame-snapshot-observer frame-snapshot-observer?
    (lambda (img val ref)
      (let ((run? (frame-observer-running? val))
            (dirty (frame-observer-dirty-phases val)))
        (make-description
         'frame-snapshot-observer
         (format #f "<frame-snapshot-observer running?=~a dirty=~s>" run? dirty)
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'dirty-phases dirty))
         #:meta `((running? . ,run?)
                  (dirty-phases . ,dirty)))))
    #:priority 100)

   (register-describer!
    'guixmacs:slot-table slot-table?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let ((gc (slot-table-group-count val))
               (sc (slot-table-slot-count val))
               (ver (slot-table-version val))
               (rds (slot-table-active-readers val))
               (wr? (slot-table-has-writer? val)))
           (make-description
            'slot-table
            (format #f "<slot-table groups=~a slots=~a v~a readers=~a writer?=~a>"
                    gc sc ver rds wr?)
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'summary-tree (slot-table-summary-tree val)))
            #:meta `((empty? . ,(slot-table-empty? val))
                     (group-count . ,gc)
                     (slot-count . ,sc)
                     (version . ,ver)
                     (active-readers . ,rds)
                     (has-writer? . ,wr?)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:change-list change-list?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let ((cnt (change-list-op-count val)))
           (make-description
            'change-list
            (format #f "<change-list ops=~a>" cnt)
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'operations (change-list->ops-summary val)))
            #:meta `((empty? . ,(change-list-empty? val))
                     (op-count . ,cnt)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:composition composition?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let* ((disp? (composition-disposed? val))
                (deact? (composition-deactivated? val))
                (tbl (composition-slot-table val))
                (fobs (composition-frame-observer val))
                (st (composition-stats val))
                (gc (slot-table-group-count tbl))
                (sc (slot-table-slot-count tbl))
                (root (if disp? #f (composition-root val)))
                (pend? (composition-peek-pending-work? val)))
           (make-description
            'composition
            (format #f "<composition~a groups=~a frames=~a recomposes=~a skips=~a>"
                    (cond
                     (disp? " disposed")
                     (deact? " deactivated")
                     (else ""))
                    gc
                    (assq-ref st 'frame-count)
                    (assq-ref st 'recompose-count)
                    (assq-ref st 'skip-count))
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'root root)
                          (inspect-make-slot img 'slot-table tbl)
                          (inspect-make-slot img 'frame-observer fobs)
                          (inspect-make-slot img 'stats st))
            #:meta (append `((disposed? . ,disp?)
                             (deactivated? . ,deact?)
                             (pending-work? . ,pend?)
                             (group-count . ,gc)
                             (slot-count . ,sc))
                           st))))))
    #:priority 100)

   (register-describer!
    'guixmacs:composer composer?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let ((comp? (composer-composing? val))
               (ins? (composer-inserting? val))
               (skip? (composer-skipping? val)))
           (make-description
            'composer
            (format #f "<composer composing?=~a inserting?=~a skipping?=~a>"
                    comp? ins? skip?)
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'slot-table (composer-slot-table val))
                          (inspect-make-slot img 'change-list (composer-change-list val)))
            #:meta `((composing? . ,comp?)
                     (inserting? . ,ins?)
                     (skipping? . ,skip?)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:recompose-scope recompose-scope?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let ((id (recompose-scope-id val))
               (valid? (recompose-scope-valid? val))
               (dirty? (recompose-scope-dirty? val)))
           (make-description
            'recompose-scope
            (format #f "<recompose-scope #~a valid?=~a dirty?=~a>" id valid? dirty?)
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'anchor (recompose-scope-anchor val)))
            #:meta `((id . ,id)
                     (valid? . ,valid?)
                     (dirty? . ,dirty?)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:composition-local composition-local?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let ((id (composition-local-id val))
               (name (composition-local-name val))
               (st? (composition-local-static? val)))
           (make-description
            'composition-local
            (format #f "<composition-local ~a (~a)>" name (if st? "static" "dynamic"))
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'default-thunk (composition-local-default-thunk val)))
            #:meta `((id . ,id)
                     (name . ,name)
                     (static? . ,st?)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:ui-theme ui-theme?
    (lambda (img val ref)
      (let ((name (ui-theme-name val))
            (faces (ui-theme-face-names val))
            (caps (ui-theme-capture-names val)))
        (make-description
         'ui-theme
         (format #f "<ui-theme ~a faces=~a captures=~a>" name (length faces) (length caps))
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'faces faces)
                       (inspect-make-slot img 'captures caps))
         #:meta `((name . ,name)
                  (face-count . ,(length faces))
                  (capture-count . ,(length caps))))))
    #:priority 100)

   (register-describer!
    'guixmacs:text-surface text-surface?
    (lambda (img val ref)
      (let ((rows (surface-rows val))
            (cols (surface-cols val))
            (cr (surface-cursor-row val))
            (cc (surface-cursor-col val))
            (vis? (surface-cursor-visible? val))
            (shape (surface-cursor-shape val)))
        (make-description
         'text-surface
         (format #f "<text-surface ~ax~a cursor=(~a,~a) ~a>" rows cols cr cc shape)
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'lines (surface->lines val #:trim-trailing? #t)))
         #:meta `((rows . ,rows)
                  (cols . ,cols)
                  (front-valid? . ,(surface-front-valid? val))
                  (cursor-row . ,cr)
                  (cursor-col . ,cc)
                  (cursor-visible? . ,vis?)
                  (cursor-shape . ,shape)))))
    #:priority 100)

   (register-describer!
    'guixmacs:ansi-encoder ansi-encoder?
    (lambda (img val ref)
      (let ((cmode (ansi-encoder-color-mode val))
            (sync? (ansi-encoder-sync-output? val))
            (last-n (ansi-encoder-last-byte-count val)))
        (make-description
         'ansi-encoder
         (format #f "<ansi-encoder mode=~a sync?=~a last-bytes=~a>" cmode sync? last-n)
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'color-mode cmode)
                       (inspect-make-slot img 'last-byte-count last-n))
         #:meta `((color-mode . ,cmode)
                  (sync-output? . ,sync?)
                  (last-byte-count . ,last-n)))))
    #:priority 100)

   (register-describer!
    'guixmacs:tty-input-parser tty-input-parser?
    (lambda (img val ref)
      (let ((st (tty-input-parser-state val))
            (pend? (tty-input-pending-escape? val)))
        (make-description
         'tty-input-parser
         (format #f "<tty-input-parser state=~a pending-esc?=~a>" st pend?)
         #:object-ref ref
         #:slots (list (inspect-make-slot img 'state st)
                       (inspect-make-slot img 'pending-escape? pend?))
         #:meta `((state . ,st)
                  (pending-escape? . ,pend?)))))
    #:priority 100)

   (register-describer!
    'guixmacs:modifier modifier?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let* ((elems (modifier-elements val))
                (cnt (vector-length elems))
                (tag-cap (min cnt %inspect-max-collection-slots))
                (slot-cap (min cnt (inspect-slot-cap img %inspect-max-collection-slots)))
                (caps (let lp ((i 0) (m 0))
                        (if (>= i cnt)
                            m
                            (lp (+ i 1) (logior m (me-caps (vector-ref elems i)))))))
                (tags (let lp ((i 0) (acc '()))
                        (if (>= i tag-cap)
                            (reverse acc)
                            (lp (+ i 1) (cons (me-type-tag (vector-ref elems i)) acc)))))
                (slots (let lp ((i 0) (acc '()))
                         (if (>= i slot-cap)
                             (reverse acc)
                             (lp (+ i 1)
                                 (cons (inspect-make-slot img i (vector-ref elems i)) acc))))))
           (make-description
            'modifier
            (format #f "<modifier count=~a caps=#x~a tags=~s>" cnt (number->string caps 16) tags)
            #:object-ref ref
            #:slots slots
            #:meta `((element-count . ,cnt)
                     (caps . ,caps)
                     (type-tags . ,tags)
                     (truncated? . ,(> cnt slot-cap))))))))
    #:priority 100)

   (register-describer!
    'guixmacs:modifier-element modifier-element?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let ((tag (me-type-tag val))
               (caps (me-caps val)))
           (make-description
            'modifier-element
            (format #f "<modifier-element ~a caps=#x~a>" tag (number->string caps 16))
            #:name tag
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'props (me-props val)))
            #:meta `((type-tag . ,tag)
                     (caps . ,caps)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:modifier-chain modifier-node-chain?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let ((cnt (modifier-chain-count val))
               (att? (modifier-chain-attached? val))
               (mask (modifier-chain-aggregate-mask val)))
           (make-description
            'modifier-chain
            (format #f "<modifier-chain count=~a attached?=~a mask=#x~a>" cnt att? (number->string mask 16))
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'modifier (modifier-chain-modifier val))
                          (inspect-make-slot img 'nodes (modifier-chain->list val))
                          (inspect-make-slot img 'owner (modifier-chain-owner val)))
            #:meta `((count . ,cnt)
                     (attached? . ,att?)
                     (aggregate-mask . ,mask)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:layout-node layout-node?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let* ((id (layout-node-id val))
                (tag (layout-node-tag val))
                (att? (layout-node-attached? val))
                (meas? (layout-node-measured? val))
                (pl? (layout-node-placed? val))
                (x (layout-node-x val))
                (y (layout-node-y val))
                (w (layout-node-width val))
                (h (layout-node-height val))
                (iw (layout-node-inner-width val))
                (ih (layout-node-inner-height val))
                (ld? (layout-node-layout-dirty? val))
                (cld? (layout-node-child-layout-dirty? val))
                (dd? (layout-node-draw-dirty? val))
                (cdd? (layout-node-child-draw-dirty? val))
                (cap-mask (layout-node-subtree-cap-mask val))
                (kids (layout-node-children val))
                (kcnt (length kids))
                (sc (layout-node-subcompose-state val)))
           (make-description
            'layout-node
            (format #f "<layout-node #~a tag=~a ~ax~a@(~a,~a) attached?=~a placed?=~a children=~a>"
                    id tag w h x y att? pl? kcnt)
            #:name tag
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'modifier-chain (layout-node-modifier-chain val))
                          (inspect-make-slot img 'children kids)
                          (inspect-make-slot img 'parent (layout-node-parent val))
                          (inspect-make-slot img 'subcompose-state sc))
            #:meta `((id . ,id)
                     (tag . ,tag)
                     (attached? . ,att?)
                     (measured? . ,meas?)
                     (placed? . ,pl?)
                     (x . ,x)
                     (y . ,y)
                     (width . ,w)
                     (height . ,h)
                     (inner-width . ,iw)
                     (inner-height . ,ih)
                     (layout-dirty? . ,ld?)
                     (child-layout-dirty? . ,cld?)
                     (draw-dirty? . ,dd?)
                     (child-draw-dirty? . ,cdd?)
                     (subtree-cap-mask . ,cap-mask)
                     (child-count . ,kcnt)
                     (has-subcompose? . ,(and sc #t))))))))
    #:priority 100)

   (register-describer!
    'guixmacs:headless-session headless-session?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let* ((disp? (headless-session-disposed? val))
                (w (headless-width val))
                (h (headless-height val))
                (fid (if disp? #f (focus-current-id (headless-focus-manager val))))
                (enc (headless-encoder val))
                (cmode (ansi-encoder-color-mode enc))
                (sync? (ansi-encoder-sync-output? enc))
                (th (headless-theme val))
                (tname (ui-theme-name th))
                (stats (headless-stats val))
                (preview (if disp?
                             '()
                             (map (lambda (ln) (truncate-string ln 120))
                                  (inspect-take-up-to 24 (headless-lines val #:trim-trailing? #t)))))
                (cur (if disp? #f (headless-cursor val))))
           (make-description
            'headless-session
            (if disp?
                (format #f "<headless-session ~ax~a disposed>" w h)
                (format #f "<headless-session ~ax~a theme=~a focus=~s frames=~a>"
                        w h tname fid (assq-ref stats 'total-frames)))
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'composition (headless-composition val))
                          (inspect-make-slot img 'root (headless-root val))
                          (inspect-make-slot img 'surface (headless-surface val))
                          (inspect-make-slot img 'encoder enc)
                          (inspect-make-slot img 'focus-manager (headless-focus-manager val))
                          (inspect-make-slot img 'input-parser (headless-input-parser val))
                          (inspect-make-slot img 'theme th)
                          (inspect-make-slot img 'lines preview)
                          (inspect-make-slot img 'cursor cur)
                          (inspect-make-slot img 'stats stats))
            #:meta `((disposed? . ,disp?)
                     (width . ,w)
                     (height . ,h)
                     (focused-id . ,fid)
                     (color-mode . ,cmode)
                     (sync-output? . ,sync?)
                     (theme . ,tname)
                     (stats . ,stats)
                     (preview-lines . ,preview)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:editor-view-state editor-view-state?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let* ((buf (editor-view-buffer val))
                (dmap (editor-view-display-map val))
                (dsnap (editor-view-display-snapshot val))
                (bsnap (buffer-snapshot buf))
                (bname (buffer-name buf))
                (bver (buffer-snapshot-version bsnap))
                (sver (buffer-snapshot-syntax-version bsnap))
                (nrows (display-snapshot-row-count dsnap))
                (pt-off (editor-view-point-offset val))
                (dpt (editor-view-point-display-point val))
                (drow (display-point-row dpt))
                (dcol (display-point-col dpt))
                (sel (editor-view-selection-range val))
                (srow (editor-view-scroll-row val))
                (scol (editor-view-scroll-col val))
                (gmode (editor-view-gutter-mode val))
                (wrap? (editor-view-wrap-lines? val))
                (cshape (editor-view-cursor-shape val))
                (cvis? (editor-view-cursor-visible? val))
                (nblocks (editor-view-composable-block-count val))
                (hq (editor-view-highlight-query val)))
           (make-description
            'editor-view-state
            (format #f "<editor-view-state buf=~s point=~a@(~a,~a) scroll=(~a,~a) rows=~a>"
                    bname pt-off drow dcol srow scol nrows)
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'buffer buf)
                          (inspect-make-slot img 'display-map dmap)
                          (inspect-make-slot img 'display-snapshot dsnap)
                          (inspect-make-slot img 'point-anchor (editor-view-point-anchor val))
                          (inspect-make-slot img 'mark-anchor (editor-view-mark-anchor val))
                          (inspect-make-slot img 'highlight-query hq))
            #:meta `((buffer-name . ,bname)
                     (buffer-version . ,bver)
                     (syntax-version . ,sver)
                     (display-rows . ,nrows)
                     (point-offset . ,pt-off)
                     (point-display . ,(cons drow dcol))
                     (selection-range . ,sel)
                     (scroll-row . ,srow)
                     (scroll-col . ,scol)
                     (gutter-mode . ,gmode)
                     (wrap-lines? . ,wrap?)
                     (cursor-shape . ,cshape)
                     (cursor-visible? . ,cvis?)
                     (composable-blocks . ,nblocks)))))))
    #:priority 100)

   (register-describer!
    'guixmacs:tty-session tty-session?
    (lambda (img val ref)
      (without-read-observation
       (lambda ()
         (let* ((closed? (tty-session-closed? val))
                (running? (tty-session-running? val))
                (fd (tty-session-fd val))
                (raw? (tty-session-raw-mode? val))
                (w (tty-session-width val))
                (h (tty-session-height val))
                (hs (tty-session-headless val))
                (disp? (or closed? (headless-session-disposed? hs)))
                (fid (if disp? #f (focus-current-id (tty-session-focus-manager val))))
                (th (tty-session-theme val))
                (tname (ui-theme-name th))
                (blink? (tty-session-cursor-blink-visible? val))
                (stats (tty-session-stats val))
                (preview (if disp?
                             '()
                             (map (lambda (ln) (truncate-string ln 120))
                                  (inspect-take-up-to 24 (headless-lines hs #:trim-trailing? #t))))))
           (make-description
            'tty-session
            (if closed?
                (format #f "<tty-session ~ax~a closed>" w h)
                (format #f "<tty-session ~ax~a fd=~a running?=~a raw?=~a frames=~a>"
                        w h fd running? raw? (assq-ref stats 'frames-written)))
            #:object-ref ref
            #:slots (list (inspect-make-slot img 'headless-session hs)
                          (inspect-make-slot img 'composition (tty-session-composition val))
                          (inspect-make-slot img 'root (tty-session-root val))
                          (inspect-make-slot img 'surface (tty-session-surface val))
                          (inspect-make-slot img 'encoder (tty-session-encoder val))
                          (inspect-make-slot img 'focus-manager (tty-session-focus-manager val))
                          (inspect-make-slot img 'lines preview)
                          (inspect-make-slot img 'stats stats))
            #:meta `((running? . ,running?)
                     (closed? . ,closed?)
                     (fd . ,fd)
                     (raw-mode? . ,raw?)
                     (width . ,w)
                     (height . ,h)
                     (theme . ,tname)
                     (focused-id . ,fid)
                     (cursor-blink-visible? . ,blink?)
                     (stats . ,stats)
                     (preview-lines . ,preview)))))))
    #:priority 100)

  (register-describer!
   'guixmacs:managed-fd managed-fd?
   (lambda (_img val ref)
     (let ((fd (managed-fd-fd val)))
       (make-description
        'managed-fd
        (if (< fd 0) "<managed-fd closed>" (format #f "<managed-fd fd=~a>" fd))
        #:object-ref ref
        #:meta `((fd . ,fd) (open? . ,(>= fd 0))))))
   #:priority 100)

  (register-describer!
   'guixmacs:event-signal event-signal?
   (lambda (_img val ref)
     (let ((fd (event-signal-fd val)))
       (make-description
        'event-signal
        (if (< fd 0) "<event-signal closed>" (format #f "<event-signal fd=~a>" fd))
        #:object-ref ref
        #:meta `((fd . ,fd) (open? . ,(>= fd 0))))))
   #:priority 100)

  (register-describer!
   'guixmacs:monotonic-timer monotonic-timer?
   (lambda (_img val ref)
     (let ((fd (timer-fd val)))
       (make-description
        'monotonic-timer
        (if (< fd 0) "<monotonic-timer closed>" (format #f "<monotonic-timer fd=~a>" fd))
        #:object-ref ref
        #:meta `((fd . ,fd) (open? . ,(>= fd 0))))))
   #:priority 100)

  (register-describer!
   'guixmacs:signal-watcher signal-watcher?
   (lambda (_img val ref)
     (let ((fd (signal-watcher-fd val)))
       (make-description
        'signal-watcher
        (if (< fd 0) "<signal-watcher closed>" (format #f "<signal-watcher fd=~a>" fd))
        #:object-ref ref
        #:meta `((fd . ,fd) (open? . ,(>= fd 0))))))
   #:priority 100)

  (register-describer!
   'guixmacs:fd-multiplexer fd-multiplexer?
   (lambda (_img val ref)
     (let ((fd (mux-fd val)))
       (make-description
        'fd-multiplexer
        (if (< fd 0)
            "<fd-multiplexer closed>"
            (format #f "<fd-multiplexer fd=~a cap=~a>" fd (mux-capacity val)))
        #:object-ref ref
        #:meta `((fd . ,fd) (capacity . ,(mux-capacity val)) (open? . ,(>= fd 0))))))
   #:priority 100)

  (register-describer!
   'guixmacs:io-pool io-pool?
   (lambda (_img _val ref)
     (make-description
      'io-pool
      "<io-pool Fibers worker actor>"
      #:object-ref ref))
   #:priority 100)

  (register-describer!
   'guixmacs:pty pty?
   (lambda (_img val ref)
     (let ((fd (pty-fd val))
           (pid (pty-pid val)))
       (make-description
        'pty
        (format #f "<pty pid=~a fd=~a>" pid (if (< fd 0) 'closed fd))
        #:object-ref ref
        #:meta `((pid . ,pid) (fd . ,fd) (open? . ,(>= fd 0))))))
   #:priority 100))

(inspect-register-builtin-describers!)

;;; --- Core describe & describe-symbol / describe-object ---

(define (inspect-describe/ref img val ref)
  (let ((custom-desc (inspect-try-custom-describers img val ref)))
    (cond
     (custom-desc custom-desc)
     ((procedure? val) (inspect-describe-procedure/ref img val ref))
     ((macro? val) (inspect-describe-macro/ref img val ref))
     ((module? val) (inspect-describe-module/ref img val ref))
     ((record-type? val)
      (let ((rname (or (false-if-exception (record-type-name val)) 'record-type))
            (fields (or (false-if-exception (record-type-fields val)) '())))
        (make-description
         'record-type
         (format #f "record-type ~a (~a fields)" rname (length fields))
         #:name rname
         #:signature fields
         #:object-ref ref
         #:meta `((fields . ,fields)
                  (field-count . ,(length fields))))))
     ((false-if-exception (exception? val))
      (let ((msg (and (exception-with-message? val)
                      (false-if-exception (exception-message val)))))
        (make-description
         'exception
         (if msg
             (format #f "exception: ~a"
                     (if (string? msg)
                         (truncate-string msg 512)
                         (inspect-safe-repr msg 256)))
             (object-ref-repr ref))
         #:object-ref ref
         #:meta `((error? . ,(error? val))
                  (assertion-failure? . ,(assertion-failure? val))
                  (origin . ,(and (exception-with-origin? val)
                                  (false-if-exception (exception-origin val))))))))
     ((record? val) (inspect-describe-record/ref img val ref))
     ((pair? val) (inspect-describe-pair img val ref))
     ((vector? val) (inspect-describe-vector img val ref))
     ((bytevector? val) (inspect-describe-bytevector img val ref))
     ((hash-table? val) (inspect-describe-hash-table img val ref))
     ((atomic-box? val)
      (let* ((cur (atomic-box-ref val))
             (vref (image-register-object! img cur)))
        (make-description
         'atomic-box
         (format #f "<atomic-box ~a>" (object-ref-repr vref))
         #:object-ref ref
         #:slots (list (cons 'value vref)))))
     ((port? val)
      (make-description
       'port
       (object-ref-repr ref)
       #:object-ref ref
       #:meta `((input? . ,(input-port? val))
                (output? . ,(output-port? val))
                (closed? . ,(port-closed? val))
                (filename . ,(false-if-exception (port-filename val))))))
     ((unspecified? val)
      (make-description 'unspecified "#<unspecified>" #:object-ref ref))
     (else
      (make-description
       (object-ref-type ref)
       (format #f "~a: ~a" (object-ref-type ref) (object-ref-repr ref))
       #:object-ref ref)))))

(define (describe img val)
  (inspect-assert-image 'describe img)
  (inspect-describe/ref img val (inspect-register-maybe img val)))

(define (inspect-resolve-module-arg who mod)
  (inspect-assert-module-spec who mod)
  (cond
   ((not mod)
    (let ((m (resolve-module '(guile-user) #f #:ensure #f)))
      (if m
          (ok m)
          (err (make-kernel-error who GM_ENOENT "module (guile-user) is not loaded")))))
   ((module? mod) (ok mod))
   (else
    (let ((m (resolve-module mod #f #:ensure #f)))
      (if m
          (ok m)
          (err (make-kernel-error who
                                  GM_ENOENT
                                  (format #f "module ~s is not loaded" mod))))))))

(define (inspect-obarray-contains-var? mod var)
  (hash-fold (lambda (_k v found) (or found (eq? v var)))
             #f
             (module-obarray mod)))

(define (inspect-find-defining-module mod sym var)
  (let ((visited (make-hash-table 32)))
    (define (walk m)
      (cond
       ((or (not m) (hashq-ref visited m)) #f)
       (else
        (hashq-set! visited m #t)
        (let ((direct (module-local-variable m sym)))
          (cond
           ((eq? direct var) m)
           ((inspect-obarray-contains-var? m var) m)
           (else
            (let lp ((uses (module-uses m)))
              (if (null? uses)
                  #f
                  (or (walk (car uses))
                      (lp (cdr uses)))))))))))
    (or (walk mod) mod)))

(define (inspect-symbol-exported? def-mod sym var)
  (cond
   ((memq (module-kind def-mod) '(interface custom-interface)) #t)
   (else
    (let ((pub (module-public-interface def-mod)))
      (and pub
           (or (eq? (module-local-variable pub sym) var)
               (inspect-obarray-contains-var? pub var)))))))

(define* (describe-symbol img sym #:key (module '(guile-user)))
  (inspect-assert-image 'describe-symbol img)
  (unless (symbol? sym)
    (raise-assertion-error 'describe-symbol
                           (format #f "expected symbol, got ~s" sym)))
  (result-and-then
   (inspect-resolve-module-arg 'describe-symbol module)
   (lambda (mod)
     (let* ((local-var (module-local-variable mod sym))
            (var (or local-var (module-variable mod sym))))
       (if (not (and var (variable-bound? var)))
           (err (make-kernel-error 'describe-symbol
                                   GM_ENOENT
                                   (format #f "unbound symbol ~a in ~s"
                                           sym (module-name mod))))
           (let* ((val (variable-ref var))
                  (scope (if local-var 'local 'imported))
                  (def-mod (if local-var
                               mod
                               (inspect-find-defining-module mod sym var)))
                  (def-name (module-name def-mod))
                  (exported? (inspect-symbol-exported? def-mod sym var))
                  (base (describe img val)))
             (ok (%make-description
                  (description-kind base)
                  sym
                  (description-summary base)
                  (description-doc base)
                  (description-signature base)
                  (description-source base)
                  (or def-name (description-module-name base))
                  (description-object-ref base)
                  (description-slots base)
                  (append `((binding-scope . ,scope)
                            (exported? . ,exported?)
                            (queried-module . ,(module-name mod)))
                          (description-meta base))))))))))

(define (describe-object img obj-id)
  (inspect-assert-image 'describe-object img)
  (unless (exact-pos-int? obj-id)
    (raise-assertion-error
     'describe-object
     (format #f "object id must be a positive exact integer, got ~s" obj-id)))
  (result-map (lambda (entry)
                (inspect-describe/ref img (car entry) (cdr entry)))
              (image-object-entry img obj-id)))

;;; --- Drill-down inspection (inspect-slot & inspect-path) ---

(define (inspect-slot-label-matches? label key)
  (cond
   ((equal? label key) #t)
   ((and (symbol? label) (string? key))
    (string=? (symbol->string label) key))
   ((and (string? label) (symbol? key))
    (string=? label (symbol->string key)))
   (else #f)))

(define (inspect-find-slot-in-desc who desc key)
  (let ((slots (description-slots desc)))
    (cond
     ((exact-nonneg-int? key)
      (if (< key (length slots))
          (ok (cdr (list-ref slots key)))
          (err (make-kernel-error who
                                  GM_EINVAL
                                  (format #f "slot index ~a out of range [0, ~a)"
                                          key (length slots))))))
     ((or (symbol? key) (string? key))
      (let loop ((rest slots))
        (cond
         ((null? rest)
          (err (make-kernel-error who
                                  GM_ENOENT
                                  (format #f "slot ~s not found" key))))
         ((inspect-slot-label-matches? (caar rest) key)
          (ok (cdar rest)))
         (else (loop (cdr rest))))))
     (else
      (raise-assertion-error
       who
       (format #f "slot key must be a symbol, string, or non-negative integer, got ~s" key))))))

(define (inspect-lookup-alist-slot who pairs key)
  (cond
   ((exact-nonneg-int? key)
    (if (< key (length pairs))
        (ok ((cdr (list-ref pairs key))))
        (err (make-kernel-error who
                                GM_EINVAL
                                (format #f "slot index ~a out of range [0, ~a)"
                                        key (length pairs))))))
   (else
    (let loop ((rest pairs))
      (cond
       ((null? rest)
        (err (make-kernel-error who GM_ENOENT (format #f "slot ~s not found" key))))
       ((inspect-slot-label-matches? (caar rest) key)
        (ok ((cdar rest))))
       (else (loop (cdr rest))))))))

(define (inspect-parse-free-slot-index key)
  (let ((s (cond ((symbol? key) (symbol->string key))
                 ((string? key) key)
                 (else #f))))
    (and s
         (> (string-length s) 5)
         (string-prefix? "free-" s)
         (let ((n (string->number (substring s 5))))
           (and (exact-nonneg-int? n) n)))))

(define (inspect-direct-slot-value who img val key)
  ;; Direct O(1)/streaming slot resolution for built-in containers & describers so
  ;; drill-down never self-evicts slots when live-image object-limit is small.
  ;; Returns #f to fall back to (describe img val) when a user custom describer applies.
  (let ((entry (inspect-lookup-describer-entry val)))
    (cond
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:ok))
      (inspect-lookup-alist-slot who (list (cons 'value (lambda () (ok-value val)))) key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:err))
      (inspect-lookup-alist-slot who (list (cons 'error (lambda () (err-error val)))) key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:eval-error))
      (let ((ex (eval-error-exception val))
            (base (list (cons 'frames (lambda () (eval-error-frames val)))
                        (cons 'stdout (lambda () (eval-error-stdout val)))
                        (cons 'stderr (lambda () (eval-error-stderr val)))
                        (cons 'warnings (lambda () (eval-error-warnings val))))))
        (inspect-lookup-alist-slot who
                                   (if ex (cons (cons 'exception (lambda () ex)) base) base)
                                   key)))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:eval-outcome))
      (inspect-lookup-alist-slot
       who
       (list (cons 'values (lambda () (eval-outcome-values val)))
             (cons 'stdout (lambda () (eval-outcome-stdout val)))
             (cons 'stderr (lambda () (eval-outcome-stderr val)))
             (cons 'warnings (lambda () (eval-outcome-warnings val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:stack-frame))
      (let* ((bindings (stack-frame-bindings val))
             (hit (cond
                   ((exact-nonneg-int? key)
                    (and (< key (length bindings)) (cdr (list-ref bindings key))))
                   (else
                    (let lp ((rest bindings))
                      (cond
                       ((null? rest) #f)
                       ((inspect-slot-label-matches? (caar rest) key) (cdar rest))
                       (else (lp (cdr rest)))))))))
        (if (not hit)
            (err (make-kernel-error who
                                    (if (exact-nonneg-int? key) GM_EINVAL GM_ENOENT)
                                    (format #f "slot ~s not found" key)))
            (let ((id (object-ref-id hit)))
              (if id
                  (image-object-ref img id)
                  (err (make-kernel-error who
                                          GM_EINVAL
                                          "slot value has no inspectable object id")))))))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:reload-report))
      (inspect-lookup-alist-slot
       who
       (list (cons 'path (lambda () (reload-report-path val)))
             (cons 'added-exports (lambda () (reload-report-added-exports val)))
             (cons 'removed-exports (lambda () (reload-report-removed-exports val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:live-image))
      (inspect-lookup-alist-slot
       who
       (list (cons 'runtime-env (lambda () (detect-runtime-env)))
             (cons 'active-evals (lambda () (image-active-evals val)))
             (cons 'reloads (lambda () (live-image-reloads val)))
             (cons 'recent-objects (lambda () (image-recent-objects val 10)))
             (cons 'debugger-hook (lambda () (live-image-debugger-hook val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:implementation))
      (inspect-lookup-alist-slot who (list (cons 'contract (lambda () (implementation-contract val)))) key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:wire-unknown))
      (inspect-lookup-alist-slot who (list (cons 'payload (lambda () (wire-unknown-payload val)))) key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:os-path))
      (inspect-lookup-alist-slot who (list (cons 'bytes (lambda () (os-path-bytes val)))) key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:sumtree))
      (inspect-lookup-alist-slot
       who
       (list (cons 'summary (lambda () (sumtree-summary val)))
             (cons 'first-item (lambda () (sumtree-first-item val)))
             (cons 'last-item (lambda () (sumtree-last-item val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:sumtree-map))
      (let ((base (list (cons 'sumtree (lambda () (sumtree-map-tree val)))
                        (cons 'min-entry (lambda () (sumtree-map-min-entry val)))
                        (cons 'max-entry (lambda () (sumtree-map-max-entry val))))))
        (inspect-lookup-alist-slot
         who
         (if (sumtree-map-augmented? val)
             (append base (list (cons 'aug-summary (lambda () (sumtree-map-aug-summary val)))))
             base)
         key)))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:sumtree-set))
      (inspect-lookup-alist-slot
       who
       (list (cons 'sumtree (lambda () (sumtree-set-tree val)))
             (cons 'min (lambda () (sumtree-set-min val)))
             (cons 'max (lambda () (sumtree-set-max val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:rope))
      (inspect-lookup-alist-slot
       who
       (list (cons 'summary (lambda () (rope-summary val)))
             (cons 'sumtree (lambda () (rope-sumtree val)))
             (cons 'preview (lambda ()
                              (let ((n (min 96 (rope-byte-length val))))
                                (if (> n 0) (rope-slice->string val 0 n #:lossy? #t) "")))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:ts-parser))
      (inspect-lookup-alist-slot
       who
       (list (cons 'language (lambda () (ts-parser-language val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:ts-tree))
      (let* ((alive? (ts-tree-alive? val))
             (root (and alive? (false-if-exception (ts-tree-root-node val))))
             (pairs (if root
                        (list (cons 'language (lambda () (ts-tree-language val)))
                              (cons 'root-node (lambda () root)))
                        (list (cons 'language (lambda () (ts-tree-language val)))))))
        (inspect-lookup-alist-slot who pairs key)))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:ts-node))
      (let* ((tree (ts-node-tree val))
             (ok-node? (and (ts-tree-alive? tree) (false-if-exception (ts-node-range val))))
             (pairs
              (if ok-node?
                  (list (cons 'tree (lambda () tree))
                        (cons 'named-children
                              (lambda ()
                                (let ((nc (ts-node-named-child-count val)))
                                  (let lp ((i 0) (acc '()))
                                    (if (or (>= i nc) (>= i 16))
                                        (reverse acc)
                                        (lp (+ i 1) (cons (ts-node-named-child val i) acc)))))))
                        (cons 'sexp (lambda () (truncate-string (ts-node-sexp val) 256))))
                  (list (cons 'tree (lambda () tree))))))
        (inspect-lookup-alist-slot who pairs key)))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:ts-query))
      (inspect-lookup-alist-slot
       who
       (list (cons 'language (lambda () (ts-query-language val)))
             (cons 'capture-names (lambda () (ts-query-capture-names val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:buffer))
      (inspect-lookup-alist-slot
       who
       (list (cons 'snapshot (lambda () (buffer-snapshot val)))
             (cons 'rope (lambda () (buffer-snapshot-rope (buffer-snapshot val))))
             (cons 'syntax-tree (lambda () (buffer-snapshot-syntax-tree (buffer-snapshot val))))
             (cons 'undo-node (lambda () (buffer-undo-current-node val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:buffer-snapshot))
      (inspect-lookup-alist-slot
       who
       (list (cons 'rope (lambda () (buffer-snapshot-rope val)))
             (cons 'fragments (lambda () (buffer-snapshot-fragments val)))
             (cons 'syntax-tree (lambda () (buffer-snapshot-syntax-tree val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:inlay))
      (inspect-lookup-alist-slot
       who
       (list (cons 'anchor (lambda () (inlay-anchor val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:fold-range))
      (inspect-lookup-alist-slot
       who
       (list (cons 'start-anchor (lambda () (fold-range-start-anchor val)))
             (cons 'end-anchor (lambda () (fold-range-end-anchor val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:block-decoration))
      (inspect-lookup-alist-slot
       who
       (list (cons 'anchor (lambda () (block-decoration-anchor val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:display-map))
      (inspect-lookup-alist-slot
       who
       (list (cons 'buffer (lambda () (display-map-buffer val)))
             (cons 'snapshot (lambda () (display-map-snapshot val)))
             (cons 'inlays (lambda () (display-map-inlays val)))
             (cons 'folds (lambda () (display-map-folds val)))
             (cons 'blocks (lambda () (display-map-blocks val)))
             (cons 'inlay-map (lambda () (display-map-inlay-map val)))
             (cons 'fold-map (lambda () (display-map-fold-map val)))
             (cons 'block-map (lambda () (display-map-block-map val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:display-snapshot))
      (inspect-lookup-alist-slot
       who
       (list (cons 'buffer-snapshot (lambda () (display-snapshot-buffer-snapshot val)))
             (cons 'rows-sumtree (lambda () (display-snapshot-rows-sumtree val)))
             (cons 'first-row (lambda ()
                                (let ((rc (display-snapshot-row-count val)))
                                  (and (> rc 0) (display-snapshot-row-at val 0)))))
             (cons 'last-row (lambda ()
                               (let ((rc (display-snapshot-row-count val)))
                                 (and (> rc 0) (display-snapshot-row-at val (- rc 1)))))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:display-row))
      (inspect-lookup-alist-slot
       who
       (list (cons 'text (lambda () (display-row-text val)))
             (cons 'segments (lambda () (display-row-segments val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:snapshot-id-set))
      (inspect-lookup-alist-slot
       who
       (list (cons 'ids (lambda () (snapshot-id-set->list val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:state-object))
      (inspect-lookup-alist-slot
       who
       (list (cons 'value (lambda ()
                            (without-read-observation
                             (lambda ()
                               (with-exception-handler
                                 (lambda (_ex) "#<unreadable>")
                                 (lambda () (state-peek val))
                                 #:unwind? #t)))))
             (cons 'policy (lambda () (merge-policy-name (state-object-policy val)))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:derived-state))
      (inspect-lookup-alist-slot
       who
       (list (cons 'value (lambda ()
                            (without-read-observation
                             (lambda ()
                               (with-exception-handler
                                 (lambda (_ex) "#<unreadable>")
                                 (lambda () (derived-state-peek-cached val "#<uncached>"))
                                 #:unwind? #t)))))
             (cons 'dependencies (lambda ()
                                   (without-read-observation
                                    (lambda ()
                                      (with-exception-handler
                                        (lambda (_ex) '())
                                        (lambda () (derived-state-cached-dependencies val))
                                        #:unwind? #t))))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:snapshot))
      (inspect-lookup-alist-slot
       who
       (list (cons 'invalid-set (lambda () (snapshot-invalid-set val)))
             (cons 'modified (lambda () (snapshot-modified val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:snapshot-apply-failure))
      (inspect-lookup-alist-slot
       who
       (list (cons 'conflicts (lambda () (snapshot-apply-failure-conflicts val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:frame-snapshot-observer))
      (inspect-lookup-alist-slot
       who
       (list (cons 'dirty-phases (lambda () (frame-observer-dirty-phases val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:slot-table))
      (inspect-lookup-alist-slot
       who
       (list (cons 'summary-tree (lambda ()
                                   (without-read-observation
                                    (lambda () (slot-table-summary-tree val))))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:change-list))
      (inspect-lookup-alist-slot
       who
       (list (cons 'operations (lambda ()
                                 (without-read-observation
                                  (lambda () (change-list->ops-summary val))))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:composition))
      (inspect-lookup-alist-slot
       who
       (list (cons 'root (lambda ()
                           (without-read-observation
                            (lambda ()
                              (if (composition-disposed? val) #f (composition-root val))))))
             (cons 'slot-table (lambda () (composition-slot-table val)))
             (cons 'frame-observer (lambda () (composition-frame-observer val)))
             (cons 'stats (lambda () (composition-stats val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:composer))
      (inspect-lookup-alist-slot
       who
       (list (cons 'slot-table (lambda () (composer-slot-table val)))
             (cons 'change-list (lambda () (composer-change-list val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:recompose-scope))
      (inspect-lookup-alist-slot
       who
       (list (cons 'anchor (lambda () (recompose-scope-anchor val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:composition-local))
      (inspect-lookup-alist-slot
       who
       (list (cons 'default-thunk (lambda () (composition-local-default-thunk val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:ui-theme))
      (inspect-lookup-alist-slot
       who
       (list (cons 'faces (lambda () (ui-theme-face-names val)))
             (cons 'captures (lambda () (ui-theme-capture-names val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:text-surface))
      (inspect-lookup-alist-slot
       who
       (list (cons 'lines (lambda () (surface->lines val #:trim-trailing? #t))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:ansi-encoder))
      (inspect-lookup-alist-slot
       who
       (list (cons 'color-mode (lambda () (ansi-encoder-color-mode val)))
             (cons 'last-byte-count (lambda () (ansi-encoder-last-byte-count val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:tty-input-parser))
      (inspect-lookup-alist-slot
       who
       (list (cons 'state (lambda () (tty-input-parser-state val)))
             (cons 'pending-escape? (lambda () (tty-input-pending-escape? val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:modifier))
      (let ((cnt (modifier-element-count val)))
        (if (exact-nonneg-int? key)
            (if (< key cnt)
                (ok (vector-ref (modifier-elements val) key))
                (err (make-kernel-error who GM_EINVAL
                                        (format #f "slot index ~a out of range [0, ~a)"
                                                key cnt))))
            (err (make-kernel-error who GM_ENOENT (format #f "slot ~s not found" key))))))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:modifier-element))
      (inspect-lookup-alist-slot
       who
       (list (cons 'props (lambda () (me-props val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:modifier-chain))
      (inspect-lookup-alist-slot
       who
       (list (cons 'modifier (lambda () (modifier-chain-modifier val)))
             (cons 'nodes (lambda () (modifier-chain->list val)))
             (cons 'owner (lambda () (modifier-chain-owner val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:layout-node))
      (inspect-lookup-alist-slot
       who
       (list (cons 'modifier-chain (lambda ()
                                     (without-read-observation
                                      (lambda () (layout-node-modifier-chain val)))))
             (cons 'children (lambda ()
                               (without-read-observation
                                (lambda () (layout-node-children val)))))
             (cons 'parent (lambda ()
                             (without-read-observation
                              (lambda () (layout-node-parent val)))))
             (cons 'subcompose-state (lambda ()
                                       (without-read-observation
                                        (lambda () (layout-node-subcompose-state val))))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:headless-session))
      (inspect-lookup-alist-slot
       who
       (list (cons 'composition (lambda () (headless-composition val)))
             (cons 'root (lambda () (headless-root val)))
             (cons 'surface (lambda () (headless-surface val)))
             (cons 'encoder (lambda () (headless-encoder val)))
             (cons 'focus-manager (lambda () (headless-focus-manager val)))
             (cons 'input-parser (lambda () (headless-input-parser val)))
             (cons 'theme (lambda () (headless-theme val)))
             (cons 'lines (lambda ()
                            (without-read-observation
                             (lambda ()
                               (if (headless-session-disposed? val)
                                   '()
                                   (map (lambda (ln) (truncate-string ln 120))
                                        (inspect-take-up-to 24 (headless-lines val #:trim-trailing? #t))))))))
             (cons 'cursor (lambda ()
                             (without-read-observation
                              (lambda ()
                                (if (headless-session-disposed? val)
                                    #f
                                    (headless-cursor val))))))
             (cons 'stats (lambda () (headless-stats val))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:editor-view-state))
      (inspect-lookup-alist-slot
       who
       (list (cons 'buffer (lambda () (editor-view-buffer val)))
             (cons 'display-map (lambda () (editor-view-display-map val)))
             (cons 'display-snapshot (lambda ()
                                       (without-read-observation
                                        (lambda () (editor-view-display-snapshot val)))))
             (cons 'point-anchor (lambda ()
                                   (without-read-observation
                                    (lambda () (editor-view-point-anchor val)))))
             (cons 'mark-anchor (lambda ()
                                  (without-read-observation
                                   (lambda () (editor-view-mark-anchor val)))))
             (cons 'highlight-query (lambda ()
                                      (without-read-observation
                                       (lambda () (editor-view-highlight-query val))))))
       key))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:tty-session))
      (inspect-lookup-alist-slot
       who
       (list (cons 'headless-session (lambda () (tty-session-headless val)))
             (cons 'composition (lambda () (tty-session-composition val)))
             (cons 'root (lambda () (tty-session-root val)))
             (cons 'surface (lambda () (tty-session-surface val)))
             (cons 'encoder (lambda () (tty-session-encoder val)))
             (cons 'focus-manager (lambda () (tty-session-focus-manager val)))
             (cons 'lines (lambda ()
                            (without-read-observation
                             (lambda ()
                               (let ((hs (tty-session-headless val)))
                                 (if (or (tty-session-closed? val)
                                         (headless-session-disposed? hs))
                                     '()
                                     (map (lambda (ln) (truncate-string ln 120))
                                          (inspect-take-up-to 24 (headless-lines hs #:trim-trailing? #t)))))))))
             (cons 'stats (lambda () (tty-session-stats val))))
       key))
     (entry #f)
     ((pair? val)
      (cond
       ((exact-nonneg-int? key)
        (let loop ((cur val) (i 0))
          (cond
           ((not (pair? cur))
            (err (make-kernel-error who GM_EINVAL
                                    (format #f "slot index ~a out of range" key))))
           ((= i key) (ok (car cur)))
           ((>= i %inspect-max-list-scan)
            (err (make-kernel-error who GM_EINVAL
                                    (format #f "slot index ~a exceeds scan limit" key))))
           (else (loop (cdr cur) (+ i 1))))))
       ((inspect-slot-label-matches? 'tail key)
        (let loop ((cur val) (slow val) (step 0))
          (cond
           ((null? cur)
            (err (make-kernel-error who GM_ENOENT "slot tail not found")))
           ((not (pair? cur)) (ok cur))
           ((or (and (> step 0) (eq? cur slow)) (>= step %inspect-max-list-scan))
            (err (make-kernel-error who GM_ENOENT "slot tail not found")))
           (else
            (loop (cdr cur)
                  (if (and (odd? step) (pair? slow)) (cdr slow) slow)
                  (+ step 1))))))
       (else
        (err (make-kernel-error who GM_ENOENT (format #f "slot ~s not found" key))))))
     ((vector? val)
      (if (exact-nonneg-int? key)
          (if (< key (vector-length val))
              (ok (vector-ref val key))
              (err (make-kernel-error who GM_EINVAL
                                      (format #f "slot index ~a out of range [0, ~a)"
                                              key (vector-length val)))))
          (err (make-kernel-error who GM_ENOENT (format #f "slot ~s not found" key)))))
     ((bytevector? val)
      (if (exact-nonneg-int? key)
          (if (< key (bytevector-length val))
              (ok (bytevector-u8-ref val key))
              (err (make-kernel-error who GM_EINVAL
                                      (format #f "slot index ~a out of range [0, ~a)"
                                              key (bytevector-length val)))))
          (err (make-kernel-error who GM_ENOENT (format #f "slot ~s not found" key)))))
     ((hash-table? val)
      (cond
       ((exact-nonneg-int? key)
        (let ((found? #f)
              (found-val #f)
              (total 0))
          (hash-for-each
           (lambda (_k v)
             (when (= total key)
               (set! found? #t)
               (set! found-val v))
             (set! total (+ total 1)))
           val)
          (if found?
              (ok found-val)
              (let ((hit (hashv-ref val key %inspect-not-found)))
                (if (not (eq? hit %inspect-not-found))
                    (ok hit)
                    (err (make-kernel-error who
                                            GM_EINVAL
                                            (format #f "slot index ~a out of range [0, ~a)"
                                                    key total))))))))
       (else
        (let ((direct-hit (hash-ref val key %inspect-not-found)))
          (if (not (eq? direct-hit %inspect-not-found))
              (ok direct-hit)
              (let ((found? #f)
                    (found-val #f))
                (hash-for-each
                 (lambda (k v)
                   (when (and (not found?)
                              (inspect-slot-label-matches? (inspect-safe-repr k 80) key))
                     (set! found? #t)
                     (set! found-val v)))
                 val)
                (if found?
                    (ok found-val)
                    (err (make-kernel-error who GM_ENOENT (format #f "slot ~s not found" key))))))))))
     ((module? val)
      (let* ((mname (module-name val))
             (reloads (live-image-reloads img))
             (reload-entry (and mname (assoc mname reloads)))
             (reload-rep (and reload-entry (cdr reload-entry)))
             (exports (inspect-module-exports val))
             (export-pairs
              (let loop ((rest exports) (acc '()))
                (if (null? rest)
                    (reverse acc)
                    (let* ((sym (car rest))
                           (var (module-variable val sym)))
                      (if (and var (variable-bound? var))
                          (loop (cdr rest) (cons (cons sym (lambda () (variable-ref var))) acc))
                          (loop (cdr rest) acc))))))
             (all-pairs (if reload-rep
                            (cons (cons 'last-reload (lambda () reload-rep)) export-pairs)
                            export-pairs)))
        (inspect-lookup-alist-slot who all-pairs key)))
     ((procedure? val)
      (let* ((n (if (program? val)
                    (or (false-if-exception (program-num-free-variables val)) 0)
                    0))
             (idx (cond
                   ((exact-nonneg-int? key)
                    (and (< key n) key))
                   (else
                    (let ((parsed (inspect-parse-free-slot-index key)))
                      (and parsed (< parsed n) parsed))))))
        (if idx
            (ok (with-exception-handler
                  (lambda (_ex) #f)
                  (lambda () (program-free-variable-ref val idx))
                  #:unwind? #t))
            (err (make-kernel-error who
                                    (if (exact-nonneg-int? key) GM_EINVAL GM_ENOENT)
                                    (format #f "slot ~s not found" key))))))
     ((macro? val)
      (let ((tf (false-if-exception (macro-transformer val))))
        (if tf
            (inspect-lookup-alist-slot who (list (cons 'transformer (lambda () tf))) key)
            (err (make-kernel-error who
                                    (if (exact-nonneg-int? key) GM_EINVAL GM_ENOENT)
                                    (format #f "slot ~s not found" key))))))
     ((atomic-box? val)
      (inspect-lookup-alist-slot who (list (cons 'value (lambda () (atomic-box-ref val)))) key))
     ((and (record? val)
           (not (record-type? val))
           (not (false-if-exception (exception? val))))
      (let* ((rtd (record-type-descriptor val))
             (fields (or (false-if-exception (record-type-fields rtd)) '()))
             (fname (cond
                     ((exact-nonneg-int? key)
                      (and (< key (length fields)) (list-ref fields key)))
                     (else
                      (let lp ((fs fields))
                        (cond
                         ((null? fs) #f)
                         ((inspect-slot-label-matches? (car fs) key) (car fs))
                         (else (lp (cdr fs)))))))))
        (if fname
            (ok (with-exception-handler
                  (lambda (_ex) "#<unreadable>")
                  (lambda () ((record-accessor rtd fname) val))
                  #:unwind? #t))
            (err (make-kernel-error who
                                    (if (exact-nonneg-int? key) GM_EINVAL GM_ENOENT)
                                    (format #f "slot ~s not found" key))))))
     (else #f))))

(define (inspect-step-value who img val key)
  (let ((direct (inspect-direct-slot-value who img val key)))
    (if direct
        direct
        (let ((desc (describe img val)))
          (result-and-then
           (inspect-find-slot-in-desc who desc key)
           (lambda (slot-ref)
             (let ((next-id (object-ref-id slot-ref)))
               (if next-id
                   (image-object-ref img next-id)
                   (err (make-kernel-error who
                                           GM_EINVAL
                                           "slot value has no inspectable object id"))))))))))

(define (inspect-slot img obj-id key)
  (inspect-assert-image 'inspect-slot img)
  (unless (exact-pos-int? obj-id)
    (raise-assertion-error
     'inspect-slot
     (format #f "object id must be a positive exact integer, got ~s" obj-id)))
  (unless (or (symbol? key) (string? key) (exact-nonneg-int? key))
    (raise-assertion-error
     'inspect-slot
     (format #f "slot key must be a symbol, string, or non-negative integer, got ~s" key)))
  (result-and-then
   (image-object-ref img obj-id)
   (lambda (val)
     (result-map
      (lambda (next-val) (describe img next-val))
      (inspect-step-value 'inspect-slot img val key)))))

(define (inspect-path img obj-id keys)
  (inspect-assert-image 'inspect-path img)
  (unless (exact-pos-int? obj-id)
    (raise-assertion-error
     'inspect-path
     (format #f "object id must be a positive exact integer, got ~s" obj-id)))
  (unless (list? keys)
    (raise-assertion-error
     'inspect-path
     (format #f "keys must be a proper list, got ~s" keys)))
  (for-each
   (lambda (k)
     (unless (or (symbol? k) (string? k) (exact-nonneg-int? k))
       (raise-assertion-error
        'inspect-path
        (format #f "path key must be a symbol, string, or non-negative integer, got ~s" k))))
   keys)
  (result-and-then
   (image-object-ref img obj-id)
   (lambda (start-val)
     (let loop ((cur-val start-val) (rest keys))
       (if (null? rest)
           (ok (describe img cur-val))
           (result-and-then
            (inspect-step-value 'inspect-path img cur-val (car rest))
            (lambda (next-val)
              (loop next-val (cdr rest)))))))))

;;; --- find-source ---

(define (inspect-value->source-loc val)
  (cond
   ((source-loc? val) val)
   ((procedure? val)
    (and (program? val)
         (let ((raw (false-if-exception (program-source val 0))))
           (and raw (inspect-raw-src->source-loc raw)))))
   ((macro? val)
    (let ((tf (false-if-exception (macro-transformer val))))
      (and (procedure? tf)
           (program? tf)
           (let ((raw (false-if-exception (program-source tf 0))))
             (and raw (inspect-raw-src->source-loc raw))))))
   ((module? val)
    (let ((mname (module-name val)))
      (and (symbol-list-nonempty? mname)
           (let* ((rel (module-name->rel-path mname))
                  (resolved (and rel (inspect-resolve-module-source-path rel))))
             (and resolved (make-source-loc rel #:resolved-path resolved))))))
   ((stack-frame? val)
    (and (stack-frame-filename val)
         (make-source-loc (stack-frame-filename val)
                          #:line (stack-frame-line val)
                          #:col (stack-frame-col val))))
   ((reload-report? val)
    (let ((p (os-path->display-string (reload-report-path val))))
      (make-source-loc p #:resolved-path p)))
   (else #f)))

(define* (find-source img target #:key (module '(guile-user)))
  (inspect-assert-image 'find-source img)
  (inspect-assert-module-spec 'find-source module)
  (cond
   ((exact-pos-int? target)
    (result-and-then
     (image-object-ref img target)
     (lambda (val)
       (let ((loc (inspect-value->source-loc val)))
         (if loc
             (ok loc)
             (err (make-kernel-error 'find-source
                                     GM_ENOENT
                                     (format #f "no source location for object $~a" target))))))))
   ((symbol? target)
    (result-and-then
     (inspect-resolve-module-arg 'find-source module)
     (lambda (mod)
       (let ((var (module-variable mod target)))
         (if (not (and var (variable-bound? var)))
             (err (make-kernel-error 'find-source
                                     GM_ENOENT
                                     (format #f "unbound symbol ~a in ~s"
                                             target (module-name mod))))
             (let ((loc (inspect-value->source-loc (variable-ref var))))
               (if loc
                   (ok loc)
                   (err (make-kernel-error 'find-source
                                           GM_ENOENT
                                           (format #f "no source location for ~a" target))))))))))
   ((symbol-list-nonempty? target)
    (let ((rel (module-name->rel-path target)))
      (if (not rel)
          (err (make-kernel-error 'find-source
                                  GM_EINVAL
                                  (format #f "invalid module name: ~s" target)))
          (let ((resolved (inspect-resolve-module-source-path rel)))
            (if resolved
                (ok (make-source-loc rel #:resolved-path resolved))
                (err (make-kernel-error 'find-source
                                        GM_ENOENT
                                        (format #f "module source not found: ~a" rel))))))))
   (else
    (let ((loc (inspect-value->source-loc target)))
      (if loc
          (ok loc)
          (err (make-kernel-error 'find-source
                                  GM_ENOENT
                                  (format #f "no source location for ~s" target))))))))

;;; --- apropos ---

(define (inspect-all-loaded-modules)
  (let ((root (resolve-module '() #f #:ensure #f))
        (visited (make-hash-table 128))
        (mods '()))
    (define (walk mod)
      (when (and mod (not (hashq-ref visited mod)))
        (hashq-set! visited mod #t)
        (when (symbol-list-nonempty? (module-name mod))
          (set! mods (cons mod mods)))
        (hash-for-each (lambda (_k sub) (walk sub)) (module-submodules mod))))
    (when root (walk root))
    mods))

(define (inspect-apropos-rank pattern sym-str doc-str include-docs?)
  (cond
   ((ascii-ci=? sym-str pattern) 0)
   ((ascii-prefix-ci? pattern sym-str) 1)
   ((ascii-contains-ci? sym-str pattern) 2)
   ((and include-docs? (string? doc-str) (ascii-contains-ci? doc-str pattern)) 3)
   (else #f)))

(define (inspect-take-up-to n xs)
  (let loop ((rest xs) (k 0) (acc '()))
    (if (or (null? rest) (>= k n))
        (reverse acc)
        (loop (cdr rest) (+ k 1) (cons (car rest) acc)))))

(define (inspect-value-doc val)
  (let ((d (cond
            ((procedure? val)
             (false-if-exception (procedure-documentation val)))
            ((macro? val)
             (let ((tf (false-if-exception (macro-transformer val))))
               (and (procedure? tf)
                    (false-if-exception (procedure-documentation tf)))))
            (else #f))))
    (and (string? d) d)))

(define* (apropos img pattern
                  #:key
                  (module #f)
                  (exported-only? #f)
                  (include-docs? #t)
                  (limit 100))
  (inspect-assert-image 'apropos img)
  (unless (string? pattern)
    (raise-assertion-error 'apropos
                           (format #f "pattern must be a string, got ~s" pattern)))
  (inspect-assert-module-spec 'apropos module)
  (unless (boolean? exported-only?)
    (raise-assertion-error 'apropos
                           (format #f "exported-only? must be boolean, got ~s" exported-only?)))
  (unless (boolean? include-docs?)
    (raise-assertion-error 'apropos
                           (format #f "include-docs? must be boolean, got ~s" include-docs?)))
  (unless (exact-nonneg-int? limit)
    (raise-assertion-error 'apropos
                           (format #f "limit must be a non-negative exact integer, got ~s" limit)))
  (if (= limit 0)
      '()
      (let* ((mods (cond
                    ((not module) (inspect-all-loaded-modules))
                    ((module? module) (list module))
                    (else
                     (let ((m (resolve-module module #f #:ensure #f)))
                       (if m (list m) '())))))
             (ranked '()))
        (for-each
         (lambda (mod)
           (let* ((mname (module-name mod))
                  (mname-str (format #f "~s" mname))
                  (iface (module-public-interface mod))
                  (seen (make-hash-table 32)))
             (define (scan-table tbl forced-exported?)
               (when tbl
                 (hash-for-each
                  (lambda (sym var)
                    (when (and (symbol? sym)
                               (not (hashq-ref seen sym))
                               (variable-bound? var))
                      (hashq-set! seen sym #t)
                      (let* ((val (variable-ref var))
                             (sym-str (symbol->string sym))
                             (doc (inspect-value-doc val))
                             (rk (inspect-apropos-rank pattern sym-str doc include-docs?)))
                        (when rk
                          (let* ((exp? (or forced-exported?
                                           (and iface
                                                (eq? (module-local-variable iface sym) var))))
                                 (kind (inspect-binding-kind val))
                                 (dline (inspect-first-line doc))
                                 (summary (format #f "~a" kind)))
                            (set! ranked
                                  (cons (vector rk
                                                sym-str
                                                mname-str
                                                (%make-apropos-hit mname sym kind
                                                                   (and exp? #t)
                                                                   summary dline))
                                        ranked)))))))
                  tbl)))
             (if exported-only?
                 (scan-table (and iface (module-obarray iface)) #t)
                 (begin
                   (scan-table (module-obarray mod) #f)
                   (scan-table (and iface (module-obarray iface)) #t)))))
         mods)
        (let ((sorted
               (sort ranked
                     (lambda (a b)
                       (let ((ra (vector-ref a 0)) (rb (vector-ref b 0)))
                         (if (not (= ra rb))
                             (< ra rb)
                             (let ((sa (vector-ref a 1)) (sb (vector-ref b 1)))
                               (if (not (string=? sa sb))
                                   (string<? sa sb)
                                   (string<? (vector-ref a 2) (vector-ref b 2))))))))))
          (map (lambda (v) (vector-ref v 3))
               (inspect-take-up-to limit sorted))))))

;;; --- Human-readable text formatters ---

(define* (format-description desc #:key (max-slots 32))
  (inspect-assert-description 'format-description desc)
  (unless (exact-nonneg-int? max-slots)
    (raise-assertion-error
     'format-description
     (format #f "max-slots must be a non-negative exact integer, got ~s" max-slots)))
  (let ((p (open-output-string))
        (capped-slots (min max-slots %inspect-max-wire-slots)))
    (let ((ref (description-object-ref desc)))
      (format p "~a" (truncate-string (description-summary desc) %inspect-max-summary-string))
      (when (and ref (object-ref-id ref))
        (format p "  [$~a]" (object-ref-id ref)))
      (newline p))
    (when (description-module-name desc)
      (format p "  module:    ~a~%" (inspect-safe-repr (description-module-name desc) 512)))
    (when (description-source desc)
      (format p "  source:    ~a~%"
              (truncate-string (format-source-loc (description-source desc)) 1024)))
    (when (description-signature desc)
      (format p "  signature: ~a~%" (inspect-safe-repr (description-signature desc) 512)))
    (when (description-doc desc)
      (format p "  doc:~%    ~a~%"
              (truncate-string (description-doc desc) %inspect-max-doc-string)))
    (let ((slots (description-slots desc)))
      (unless (null? slots)
        (let ((shown (inspect-take-up-to capped-slots slots)))
          (format p "  slots (~a):~%" (length slots))
          (let loop ((rest shown) (idx 0))
            (unless (null? rest)
              (let* ((pair (car rest))
                     (lbl (car pair))
                     (lbl-str (if (string? lbl)
                                  (truncate-string lbl 256)
                                  (inspect-safe-repr lbl 256)))
                     (sref (cdr pair))
                     (sid (object-ref-id sref)))
                (format p "    [~a] ~a = ~a~a~%"
                        idx
                        lbl-str
                        (truncate-string (object-ref-repr sref) 512)
                        (if sid (format #f "  [$~a]" sid) "")))
              (loop (cdr rest) (+ idx 1))))
          (when (> (length slots) capped-slots)
            (format p "    ... (~a more slots)~%" (- (length slots) capped-slots))))))
    (let ((s (get-output-string p)))
      (close-port p)
      s)))

(define (format-apropos-hits hits)
  (unless (and (list? hits) (every apropos-hit? hits))
    (raise-assertion-error 'format-apropos-hits
                           (format #f "expected list of apropos-hit, got ~s" hits)))
  (let ((p (open-output-string)))
    (for-each
     (lambda (h)
       (format p "~s :: ~a [~a~a]"
               (apropos-hit-module h)
               (apropos-hit-symbol h)
               (apropos-hit-kind h)
               (if (apropos-hit-exported? h) "" ", internal"))
       (when (apropos-hit-doc-line h)
         (format p " — ~a" (truncate-string (apropos-hit-doc-line h) %inspect-max-doc-line-chars)))
       (newline p))
     hits)
    (let ((s (get-output-string p)))
      (close-port p)
      s)))
