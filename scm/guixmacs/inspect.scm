;;; guixmacs --- Data-first extensible introspection, describe-*, apropos & find-source
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs inspect)
  #:use-module ((srfi srfi-1) #:select (every filter))
  #:use-module (srfi srfi-9)
  #:use-module (rnrs bytevectors)
  #:use-module (ice-9 atomic)
  #:use-module (ice-9 binary-ports)
  #:use-module (ice-9 exceptions)
  #:use-module (ice-9 ports)
  #:use-module (ice-9 threads)
  #:use-module ((guixmacs kernel raw) #:select (GM_ENOENT GM_EINVAL GM_EFBIG))
  #:use-module (guixmacs result)
  #:use-module (guixmacs utf8)
  #:use-module (guixmacs env)
  #:use-module (guixmacs contracts)
  #:use-module (guixmacs kernel reactor)
  #:use-module (guixmacs kernel pool)
  #:use-module (guixmacs kernel pty)
  #:use-module (guixmacs image)
  #:autoload (ice-9 pretty-print) (truncated-print)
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
(define %inspect-max-excerpt-context 200)
(define %inspect-max-wire-nodes 2048)
(define %inspect-max-wire-string 16384)
(define %inspect-max-summary-string 1024)
(define %inspect-max-doc-string 16384)

;;; --- Record definitions ---

(define-record-type <source-loc>
  (%make-source-loc filename line col resolved-path)
  source-loc?
  (filename source-loc-filename)
  (line source-loc-line)
  (col source-loc-col)
  (resolved-path source-loc-resolved-path))

(define-record-type <description>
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

(define-record-type <apropos-hit>
  (%make-apropos-hit module symbol kind exported? summary doc-line)
  apropos-hit?
  (module apropos-hit-module)
  (symbol apropos-hit-symbol)
  (kind apropos-hit-kind)
  (exported? apropos-hit-exported?)
  (summary apropos-hit-summary)
  (doc-line apropos-hit-doc-line))

;;; --- Validation & utility helpers ---

(define (inspect-exact-nonneg? x)
  (and (integer? x) (exact? x) (>= x 0)))

(define (inspect-exact-pos? x)
  (and (integer? x) (exact? x) (> x 0)))

(define (inspect-mod-name-list? x)
  (and (list? x)
       (not (null? x))
       (every symbol? x)))

(define (inspect-assert-image who img)
  (unless (live-image? img)
    (raise-assertion-error who (format #f "expected live-image, got ~s" img))))

(define (inspect-assert-module-spec who mod)
  (unless (or (not mod) (module? mod) (inspect-mod-name-list? mod))
    (raise-assertion-error
     who
     (format #f "module must be #f, a module, or a non-empty list of symbols, got ~s" mod))))

(define (inspect-assert-source-loc who loc)
  (unless (source-loc? loc)
    (raise-assertion-error who (format #f "expected source-loc, got ~s" loc))))

(define (inspect-assert-description who desc)
  (unless (description? desc)
    (raise-assertion-error who (format #f "expected description, got ~s" desc))))

(define (inspect-ascii-downcase ch)
  (if (and (char>=? ch #\A) (char<=? ch #\Z))
      (integer->char (+ (char->integer ch) 32))
      ch))

(define (inspect-string-contains-ci? haystack needle)
  (let ((hlen (string-length haystack))
        (nlen (string-length needle)))
    (cond
     ((= nlen 0) #t)
     ((> nlen hlen) #f)
     (else
      (let ((limit (- hlen nlen)))
        (let outer ((i 0))
          (cond
           ((> i limit) #f)
           ((let inner ((j 0))
              (cond
               ((= j nlen) #t)
               ((char=? (inspect-ascii-downcase (string-ref haystack (+ i j)))
                        (inspect-ascii-downcase (string-ref needle j)))
                (inner (+ j 1)))
               (else #f)))
            #t)
           (else (outer (+ i 1))))))))))

(define (inspect-string-prefix-ci? prefix str)
  (let ((plen (string-length prefix))
        (slen (string-length str)))
    (and (<= plen slen)
         (let loop ((i 0))
           (cond
            ((= i plen) #t)
            ((char=? (inspect-ascii-downcase (string-ref prefix i))
                     (inspect-ascii-downcase (string-ref str i)))
             (loop (+ i 1)))
            (else #f))))))

(define (inspect-string-ci=? a b)
  (and (= (string-length a) (string-length b))
       (inspect-string-prefix-ci? a b)))

(define (inspect-first-line s)
  (and (string? s)
       (let ((nl (string-index s #\newline)))
         (if nl (substring s 0 nl) s))))

(define (inspect-sort-symbols syms)
  (sort syms (lambda (a b)
               (string<? (symbol->string a) (symbol->string b)))))

(define (inspect-truncate-string s max-len)
  (if (and (string? s) (> (string-length s) max-len))
      (string-append (substring s 0 max-len) "...")
      s))

(define (inspect-safe-repr val max-width)
  (with-exception-handler
    (lambda (_ex) "#<unprintable>")
    (lambda ()
      (let ((p (open-output-string)))
        (with-exception-handler
          (lambda (ex)
            (false-if-exception (close-port p))
            (raise-exception ex))
          (lambda ()
            (truncated-print val p #:width max-width)
            (let ((s (get-output-string p)))
              (close-port p)
              (inspect-truncate-string s max-width)))
          #:unwind? #t)))
    #:unwind? #t))

(define (inspect-slot-cap img default-cap)
  (min default-cap (max 1 (- (live-image-object-limit img) 2))))

(define (inspect-valid-mod-segment? seg)
  (and (string? seg)
       (not (string-null? seg))
       (not (string=? seg "."))
       (not (string=? seg ".."))
       (not (string-index seg #\/))
       (not (string-index seg #\nul))))

(define (inspect-mod-name->rel-path mod-name)
  (let loop ((rest mod-name) (acc ""))
    (if (null? rest)
        (string-append acc ".scm")
        (let ((seg (symbol->string (car rest))))
          (if (not (inspect-valid-mod-segment? seg))
              #f
              (loop (cdr rest)
                    (if (string-null? acc)
                        seg
                        (string-append acc "/" seg))))))))

(define (inspect-resolve-module-source-path rel)
  (and (string? rel)
       (not (string-null? rel))
       (not (string-index rel #\nul))
       (search-path %load-path rel)))

(define (inspect-resolve-source-path filename)
  (and (string? filename)
       (not (string-null? filename))
       (not (string-index filename #\nul))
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
  (when (and line (not (inspect-exact-pos? line)))
    (raise-assertion-error
     'make-source-loc
     (format #f "line must be #f or a positive exact integer, got ~s" line)))
  (when (and col (not (inspect-exact-nonneg? col)))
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
  ;; Normalizes (offset file line . col) or #(file line col) with 0-based line -> 1-based line.
  (cond
   ((and (pair? src) (pair? (cdr src)) (pair? (cddr src)))
    (let ((file (cadr src))
          (line (caddr src))
          (col (cdddr src)))
      (and (string? file)
           (make-source-loc file
                            #:line (and (inspect-exact-nonneg? line) (+ line 1))
                            #:col (and (inspect-exact-nonneg? col) col)))))
   ((and (vector? src) (>= (vector-length src) 3))
    (let ((file (vector-ref src 0))
          (line (vector-ref src 1))
          (col (vector-ref src 2)))
      (and (string? file)
           (make-source-loc file
                            #:line (and (inspect-exact-nonneg? line) (+ line 1))
                            #:col (and (inspect-exact-nonneg? col) col)))))
   (else #f)))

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
  `((filename . ,(source-loc-filename loc))
    (line . ,(source-loc-line loc))
    (col . ,(source-loc-col loc))
    (resolved-path . ,(source-loc-resolved-path loc))))

(define (inspect-read-file-utf8 who path)
  (catch 'system-error
    (lambda ()
      (let ((st (stat path)))
        (cond
         ((not (eq? (stat:type st) 'regular))
          (err (make-kernel-error who
                                  GM_EINVAL
                                  (format #f "source path is not a regular file: ~a" path))))
         ((> (stat:size st) %inspect-max-source-bytes)
          (err (make-kernel-error who
                                  GM_EFBIG
                                  (format #f "source file exceeds ~a byte limit: ~a"
                                          %inspect-max-source-bytes path))))
         (else
          (let ((p (open-file path "rb")))
            (let ((bv
                   (with-exception-handler
                     (lambda (ex)
                       (false-if-exception (close-port p))
                       (raise-exception ex))
                     (lambda ()
                       (let ((raw (get-bytevector-n p (+ %inspect-max-source-bytes 1))))
                         (if (eof-object? raw)
                             (make-bytevector 0)
                             raw)))
                     #:unwind? #t)))
              (false-if-exception (close-port p))
              (if (> (bytevector-length bv) %inspect-max-source-bytes)
                  (err (make-kernel-error who
                                          GM_EFBIG
                                          (format #f "source file exceeds ~a byte limit: ~a"
                                                  %inspect-max-source-bytes path)))
                  (utf8->string-strict bv))))))))
    (lambda args
      (err (errno->kernel-error who (system-error-errno args))))))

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

(define* (source-loc-excerpt loc #:key (before 2) (after 8))
  (inspect-assert-source-loc 'source-loc-excerpt loc)
  (unless (inspect-exact-nonneg? before)
    (raise-assertion-error
     'source-loc-excerpt
     (format #f "before must be a non-negative exact integer, got ~s" before)))
  (unless (inspect-exact-nonneg? after)
    (raise-assertion-error
     'source-loc-excerpt
     (format #f "after must be a non-negative exact integer, got ~s" after)))
  (let ((path (or (source-loc-resolved-path loc)
                  (inspect-resolve-source-path (source-loc-filename loc)))))
    (if (not path)
        (err (make-kernel-error 'source-loc-excerpt
                                GM_ENOENT
                                (format #f "source file not found: ~a"
                                        (source-loc-filename loc))))
        (result-and-then
         (inspect-read-file-utf8 'source-loc-excerpt path)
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
                                 (inspect-exact-nonneg? (car s)))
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
  (and ref
       `((id . ,(object-ref-id ref))
         (type . ,(object-ref-type ref))
         (repr . ,(inspect-truncate-string (object-ref-repr ref) 512)))))

(define (inspect-wire-sanitize val depth budget)
  (cond
   ((<= (car budget) 0) "#<truncated>")
   (else
    (set-car! budget (- (car budget) 1))
    (cond
     ((>= depth 8) "#<...>")
     ((string? val)
      (inspect-truncate-string val %inspect-max-wire-string))
     ((or (boolean? val) (null? val) (symbol? val) (char? val))
      val)
     ((number? val)
      (if (and (real? val) (finite? val))
          val
          (inspect-safe-repr val 120)))
     ((bytevector? val)
      (format #f "#vu8(~a bytes)" (bytevector-length val)))
     ((source-loc? val) (source-loc->wire val))
     ((object-ref? val) (inspect-object-ref->wire val))
     ((os-path? val)
      (inspect-truncate-string (os-path->display-string val) %inspect-max-wire-string))
     ((pair? val)
      (let loop ((cur val) (n 0) (acc '()))
        (cond
         ((null? cur) (reverse acc))
         ((<= (car budget) 0) (reverse (cons '... acc)))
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
      (let ((len (min (vector-length val) 64)))
        (let loop ((i 0) (acc '()))
          (cond
           ((>= i len) (reverse acc))
           ((<= (car budget) 0) (reverse (cons '... acc)))
           (else
            (loop (+ i 1)
                  (cons (inspect-wire-sanitize (vector-ref val i) (+ depth 1) budget) acc)))))))
     (else
      (inspect-safe-repr val 120))))))

(define (description->wire desc)
  (inspect-assert-description 'description->wire desc)
  (let ((budget (list %inspect-max-wire-nodes)))
    `((kind . ,(description-kind desc))
      (name . ,(inspect-wire-sanitize (description-name desc) 0 budget))
      (summary . ,(inspect-truncate-string (description-summary desc) %inspect-max-summary-string))
      (doc . ,(and (description-doc desc)
                   (inspect-truncate-string (description-doc desc) %inspect-max-doc-string)))
      (signature . ,(inspect-wire-sanitize (description-signature desc) 0 budget))
      (source . ,(and (description-source desc)
                      (source-loc->wire (description-source desc))))
      (module-name . ,(inspect-wire-sanitize (description-module-name desc) 0 budget))
      (object-ref . ,(inspect-object-ref->wire (description-object-ref desc)))
      (slots . ,(map (lambda (pair)
                       (cons (inspect-wire-sanitize (car pair) 0 budget)
                             (inspect-object-ref->wire (cdr pair))))
                     (description-slots desc)))
      (meta . ,(inspect-wire-sanitize (description-meta desc) 0 budget)))))

(define (apropos-hit->wire hit)
  (unless (apropos-hit? hit)
    (raise-assertion-error 'apropos-hit->wire
                           (format #f "expected apropos-hit, got ~s" hit)))
  `((module . ,(apropos-hit-module hit))
    (symbol . ,(apropos-hit-symbol hit))
    (kind . ,(apropos-hit-kind hit))
    (exported? . ,(apropos-hit-exported? hit))
    (summary . ,(apropos-hit-summary hit))
    (doc-line . ,(apropos-hit-doc-line hit))))

;;; --- Extensible describer registry ---

(define-record-type <describer-entry>
  (%make-describer-entry name priority seq pred handler)
  describer-entry?
  (name describer-entry-name)
  (priority describer-entry-priority)
  (seq describer-entry-seq)
  (pred describer-entry-pred)
  (handler describer-entry-handler))

(define %describer-lock (make-mutex))
(define %describer-seq-box (make-atomic-box 0))
(define %describer-entries-box (make-atomic-box '()))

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
  (with-mutex %describer-lock
    (let* ((seq (+ (atomic-box-ref %describer-seq-box) 1))
           (cur (atomic-box-ref %describer-entries-box))
           (filtered (filter (lambda (e) (not (eq? (describer-entry-name e) name))) cur))
           (entry (%make-describer-entry name priority seq pred handler)))
      (atomic-box-set! %describer-seq-box seq)
      (atomic-box-set! %describer-entries-box
                       (inspect-sort-describers (cons entry filtered)))))
  name)

(define (unregister-describer! name)
  (unless (symbol? name)
    (raise-assertion-error 'unregister-describer!
                           (format #f "name must be a symbol, got ~s" name)))
  (with-mutex %describer-lock
    (let* ((cur (atomic-box-ref %describer-entries-box))
           (before (length cur))
           (after (filter (lambda (e) (not (eq? (describer-entry-name e) name))) cur)))
      (atomic-box-set! %describer-entries-box after)
      (< (length after) before))))

(define (registered-describers)
  (map describer-entry-name (atomic-box-ref %describer-entries-box)))

(define (inspect-lookup-describer-entry val)
  (let loop ((rest (atomic-box-ref %describer-entries-box)))
    (if (null? rest)
        #f
        (let ((e (car rest)))
          (if (false-if-exception ((describer-entry-pred e) val))
              e
              (loop (cdr rest)))))))

(define (inspect-try-custom-describers img val ref)
  (let loop ((rest (atomic-box-ref %describer-entries-box)))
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
         (doc (false-if-exception (procedure-documentation proc)))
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
         (doc (and (procedure? tf)
                   (false-if-exception (procedure-documentation tf))))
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
         (rel (and (inspect-mod-name-list? mname)
                   (inspect-mod-name->rel-path mname)))
         (resolved (and rel (inspect-resolve-module-source-path rel)))
         (loc (and rel (make-source-loc rel #:resolved-path resolved)))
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
   ((inspect-mod-name-list? mod-or-name)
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
  (let* ((total (hash-count (const #t) ht))
         (cap (inspect-slot-cap img %inspect-max-collection-slots))
         (pairs '())
         (n 0))
    (hash-for-each
     (lambda (k v)
       (when (< n cap)
         (set! pairs (cons (cons (inspect-safe-repr k 80) (image-register-object! img v)) pairs))
         (set! n (+ n 1))))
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
          (when (inspect-mod-name-list? mname)
            (set! acc (cons mname acc))))
        (hash-for-each (lambda (_k sub) (walk sub)) (module-submodules mod))))
    (when root (walk root))
    (sort acc (lambda (a b)
                (string<? (format #f "~s" a) (format #f "~s" b))))))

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

(define (describe img val)
  (inspect-assert-image 'describe img)
  (let* ((ref (inspect-register-maybe img val))
         (custom-desc (inspect-try-custom-describers img val ref)))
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
                         (inspect-truncate-string msg 512)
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
      (make-description 'unspecified "#<unspecified>"))
     (else
      (make-description
       (object-ref-type ref)
       (format #f "~a: ~a" (object-ref-type ref) (object-ref-repr ref))
       #:object-ref ref)))))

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
  (unless (inspect-exact-pos? obj-id)
    (raise-assertion-error
     'describe-object
     (format #f "object id must be a positive exact integer, got ~s" obj-id)))
  (result-map (lambda (val) (describe img val))
              (image-object-ref img obj-id)))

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
     ((inspect-exact-nonneg? key)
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

(define (inspect-direct-slot-value who val key)
  ;; Direct O(1)/streaming slot resolution for built-in containers so drill-down
  ;; never self-evicts slots when live-image object-limit is small.
  ;; Returns #f to fall back to (describe img val) when a custom describer applies.
  (let ((entry (inspect-lookup-describer-entry val)))
    (cond
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:ok))
      (if (or (equal? key 0) (inspect-slot-label-matches? 'value key))
          (ok (ok-value val))
          (err (make-kernel-error who
                                  (if (inspect-exact-nonneg? key) GM_EINVAL GM_ENOENT)
                                  (format #f "slot ~s not found" key)))))
     ((and entry (eq? (describer-entry-name entry) 'guixmacs:err))
      (if (or (equal? key 0) (inspect-slot-label-matches? 'error key))
          (ok (err-error val))
          (err (make-kernel-error who
                                  (if (inspect-exact-nonneg? key) GM_EINVAL GM_ENOENT)
                                  (format #f "slot ~s not found" key)))))
     (entry #f)
     ((pair? val)
      (cond
       ((inspect-exact-nonneg? key)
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
      (if (inspect-exact-nonneg? key)
          (if (< key (vector-length val))
              (ok (vector-ref val key))
              (err (make-kernel-error who GM_EINVAL
                                      (format #f "slot index ~a out of range [0, ~a)"
                                              key (vector-length val)))))
          (err (make-kernel-error who GM_ENOENT (format #f "slot ~s not found" key)))))
     ((bytevector? val)
      (if (inspect-exact-nonneg? key)
          (if (< key (bytevector-length val))
              (ok (bytevector-u8-ref val key))
              (err (make-kernel-error who GM_EINVAL
                                      (format #f "slot index ~a out of range [0, ~a)"
                                              key (bytevector-length val)))))
          (err (make-kernel-error who GM_ENOENT (format #f "slot ~s not found" key)))))
     ((atomic-box? val)
      (if (or (equal? key 0) (inspect-slot-label-matches? 'value key))
          (ok (atomic-box-ref val))
          (err (make-kernel-error who
                                  (if (inspect-exact-nonneg? key) GM_EINVAL GM_ENOENT)
                                  (format #f "slot ~s not found" key)))))
     ((and (record? val)
           (not (record-type? val))
           (not (false-if-exception (exception? val))))
      (let* ((rtd (record-type-descriptor val))
             (fields (or (false-if-exception (record-type-fields rtd)) '()))
             (fname (cond
                     ((inspect-exact-nonneg? key)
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
                                    (if (inspect-exact-nonneg? key) GM_EINVAL GM_ENOENT)
                                    (format #f "slot ~s not found" key))))))
     (else #f))))

(define (inspect-step-value who img val key)
  (let ((direct (inspect-direct-slot-value who val key)))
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
  (unless (inspect-exact-pos? obj-id)
    (raise-assertion-error
     'inspect-slot
     (format #f "object id must be a positive exact integer, got ~s" obj-id)))
  (unless (or (symbol? key) (string? key) (inspect-exact-nonneg? key))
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
  (unless (inspect-exact-pos? obj-id)
    (raise-assertion-error
     'inspect-path
     (format #f "object id must be a positive exact integer, got ~s" obj-id)))
  (unless (list? keys)
    (raise-assertion-error
     'inspect-path
     (format #f "keys must be a proper list, got ~s" keys)))
  (for-each
   (lambda (k)
     (unless (or (symbol? k) (string? k) (inspect-exact-nonneg? k))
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
      (and (inspect-mod-name-list? mname)
           (let* ((rel (inspect-mod-name->rel-path mname))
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
   ((inspect-exact-pos? target)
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
   ((inspect-mod-name-list? target)
    (let ((rel (inspect-mod-name->rel-path target)))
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
        (when (inspect-mod-name-list? (module-name mod))
          (set! mods (cons mod mods)))
        (hash-for-each (lambda (_k sub) (walk sub)) (module-submodules mod))))
    (when root (walk root))
    mods))

(define (inspect-apropos-rank pattern sym-str doc-str include-docs?)
  (cond
   ((inspect-string-ci=? sym-str pattern) 0)
   ((inspect-string-prefix-ci? pattern sym-str) 1)
   ((inspect-string-contains-ci? sym-str pattern) 2)
   ((and include-docs? (string? doc-str) (inspect-string-contains-ci? doc-str pattern)) 3)
   (else #f)))

(define (inspect-take-up-to n xs)
  (let loop ((rest xs) (k 0) (acc '()))
    (if (or (null? rest) (>= k n))
        (reverse acc)
        (loop (cdr rest) (+ k 1) (cons (car rest) acc)))))

(define (inspect-value-doc val)
  (cond
   ((procedure? val)
    (false-if-exception (procedure-documentation val)))
   ((macro? val)
    (let ((tf (false-if-exception (macro-transformer val))))
      (and (procedure? tf)
           (false-if-exception (procedure-documentation tf)))))
   (else #f)))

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
  (unless (inspect-exact-nonneg? limit)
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
  (unless (inspect-exact-nonneg? max-slots)
    (raise-assertion-error
     'format-description
     (format #f "max-slots must be a non-negative exact integer, got ~s" max-slots)))
  (let ((p (open-output-string)))
    (let ((ref (description-object-ref desc)))
      (format p "~a" (description-summary desc))
      (when (and ref (object-ref-id ref))
        (format p "  [$~a]" (object-ref-id ref)))
      (newline p))
    (when (description-module-name desc)
      (format p "  module:    ~s~%" (description-module-name desc)))
    (when (description-source desc)
      (format p "  source:    ~a~%" (format-source-loc (description-source desc))))
    (when (description-signature desc)
      (format p "  signature: ~s~%" (description-signature desc)))
    (when (description-doc desc)
      (format p "  doc:~%    ~a~%" (description-doc desc)))
    (let ((slots (description-slots desc)))
      (unless (null? slots)
        (let ((shown (inspect-take-up-to max-slots slots)))
          (format p "  slots (~a):~%" (length slots))
          (let loop ((rest shown) (idx 0))
            (unless (null? rest)
              (let* ((pair (car rest))
                     (lbl (car pair))
                     (sref (cdr pair))
                     (sid (object-ref-id sref)))
                (format p "    [~a] ~a = ~a~a~%"
                        idx
                        lbl
                        (object-ref-repr sref)
                        (if sid (format #f "  [$~a]" sid) "")))
              (loop (cdr rest) (+ idx 1))))
          (when (> (length slots) max-slots)
            (format p "    ... (~a more slots)~%" (- (length slots) max-slots))))))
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
         (format p " — ~a" (apropos-hit-doc-line h)))
       (newline p))
     hits)
    (let ((s (get-output-string p)))
      (close-port p)
      s)))
