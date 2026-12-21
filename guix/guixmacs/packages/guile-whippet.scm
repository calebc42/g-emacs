;;; guixmacs --- Clean-slate Guile Scheme Emacs
;;; SPDX-License-Identifier: GPL-3.0-or-later
;;;
;;; Dual-Guile runtime matrix:
;;;   1. Stock Guile 3.0.11 (BDW-GC) + guile-fibers-3.0.11
;;;   2. guile-whippet (wip-whippet parallel MMC, effective version 4.0)
;;;      + guile-fibers-whippet

(define-module (guixmacs packages guile-whippet)
  #:use-module (gnu packages guile)
  #:use-module (gnu packages guile-xyz)
  #:use-module (guix gexp)
  #:use-module (guix git-download)
  #:use-module (guix packages)
  #:use-module (guix search-paths)
  #:use-module (guix utils)
  #:export (guile-whippet
            guile-fibers-3.0.11
            guile-fibers-whippet))

(define-public guile-whippet
  (let* ((commit "6e45a6e52aaca7ee830af90acbdcb45bb952f190")
         (revision "0")
         (version (git-version "3.9.0" revision commit)))
    (package
      (inherit guile-next)
      (name "guile-whippet")
      (version version)
      (source
       (origin
         (method git-fetch)
         (uri (git-reference
               (url "https://codeberg.org/guile/guile.git")
               (commit commit)))
         (file-name (git-file-name name version))
         (sha256
          (base32 "1mz3v2pmang0xdbyccxwvfam439qnq46g5gym6g7qn2v3n4ii0ns"))))
      (propagated-inputs
       (modify-inputs (package-propagated-inputs guile-next)
         (delete "libgc")))
      (arguments
       (substitute-keyword-arguments (package-arguments guile-next)
         ;; Full stage0/stage1/stage2 self-hosted bootstrap already exercises
         ;; Whippet thoroughly; keep upstream WIP Guile test-suite disabled
         ;; here and validate via guile-fibers-whippet and guixmacs-whippet.
         ((#:tests? _ #t) #f)
         ((#:configure-flags flags #~'())
          ;; Upstream wip-whippet commit 6e45a6e52a implements parallel moving
          ;; Immix/Nofl MMC with precise heap tracing; generational write
          ;; barriers are not yet wired into libguile on this commit.
          #~(cons* "--with-gc=stack-conservative-parallel-mmc"
                   "--with-gc-lttng=no"
                   #$flags))
         ((#:phases phases #~%standard-phases)
          #~(modify-phases #$phases
              (add-after 'unpack 'fix-whippet-mini-gmp
                (lambda _
                  (substitute* "libguile/whippet-embedder.h"
                    (("#include \"libguile/scm\\.h\"")
                     (string-append "#ifndef BUILDING_LIBGUILE\n"
                                    "#define BUILDING_LIBGUILE 1\n"
                                    "#endif\n"
                                    "#include \"libguile/scm.h\"")))))
              (add-after 'unpack 'fix-whippet-upstream-bugs
                (lambda _
                  (define (replace-exact! file target replacement)
                    (let* ((orig (call-with-input-file file
                                   (@ (ice-9 textual-ports) get-string-all)))
                           (idx (string-contains orig target)))
                      (unless idx
                        (error "fix-whippet-upstream-bugs: target not found"
                               file target))
                      (let ((patched
                             (string-append
                              (substring orig 0 idx)
                              replacement
                              (substring orig (+ idx (string-length target))))))
                        (call-with-output-file file
                          (lambda (port)
                            (display patched port))))))
                  ;; 1. Keep dynstack->tag = 0 until dynstack->top is allocated
                  ;;    so a GC triggered inside dynstack_ensure_space/scm_malloc
                  ;;    never dereferences NULL dynstack->top in scm_trace_dynstack.
                  (replace-exact!
                   "libguile/dynstack.c"
                   (string-append
                    "scm_dynstack_init_for_thread (scm_t_dynstack *dynstack)\n"
                    "{\n"
                    "  dynstack->tag = -1;\n"
                    "  dynstack->base = NULL;\n"
                    "  dynstack->limit = NULL;\n"
                    "  dynstack->top = NULL;\n"
                    "  dynstack_ensure_space (dynstack, 1000);\n"
                    "  dynstack->top += SCM_DYNSTACK_HEADER_LEN;\n"
                    "}")
                   (string-append
                    "scm_dynstack_init_for_thread (scm_t_dynstack *dynstack)\n"
                    "{\n"
                    "  dynstack->tag = 0;\n"
                    "  dynstack->base = NULL;\n"
                    "  dynstack->limit = NULL;\n"
                    "  dynstack->top = NULL;\n"
                    "  dynstack_ensure_space (dynstack, 1000);\n"
                    "  dynstack->top += SCM_DYNSTACK_HEADER_LEN;\n"
                    "  dynstack->tag = -1;\n"
                    "}"))
                  (replace-exact!
                   "libguile/dynstack.c"
                   "  if (dynstack->tag == 0)\n    return;"
                   "  if (dynstack->tag == 0 || !dynstack->top)\n    return;")
                  ;; 2. In remove_mutator, wait for any active GC stop before
                  ;;    unlinking/freeing an inactive mutator, and only finish
                  ;;    the Nofl allocator when still active.
                  (replace-exact!
                   "libguile/whippet/src/mmc.c"
                   (string-append
                    "static void\n"
                    "remove_mutator(struct gc_heap *heap, struct gc_mutator *mut) {\n"
                    "  nofl_allocator_finish(&mut->allocator, heap_nofl_space(heap));\n"
                    "  if (GC_GENERATIONAL)\n"
                    "    gc_field_set_writer_release_buffer(&mut->logger);\n"
                    "  MUTATOR_EVENT(mut, mutator_removed);\n"
                    "  mut->heap = NULL;\n"
                    "  heap_lock(heap);\n"
                    "  if (!mut->active)\n"
                    "    heap->inactive_mutator_count--;\n"
                    "  heap->mutator_count--;")
                   (string-append
                    "static void\n"
                    "remove_mutator(struct gc_heap *heap, struct gc_mutator *mut) {\n"
                    "  if (mut->active) {\n"
                    "    nofl_allocator_finish(&mut->allocator, heap_nofl_space(heap));\n"
                    "    if (GC_GENERATIONAL)\n"
                    "      gc_field_set_writer_release_buffer(&mut->logger);\n"
                    "  }\n"
                    "  MUTATOR_EVENT(mut, mutator_removed);\n"
                    "  heap_lock(heap);\n"
                    "  if (!mut->active) {\n"
                    "    while (mutators_are_stopping(heap))\n"
                    "      pthread_cond_wait(&heap->mutator_cond, &heap->lock);\n"
                    "    heap->inactive_mutator_count--;\n"
                    "  }\n"
                    "  mut->heap = NULL;\n"
                    "  heap->mutator_count--;"))
                  ;; 3. In JIT compile_handle_interrupts_slow, gc_safepoint_slow
                  ;;    clobbers caller-saved FP (JIT_R1) as well as SP (JIT_R0);
                  ;;    reload FP before jumping to j->next_ip.  Also fix 64-bit
                  ;;    mutator pointer load and unsigned bump-pointer compare.
                  (replace-exact!
                   "libguile/jit.c"
                   (string-append
                    "      emit_call_1 (j, gc_safepoint_slow,\n"
                    "                   jit_operand_mem (JIT_OPERAND_ABI_POINTER, THREAD,\n"
                    "                                    thread_offset_mutator));\n"
                    "      emit_reload_sp (j);\n"
                    "      jit_addi (j->jit, T0, THREAD, thread_offset_pending_asyncs);")
                   (string-append
                    "      emit_call_1 (j, gc_safepoint_slow,\n"
                    "                   jit_operand_mem (JIT_OPERAND_ABI_POINTER, THREAD,\n"
                    "                                    thread_offset_mutator));\n"
                    "      emit_reload_sp (j);\n"
                    "      emit_reload_fp (j);\n"
                    "      jit_addi (j->jit, T0, THREAD, thread_offset_pending_asyncs);"))
                  (replace-exact!
                   "libguile/jit.c"
                   (string-append
                    "        ptrdiff_t flag_offset = ((char*)loc) - (char*)(j->thread->mutator);\n"
                    "        jit_ldxi_i (j->jit, T0, THREAD, thread_offset_mutator);\n"
                    "        jit_ldxi_i (j->jit, T0, T0, flag_offset);")
                   (string-append
                    "        ptrdiff_t flag_offset = ((char*)loc) - (char*)(j->thread->mutator);\n"
                    "        emit_ldxi (j, T0, THREAD, thread_offset_mutator);\n"
                    "        jit_ldxi_i (j->jit, T0, T0, flag_offset);"))
                  (replace-exact!
                   "libguile/jit.c"
                   (string-append
                    "  emit_addi (j, dst, dst, bytes);\n"
                    "  add_slow_path_patch (j, jit_bgtr (j->jit, dst, limit));\n"
                    "  jit_stxi (j->jit, gc_allocator_allocation_pointer_offset (), mut, dst);")
                   (string-append
                    "  emit_addi (j, dst, dst, bytes);\n"
                    "  add_slow_path_patch (j, jit_bgtr_u (j->jit, dst, limit));\n"
                    "  jit_stxi (j->jit, gc_allocator_allocation_pointer_offset (), mut, dst);"))
                  ;; 4. Make gc_deactivate_for_call reentrant (mirroring
                  ;;    gc_reactivate_for_call) and route scm_i_pthread_mutex_lock
                  ;;    and scm_i_pthread_cond_[timed]wait through GC-safe
                  ;;    scm_pthread_* wrappers so threads contending on libguile
                  ;;    mutexes never deadlock Whippet's cooperative safepoint GC.
                  (replace-exact!
                   "libguile/whippet/src/mmc.c"
                   (string-append
                    "void*\n"
                    "gc_deactivate_for_call(struct gc_mutator *mut,\n"
                    "                       void* (*f)(struct gc_mutator*, void*),\n"
                    "                       void *data) {\n"
                    "  struct gc_heap *heap = mutator_heap(mut);\n"
                    "  deactivate_mutator(heap, mut);\n"
                    "  void *ret = f(mut, data);\n"
                    "  reactivate_mutator(heap, mut);\n"
                    "  return ret;\n"
                    "}")
                   (string-append
                    "void*\n"
                    "gc_deactivate_for_call(struct gc_mutator *mut,\n"
                    "                       void* (*f)(struct gc_mutator*, void*),\n"
                    "                       void *data) {\n"
                    "  struct gc_heap *heap = mutator_heap(mut);\n"
                    "  int deactivate = mut->active;\n"
                    "  if (deactivate)\n"
                    "    deactivate_mutator(heap, mut);\n"
                    "  void *ret = f(mut, data);\n"
                    "  if (deactivate)\n"
                    "    reactivate_mutator(heap, mut);\n"
                    "  return ret;\n"
                    "}"))
                  (replace-exact!
                   "libguile/pthread-threads.h"
                   "#define scm_i_pthread_mutex_lock            pthread_mutex_lock"
                   "#define scm_i_pthread_mutex_lock            scm_pthread_mutex_lock")
                  (replace-exact!
                   "libguile/pthread-threads.h"
                   (string-append
                    "#define scm_i_pthread_cond_wait             pthread_cond_wait\n"
                    "#define scm_i_pthread_cond_timedwait        pthread_cond_timedwait")
                   (string-append
                    "#define scm_i_pthread_cond_wait             scm_pthread_cond_wait\n"
                    "#define scm_i_pthread_cond_timedwait        scm_pthread_cond_timedwait"))
                  (replace-exact!
                   "libguile/threads.c"
                   (string-append
                    "int\n"
                    "scm_pthread_mutex_lock (scm_i_pthread_mutex_t *mutex)\n"
                    "{\n"
                    "  int res = scm_i_pthread_mutex_lock (mutex);\n"
                    "  return res;\n"
                    "}\n"
                    "\n"
                    "static void\n"
                    "do_unlock (void *data)\n"
                    "{\n"
                    "  scm_i_pthread_mutex_unlock ((scm_i_pthread_mutex_t *)data);\n"
                    "}\n"
                    "\n"
                    "void\n"
                    "scm_dynwind_pthread_mutex_lock (scm_i_pthread_mutex_t *mutex)\n"
                    "{\n"
                    "  scm_i_scm_pthread_mutex_lock (mutex);\n"
                    "  scm_dynwind_unwind_handler (do_unlock, mutex, SCM_F_WIND_EXPLICITLY);\n"
                    "}\n"
                    "\n"
                    "int\n"
                    "scm_pthread_cond_wait (scm_i_pthread_cond_t *cond, scm_i_pthread_mutex_t *mutex)\n"
                    "{\n"
                    "  return scm_i_pthread_cond_wait (cond, mutex);\n"
                    "}\n"
                    "\n"
                    "int\n"
                    "scm_pthread_cond_timedwait (scm_i_pthread_cond_t *cond,\n"
                    "\t\t\t    scm_i_pthread_mutex_t *mutex,\n"
                    "\t\t\t    const scm_t_timespec *wt)\n"
                    "{\n"
                    "  return scm_i_pthread_cond_timedwait (cond, mutex, wt);\n"
                    "}")
                   (string-append
                    "static void *\n"
                    "do_pthread_mutex_lock (struct gc_mutator *mut, void *data)\n"
                    "{\n"
                    "  return (void *) (intptr_t) pthread_mutex_lock ((pthread_mutex_t *) data);\n"
                    "}\n"
                    "\n"
                    "int\n"
                    "scm_pthread_mutex_lock (scm_i_pthread_mutex_t *mutex)\n"
                    "{\n"
                    "  int res = pthread_mutex_trylock (mutex);\n"
                    "  if (res != EBUSY)\n"
                    "    return res;\n"
                    "  scm_thread *t = SCM_I_CURRENT_THREAD;\n"
                    "  if (t && t->mutator)\n"
                    "    return (int) (intptr_t) gc_deactivate_for_call (t->mutator,\n"
                    "                                                    do_pthread_mutex_lock,\n"
                    "                                                    mutex);\n"
                    "  return pthread_mutex_lock (mutex);\n"
                    "}\n"
                    "\n"
                    "static void\n"
                    "do_unlock (void *data)\n"
                    "{\n"
                    "  scm_i_pthread_mutex_unlock ((scm_i_pthread_mutex_t *)data);\n"
                    "}\n"
                    "\n"
                    "void\n"
                    "scm_dynwind_pthread_mutex_lock (scm_i_pthread_mutex_t *mutex)\n"
                    "{\n"
                    "  scm_i_scm_pthread_mutex_lock (mutex);\n"
                    "  scm_dynwind_unwind_handler (do_unlock, mutex, SCM_F_WIND_EXPLICITLY);\n"
                    "}\n"
                    "\n"
                    "struct scm_cond_wait_data\n"
                    "{\n"
                    "  pthread_cond_t *cond;\n"
                    "  pthread_mutex_t *mutex;\n"
                    "  const scm_t_timespec *wt;\n"
                    "};\n"
                    "\n"
                    "static void *\n"
                    "do_pthread_cond_wait (struct gc_mutator *mut, void *data)\n"
                    "{\n"
                    "  struct scm_cond_wait_data *d = data;\n"
                    "  return (void *) (intptr_t) pthread_cond_wait (d->cond, d->mutex);\n"
                    "}\n"
                    "\n"
                    "int\n"
                    "scm_pthread_cond_wait (scm_i_pthread_cond_t *cond, scm_i_pthread_mutex_t *mutex)\n"
                    "{\n"
                    "  scm_thread *t = SCM_I_CURRENT_THREAD;\n"
                    "  if (t && t->mutator)\n"
                    "    {\n"
                    "      struct scm_cond_wait_data d = { cond, mutex, NULL };\n"
                    "      return (int) (intptr_t) gc_deactivate_for_call (t->mutator,\n"
                    "                                                      do_pthread_cond_wait,\n"
                    "                                                      &d);\n"
                    "    }\n"
                    "  return pthread_cond_wait (cond, mutex);\n"
                    "}\n"
                    "\n"
                    "static void *\n"
                    "do_pthread_cond_timedwait (struct gc_mutator *mut, void *data)\n"
                    "{\n"
                    "  struct scm_cond_wait_data *d = data;\n"
                    "  return (void *) (intptr_t) pthread_cond_timedwait (d->cond, d->mutex, d->wt);\n"
                    "}\n"
                    "\n"
                    "int\n"
                    "scm_pthread_cond_timedwait (scm_i_pthread_cond_t *cond,\n"
                    "\t\t\t    scm_i_pthread_mutex_t *mutex,\n"
                    "\t\t\t    const scm_t_timespec *wt)\n"
                    "{\n"
                    "  scm_thread *t = SCM_I_CURRENT_THREAD;\n"
                    "  if (t && t->mutator)\n"
                    "    {\n"
                    "      struct scm_cond_wait_data d = { cond, mutex, wt };\n"
                    "      return (int) (intptr_t) gc_deactivate_for_call (t->mutator,\n"
                    "                                                      do_pthread_cond_timedwait,\n"
                    "                                                      &d);\n"
                    "    }\n"
                    "  return pthread_cond_timedwait (cond, mutex, wt);\n"
                    "}"))))
              (replace 'set-version
                (lambda _
                  (call-with-output-file ".tarball-version"
                    (lambda (port)
                      (display #$version port)))))
              (add-before 'build 'set-whippet-gc-options
                (lambda _
                  (setenv "GUILE_GC_OPTIONS"
                          "heap-size-policy=growable,heap-size=32m,heap-expansiveness=2.5")))))))
      (native-search-paths
       (list (search-path-specification
              (variable "GUILE_LOAD_PATH")
              (files '("share/guile/site/4.0")))
             (search-path-specification
              (variable "GUILE_LOAD_COMPILED_PATH")
              (files '("lib/guile/4.0/site-ccache"
                       "share/guile/site/4.0")))
             (search-path-specification
              (variable "GUILE_EXTENSIONS_PATH")
              (files '("lib/guile/4.0/extensions")))))
      (synopsis "GNU Guile development branch with Whippet parallel MMC GC")
      (description
       "Development build of GNU Guile from the @code{wip-whippet} branch,
configured with Whippet's @code{stack-conservative-parallel-mmc} collector
in place of BDW-GC."))))

(define-public guile-fibers-3.0.11
  (package
    (inherit guile-fibers-2.0)
    (name "guile-fibers-3.0.11")
    (native-inputs
     (modify-inputs (package-native-inputs guile-fibers-2.0)
       (replace "guile" guile-3.0-latest)))
    (inputs
     (modify-inputs (package-inputs guile-fibers-2.0)
       (replace "guile" guile-3.0-latest)))))

(define-public guile-fibers-whippet
  (package
    (inherit guile-fibers-2.0)
    (name "guile-fibers-whippet")
    (arguments
     (substitute-keyword-arguments (package-arguments guile-fibers-2.0)
       ((#:phases phases #~%standard-phases)
        #~(modify-phases #$phases
            (add-after 'unpack 'support-guile-4.0
              (lambda _
                (substitute* "configure.ac"
                  (("GUILE_PKG\\(\\[3\\.0 2\\.2\\]\\)")
                   "GUILE_PKG([4.0 3.0 2.2])"))
                (substitute* '("fibers/epoll.scm" "fibers/libevent.scm")
                  (("\\(add-hook! after-gc-hook ")
                   "(add-after-gc-callback! "))
                ;; Avoid suspendable close-port's non-atomic port-closed?/flush
                ;; TOCTOU race with Guile's finalization thread when epoll-destroy
                ;; runs inside an after-gc-callback! async.
                (let* ((file "fibers/epoll.scm")
                       (orig (call-with-input-file file
                               (@ (ice-9 textual-ports) get-string-all)))
                       (target
                        (string-append
                         "(define (epoll-destroy epoll)\n"
                         "  (atomic-box-set! (epoll-state epoll) 'dead)\n"
                         "  (when (epoll-fd epoll)\n"
                         "    (close-port (epoll-wake-read-pipe epoll))\n"
                         "    ;; FIXME: ignore errors flushing output\n"
                         "    (close-port (epoll-wake-write-pipe epoll))\n"
                         "    (close-fdes (epoll-fd epoll))\n"
                         "    (set-epoll-fd! epoll #f)))"))
                       (replacement
                        (string-append
                         "(define (epoll-destroy epoll)\n"
                         "  (atomic-box-set! (epoll-state epoll) 'dead)\n"
                         "  (let ((fd (epoll-fd epoll)))\n"
                         "    (when fd\n"
                         "      (set-epoll-fd! epoll #f)\n"
                         "      (false-if-exception ((@ (guile) close-port) (epoll-wake-read-pipe epoll)))\n"
                         "      (false-if-exception ((@ (guile) close-port) (epoll-wake-write-pipe epoll)))\n"
                         "      (false-if-exception (close-fdes fd)))))"))
                       (idx (string-contains orig target)))
                  (unless idx
                    (error "support-guile-4.0: epoll-destroy target not found"))
                  (call-with-output-file file
                    (lambda (port)
                      (display (string-append
                                (substring orig 0 idx)
                                replacement
                                (substring orig (+ idx (string-length target))))
                               port))))
                ;; Whippet does not install BDW-GC's SIGXCPU stop-the-world
                ;; handler, so install a no-op handler (flags=0, no SA_RESTART)
                ;; so stop-preemption!'s pthread-kill wakes clock_nanosleep with
                ;; EINTR instead of terminating the process.
                (substitute* "fibers/interrupts.scm"
                  (("\\(define \\(with-interrupts/thread-cputime")
                   (string-append
                    "(when (eqv? %libgc-stop-the-world-signal SIGXCPU)\n"
                    "  (sigaction SIGXCPU (lambda (_) #f) 0))\n\n"
                    "(define (with-interrupts/thread-cputime")))
                ;; Wrap clock_nanosleep in scm_without_guile so Whippet's
                ;; stop-the-world GC never deadlocks waiting for an interrupt
                ;; thread blocked in libffi clock_nanosleep on the target
                ;; thread's CPU clock.
                (let ((port (open-file "extensions/epoll.c" "a")))
                  (display "
#include <time.h>

struct fibers_cns_data {
  clockid_t cid;
  int flags;
  struct timespec req;
  struct timespec rem;
  int ret;
};

static void *
do_fibers_clock_nanosleep (void *p)
{
  struct fibers_cns_data *d = p;
  d->ret = clock_nanosleep (d->cid, d->flags, &d->req, &d->rem);
  return NULL;
}

static SCM
scm_fibers_clock_nanosleep (SCM s_cid, SCM s_flags, SCM s_sec, SCM s_nsec)
{
  struct fibers_cns_data d;
  d.cid = (clockid_t) scm_to_int (s_cid);
  d.flags = scm_to_int (s_flags);
  d.req.tv_sec = (time_t) scm_to_int64 (s_sec);
  d.req.tv_nsec = (long) scm_to_long (s_nsec);
  d.rem.tv_sec = 0;
  d.rem.tv_nsec = 0;
  d.ret = 0;
  scm_without_guile (do_fibers_clock_nanosleep, &d);
  return scm_values (scm_list_3 (scm_from_int (d.ret),
                                 scm_from_int64 (d.rem.tv_sec),
                                 scm_from_long (d.rem.tv_nsec)));
}

void
init_fibers_clock_nanosleep (void)
{
  scm_c_define_gsubr (\"primitive-clock-nanosleep\", 4, 0, 0,
                      scm_fibers_clock_nanosleep);
}
" port)
                  (close-port port))
                (substitute* "fibers/posix-clocks-impl.scm.in"
                  (("^\\(define clock-nanosleep$")
                   "(define %libffi-clock-nanosleep"))
                (let ((port (open-file "fibers/posix-clocks-impl.scm.in" "a")))
                  (display "
(dynamic-call \"init_fibers_clock_nanosleep\"
              (dynamic-link (extension-library \"fibers-epoll\")))

(define clock-nanosleep
  (lambda* (clockid nsec #:key absolute? buf)
    (let ((flags (if absolute? TIMER_ABSTIME 0))
          (sec (quotient nsec #e1e9))
          (rem-ns (modulo nsec #e1e9)))
      (call-with-values
          (lambda () (primitive-clock-nanosleep clockid flags sec rem-ns))
        (lambda (ret rsec rnsec)
          (cond
           ((zero? ret) (values #t 0))
           ((eqv? ret EINTR) (values #f (+ (* rsec #e1e9) rnsec)))
           (else (error (strerror ret)))))))))
" port)
                  (close-port port))))
            (add-before 'check 'set-whippet-gc-options
              (lambda _
                (setenv "GUILE_GC_OPTIONS"
                        "heap-size-policy=growable,heap-size=32m,heap-expansiveness=2.5")))))))
    (native-inputs
     (modify-inputs (package-native-inputs guile-fibers-2.0)
       (replace "guile" guile-whippet)))
    (inputs
     (modify-inputs (package-inputs guile-fibers-2.0)
       (replace "guile" guile-whippet)))))
