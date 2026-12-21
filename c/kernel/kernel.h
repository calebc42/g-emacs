/* guixmacs --- Non-reentrant C11 leaf microkernel shared header
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * Hard invariants for c/kernel/:
 *   1. Zero C-to-Scheme upcalls (no scm_call_*, scm_apply*, scm_eval*, scm_with_guile).
 *   2. Zero blocking syscalls on Guile mutator threads (strictly O_NONBLOCK / timeout=0;
 *      short waits in pty-spawn err_pipe and pool-destroy pthread_join use scm_without_guile).
 *   3. Zero SCM values stored in C malloc structs.
 */

#ifndef GUIXMACS_KERNEL_H
#define GUIXMACS_KERNEL_H

#include <errno.h>
#include <libguile.h>
#include <stddef.h>
#include <stdint.h>

#define GM_API __attribute__ ((visibility ("default")))
#define GM_KERNEL_ABI_VERSION 1

#ifndef GUIXMACS_WHIPPET
#define GUIXMACS_WHIPPET 0
#endif

#ifndef GUIXMACS_VERSION
#define GUIXMACS_VERSION "0.1.0-m0"
#endif

/* ISO C11 -Wpedantic-clean adapter from typed C function pointer to scm_t_subr. */
typedef void (*gm_fn_t) (void);

static inline scm_t_subr
gm_subr (gm_fn_t fn)
{
  union
  {
    gm_fn_t f;
    scm_t_subr p;
  } u;
  u.f = fn;
  return u.p;
}

#define GM_DEF_GSUBR(name, req, opt, rst, fn) \
  scm_c_define_gsubr ((name), (req), (opt), (rst), gm_subr ((gm_fn_t) (fn)))

/* ISO C11 -Wpedantic-clean EINTR retry wrapper for restartable syscalls.
 * `res` must be a signed scalar lvalue without side effects.
 * NEVER wrap close(2): on Linux, close() always releases the FD even on EINTR,
 * so retrying close() in a multithreaded process causes FD-reuse races.
 */
#define GM_RETRY_EINTR(res, expr) \
  do                              \
    {                             \
      (res) = (expr);             \
    }                             \
  while ((res) < 0 && errno == EINTR)

int gm_set_nonblock_cloexec (int fd);

void gm_bytevector_slice_bounds (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                                 size_t *out_start, size_t *out_len,
                                 const char *func_name);
void gm_bytevector_slice (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                          uint8_t **out_ptr, size_t *out_len,
                          const char *func_name);

typedef enum
{
  GM_UTF8_OK = 0,
  GM_UTF8_INCOMPLETE = 1,
  GM_UTF8_INVALID = 2
} gm_utf8_status_t;

gm_utf8_status_t gm_utf8_next_step (const uint8_t *s, size_t rem, size_t *out_len);
size_t gm_utf8_trailing_incomplete_len (const uint8_t *s, size_t len);
SCM gm_utf8_to_scm_lossy (const char *s, size_t len);
char *gm_scm_to_c_bytes (SCM obj, const char *func_name, int arg_pos);
char *gm_scm_string_to_c_nulfree (SCM obj, const char *func_name, int arg_pos);

void gm_init_utf8 (void);
void gm_init_fds (void);
void gm_init_pty (void);
void gm_init_pool (void);

GM_API void gm_kernel_set_raw_argv (int argc, char *const *argv);
GM_API int gm_signal_watchdog_start (void);
GM_API void scm_init_guixmacs_kernel (void);

#endif /* GUIXMACS_KERNEL_H */
