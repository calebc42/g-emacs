/* guixmacs --- Non-reentrant C11 leaf microkernel shared header
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * Hard invariants for c/kernel/:
 *   1. Zero C-to-Scheme upcalls (no scm_call_*, scm_apply*, scm_eval*, scm_with_guile).
 *   2. Zero blocking syscalls on Guile mutator threads (strictly O_NONBLOCK / timeout=0;
 *      short waits in pty-spawn err_pipe and pool-destroy pthread_join use scm_without_guile).
 *   3. Zero SCM values stored in C malloc structs.
 *
 * M1+ Tree-sitter memory-safety guardrails (F-14):
 *   - INV-TS1: Pin every dlopen() grammar DSO for process lifetime (or refcount-pin
 *              every live TSParser/TSTree/TSQuery to its grammar handle) so TSLanguage*
 *              pointers never dangle across dlclose().
 *   - INV-TS2: Every Scheme wrapper for TSNode or TSTreeCursor MUST retain a strong
 *              reference to its parent <ts-tree> foreign object (never expose raw
 *              TSNode pointers decoupled from TSTree lifetime).
 *   - INV-TS3: Feed buffer chunks to ts_parser_parse() via a pure-C TSInput iterator
 *              over immutable C snapshots (zero Scheme callbacks per INV-C1).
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
#define GUIXMACS_VERSION "0.1.0-m1"
#endif

/* ISO C11 -Wpedantic-clean adapter from typed C function pointer to scm_t_subr. */
typedef void (*gm_fn_t) (void);

_Static_assert (sizeof (gm_fn_t) == sizeof (scm_t_subr),
                "function pointer size must match scm_t_subr");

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

#define GM_GSUBR_ARITY(fn)                         \
  _Generic ((fn),                                  \
    SCM (*) (void): 0,                             \
    SCM (*) (SCM): 1,                              \
    SCM (*) (SCM, SCM): 2,                         \
    SCM (*) (SCM, SCM, SCM): 3,                    \
    SCM (*) (SCM, SCM, SCM, SCM): 4,               \
    SCM (*) (SCM, SCM, SCM, SCM, SCM): 5,          \
    SCM (*) (SCM, SCM, SCM, SCM, SCM, SCM): 6)

#define GM_DEF_GSUBR(name, req, opt, rst, fn)                               \
  do                                                                        \
    {                                                                       \
      _Static_assert (((req) + (opt) + (rst)) == GM_GSUBR_ARITY (fn),       \
                      "GM_DEF_GSUBR arity/signature mismatch for " name);   \
      scm_c_define_gsubr ((name), (req), (opt), (rst),                      \
                          gm_subr ((gm_fn_t) (fn)));                        \
    }                                                                       \
  while (0)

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

static inline int
gm_is_exact_foreign_type (SCM obj, SCM ftype)
{
  return SCM_STRUCTP (obj) && scm_is_eq (scm_struct_vtable (obj), ftype);
}

static inline int
gm_is_mutable_bytevector (SCM bv)
{
#ifdef SCM_F_BYTEVECTOR_IMMUTABLE
  /* Guile 3.0.x: SCM_F_BYTEVECTOR_IMMUTABLE (0x200UL << 7) in cell word 0. */
  return SCM_NIMP (bv)
         && ((SCM_CELL_TYPE (bv)
              & ((scm_t_bits) 0x7fU
                 | ((scm_t_bits) SCM_F_BYTEVECTOR_IMMUTABLE << 7U)))
             == (scm_t_bits) scm_tc7_bytevector);
#else
  /* Guile 4.0 / Whippet: tc8 bit 7 (0x80UL) distinguishes immutable (0xcd)
   * from mutable (0x4d == scm_tc7_bytevector). */
  return SCM_NIMP (bv)
         && ((SCM_CELL_TYPE (bv) & (scm_t_bits) 0xffU)
             == (scm_t_bits) scm_tc7_bytevector);
#endif
}

void gm_assert_mutable_bytevector (SCM bv, int bv_arg_pos, const char *func_name);
void gm_bytevector_slice_bounds (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                                 size_t *out_start, size_t *out_len,
                                 const char *func_name);
void gm_mutable_bytevector_slice_bounds (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                                         size_t *out_start, size_t *out_len,
                                         const char *func_name);
void gm_bytevector_slice (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                          const uint8_t **out_ptr, size_t *out_len,
                          const char *func_name);

typedef struct
{
  void *ptr;
  uintptr_t token;
  size_t next_free;
  uintptr_t gen;
} gm_handle_slot_t;

typedef struct
{
  gm_handle_slot_t *slots;
  size_t cap;
  size_t free_head;
} gm_handle_table_t;

#define GM_HANDLE_NONE ((size_t) -1)
#define GM_HANDLE_TABLE_INIT { NULL, 0U, GM_HANDLE_NONE }

uint64_t gm_splitmix64 (uint64_t x);
uint64_t gm_process_secret (void);
void gm_handle_seed_init (void);
uintptr_t gm_handle_register_locked (gm_handle_table_t *ht, void *ptr);
void *gm_handle_lookup_locked (const gm_handle_table_t *ht, uintptr_t tok);
void *gm_handle_take_locked (gm_handle_table_t *ht, uintptr_t tok);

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
char **gm_copy_process_environ (void);
char *gm_getenv_dup (const char *name);

void gm_init_utf8 (void);
void gm_init_unicode (void);
void gm_init_fds (void);
void gm_init_pty (void);
void gm_init_tty (void);
void gm_tty_emergency_restore (void);
void gm_tty_notify_fd_close (int fd);
void gm_init_pool (void);
void gm_init_chunk (void);
void gm_init_treesitter (void);

GM_API void gm_kernel_set_raw_argv (int argc, char *const *argv);
GM_API int gm_signal_watchdog_start (void);
GM_API void scm_init_guixmacs_kernel (void);

#endif /* GUIXMACS_KERNEL_H */
