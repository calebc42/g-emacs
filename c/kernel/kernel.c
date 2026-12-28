/* guixmacs --- Non-reentrant C11 leaf microkernel entry & utilities
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "kernel.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <time.h>
#include <unistd.h>

int
gm_set_nonblock_cloexec (int fd)
{
  int fl = fcntl (fd, F_GETFL, 0);
  if (fl < 0)
    return -errno;
  if (fcntl (fd, F_SETFL, fl | O_NONBLOCK) < 0)
    return -errno;

  int fdfl = fcntl (fd, F_GETFD, 0);
  if (fdfl < 0)
    return -errno;
  if (fcntl (fd, F_SETFD, fdfl | FD_CLOEXEC) < 0)
    return -errno;

  return 0;
}

void
gm_assert_mutable_bytevector (SCM bv, int bv_arg_pos, const char *func_name)
{
  if (!gm_is_mutable_bytevector (bv))
    scm_wrong_type_arg_msg (func_name, bv_arg_pos, bv, "mutable bytevector");
}

void
gm_bytevector_slice_bounds (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                            size_t *out_start, size_t *out_len,
                            const char *func_name)
{
  if (!scm_is_bytevector (bv))
    scm_wrong_type_arg (func_name, bv_arg_pos, bv);

  size_t bv_len = SCM_BYTEVECTOR_LENGTH (bv);
  size_t start = SCM_UNBNDP (s_start) ? 0 : scm_to_size_t (s_start);
  if (start > bv_len)
    scm_out_of_range (func_name, s_start);

  size_t avail = bv_len - start;
  size_t count = (SCM_UNBNDP (s_count) || scm_is_false (s_count))
                   ? avail
                   : scm_to_size_t (s_count);
  if (count > avail)
    scm_out_of_range (func_name, s_count);

  *out_start = start;
  *out_len = count;
}

void
gm_mutable_bytevector_slice_bounds (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                                    size_t *out_start, size_t *out_len,
                                    const char *func_name)
{
  gm_assert_mutable_bytevector (bv, bv_arg_pos, func_name);
  gm_bytevector_slice_bounds (bv, bv_arg_pos, s_start, s_count,
                              out_start, out_len, func_name);
}

void
gm_bytevector_slice (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                     const uint8_t **out_ptr, size_t *out_len,
                     const char *func_name)
{
  size_t start = 0;
  size_t count = 0;
  gm_bytevector_slice_bounds (bv, bv_arg_pos, s_start, s_count, &start, &count, func_name);
  if (count == 0U)
    {
      *out_ptr = NULL;
      *out_len = 0U;
      return;
    }
  const uint8_t *base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (bv);
  *out_ptr = base + start;
  *out_len = count;
}

#if UINTPTR_MAX > 0xffffffffUL
#define GM_HANDLE_IDX_BITS 20U
#else
#define GM_HANDLE_IDX_BITS 14U
#endif

#define GM_HANDLE_MAX_SLOTS ((size_t) 1U << GM_HANDLE_IDX_BITS)
#define GM_HANDLE_IDX_MASK  (((uintptr_t) 1U << GM_HANDLE_IDX_BITS) - (uintptr_t) 1U)
#define GM_HANDLE_TAG_MASK  ((~(uintptr_t) 0U) >> GM_HANDLE_IDX_BITS)

static _Atomic uint64_t g_handle_salt = 0x9e3779b97f4a7c15ULL;

uint64_t
gm_splitmix64 (uint64_t x)
{
  x += 0x9e3779b97f4a7c15ULL;
  x = (x ^ (x >> 30U)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27U)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31U);
}

uint64_t
gm_process_secret (void)
{
  return atomic_load_explicit (&g_handle_salt, memory_order_relaxed);
}

void
gm_handle_seed_init (void)
{
  uint64_t seed = 0;
  ssize_t r = getrandom (&seed, sizeof (seed), GRND_NONBLOCK);
  if (r != (ssize_t) sizeof (seed) || seed == 0)
    {
      struct timespec ts;
      uint64_t clk = 0;
      if (clock_gettime (CLOCK_MONOTONIC, &ts) == 0)
        clk = ((uint64_t) ts.tv_sec << 32U) ^ (uint64_t) ts.tv_nsec;
      seed = gm_splitmix64 (clk ^ (uint64_t) (uintptr_t) &g_handle_salt
                            ^ (uint64_t) getpid ());
      if (seed == 0)
        seed = 0x9e3779b97f4a7c15ULL;
    }
  atomic_store_explicit (&g_handle_salt, seed, memory_order_relaxed);
}

uintptr_t
gm_handle_register_locked (gm_handle_table_t *ht, void *ptr)
{
  if (!ptr)
    return 0;
  if (ht->free_head == GM_HANDLE_NONE)
    {
      if (ht->cap >= GM_HANDLE_MAX_SLOTS)
        return 0;
      size_t new_cap = (ht->cap == 0) ? 16U : (ht->cap * 2U);
      if (new_cap > GM_HANDLE_MAX_SLOTS)
        new_cap = GM_HANDLE_MAX_SLOTS;
      gm_handle_slot_t *ns = (gm_handle_slot_t *) realloc (
        ht->slots, new_cap * sizeof (gm_handle_slot_t));
      if (!ns)
        return 0;
      for (size_t i = ht->cap; i < new_cap; i++)
        {
          ns[i].ptr = NULL;
          ns[i].token = 0;
          ns[i].gen = 0;
          ns[i].next_free = (i + 1U < new_cap) ? (i + 1U) : GM_HANDLE_NONE;
        }
      ht->slots = ns;
      ht->free_head = ht->cap;
      ht->cap = new_cap;
    }

  size_t idx = ht->free_head;
  gm_handle_slot_t *slot = &ht->slots[idx];
  ht->free_head = slot->next_free;
  slot->next_free = GM_HANDLE_NONE;

  uint64_t salt = atomic_load_explicit (&g_handle_salt, memory_order_relaxed);
  uintptr_t salt_tag = (uintptr_t) (gm_splitmix64 (salt ^ (uint64_t) idx) >> GM_HANDLE_IDX_BITS);
  slot->gen = (slot->gen + (uintptr_t) 1U) & GM_HANDLE_TAG_MASK;
  uintptr_t tag = ((slot->gen * (uintptr_t) 0x9e3779b9UL) + salt_tag) & GM_HANDLE_TAG_MASK;
  if (tag == 0)
    {
      slot->gen = (slot->gen + (uintptr_t) 1U) & GM_HANDLE_TAG_MASK;
      tag = ((slot->gen * (uintptr_t) 0x9e3779b9UL) + salt_tag) & GM_HANDLE_TAG_MASK;
    }

  uintptr_t tok = (tag << GM_HANDLE_IDX_BITS) | ((uintptr_t) idx & GM_HANDLE_IDX_MASK);
  slot->ptr = ptr;
  slot->token = tok;
  return tok;
}

void *
gm_handle_lookup_locked (const gm_handle_table_t *ht, uintptr_t tok)
{
  if (tok == 0)
    return NULL;
  size_t idx = (size_t) (tok & GM_HANDLE_IDX_MASK);
  if (idx >= ht->cap || ht->slots[idx].token != tok)
    return NULL;
  return ht->slots[idx].ptr;
}

void *
gm_handle_take_locked (gm_handle_table_t *ht, uintptr_t tok)
{
  if (tok == 0)
    return NULL;
  size_t idx = (size_t) (tok & GM_HANDLE_IDX_MASK);
  if (idx >= ht->cap || ht->slots[idx].token != tok)
    return NULL;
  gm_handle_slot_t *slot = &ht->slots[idx];
  void *ptr = slot->ptr;
  slot->ptr = NULL;
  slot->token = 0;
  slot->next_free = ht->free_head;
  ht->free_head = idx;
  return ptr;
}

static SCM
gm_kernel_abi_version (void)
{
  return scm_from_int (GM_KERNEL_ABI_VERSION);
}

static SCM
gm_kernel_version (void)
{
  return gm_utf8_to_scm_lossy (GUIXMACS_VERSION, strlen (GUIXMACS_VERSION));
}

static SCM
gm_kernel_whippet_p (void)
{
  return scm_from_bool (GUIXMACS_WHIPPET != 0);
}

static SCM
gm_monotonic_ns (void)
{
  struct timespec ts;
  if (clock_gettime (CLOCK_MONOTONIC, &ts) != 0)
    return scm_from_int (-errno);
  uint64_t ns = ((uint64_t) ts.tv_sec * 1000000000ULL) + (uint64_t) ts.tv_nsec;
  return scm_from_uint64 (ns);
}

/* Low-level POSIX close(2) bypassing Guile's fdes-finalizers.
 * Fibers-aware Scheme code MUST close FDs via `close-fd!' / Guile's `close-fdes'
 * so Fibers's scheduler-fd-waiters cache is cleared before the FD is recycled. */
static SCM
gm_fd_close_x (SCM s_fd)
{
  int fd = scm_to_int (s_fd);
  gm_tty_notify_fd_close (fd);
  if (close (fd) != 0)
    return scm_from_int (-errno);
  return scm_from_int (0);
}

static SCM
gm_fd_set_nonblock_x (SCM s_fd)
{
  int fd = scm_to_int (s_fd);
  return scm_from_int (gm_set_nonblock_cloexec (fd));
}

static inline const char *
gm_strerror_from_gnu (char *res, const char *buf)
{
  (void) buf;
  return res ? res : "unknown error";
}

static inline const char *
gm_strerror_from_xsi (int rc, const char *buf)
{
  return (rc == 0 && buf[0] != '\0') ? buf : "unknown error";
}

static SCM
gm_errno_to_string (SCM s_err)
{
  int code = scm_to_int (s_err);
  unsigned int ucode = (code < 0) ? (0U - (unsigned int) code) : (unsigned int) code;
  int ecode = (ucode > (unsigned int) INT_MAX) ? 0 : (int) ucode;
  char buf[256];
  buf[0] = '\0';
  const char *res = _Generic (strerror_r (ecode, buf, sizeof (buf)),
                              char *: gm_strerror_from_gnu,
                              int: gm_strerror_from_xsi) (
    strerror_r (ecode, buf, sizeof (buf)), buf);
  return gm_utf8_to_scm_lossy (res, strlen (res));
}

GM_API void
scm_init_guixmacs_kernel (void)
{
  gm_handle_seed_init ();

  GM_DEF_GSUBR ("gm-kernel-abi-version", 0, 0, 0, gm_kernel_abi_version);
  GM_DEF_GSUBR ("gm-kernel-version", 0, 0, 0, gm_kernel_version);
  GM_DEF_GSUBR ("gm-kernel-whippet?", 0, 0, 0, gm_kernel_whippet_p);
  GM_DEF_GSUBR ("gm-monotonic-ns", 0, 0, 0, gm_monotonic_ns);
  GM_DEF_GSUBR ("gm-fd-close!", 1, 0, 0, gm_fd_close_x);
  GM_DEF_GSUBR ("gm-fd-set-nonblock!", 1, 0, 0, gm_fd_set_nonblock_x);
  GM_DEF_GSUBR ("gm-errno->string", 1, 0, 0, gm_errno_to_string);

  scm_c_define ("GM_EBADF", scm_from_int (EBADF));
  scm_c_define ("GM_EINVAL", scm_from_int (EINVAL));
  scm_c_define ("GM_ECANCELED", scm_from_int (ECANCELED));
  scm_c_define ("GM_EFBIG", scm_from_int (EFBIG));
  scm_c_define ("GM_ENOENT", scm_from_int (ENOENT));
  scm_c_define ("GM_EACCES", scm_from_int (EACCES));
  scm_c_define ("GM_ESRCH", scm_from_int (ESRCH));
  scm_c_define ("GM_ECHILD", scm_from_int (ECHILD));
  scm_c_define ("GM_EMFILE", scm_from_int (EMFILE));
  scm_c_define ("GM_ENAMETOOLONG", scm_from_int (ENAMETOOLONG));
  scm_c_define ("GM_ENOTTY", scm_from_int (ENOTTY));

  gm_init_utf8 ();
  gm_init_unicode ();
  gm_init_fds ();
  gm_init_pty ();
  gm_init_tty ();
  gm_init_pool ();
  gm_init_chunk ();
  gm_init_treesitter ();
}
