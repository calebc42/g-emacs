/* guixmacs --- Non-reentrant C11 leaf microkernel entry & utilities
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "kernel.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <string.h>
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
gm_bytevector_slice (SCM bv, int bv_arg_pos, SCM s_start, SCM s_count,
                     uint8_t **out_ptr, size_t *out_len,
                     const char *func_name)
{
  size_t start = 0;
  size_t count = 0;
  gm_bytevector_slice_bounds (bv, bv_arg_pos, s_start, s_count, &start, &count, func_name);
  *out_ptr = ((uint8_t *) SCM_BYTEVECTOR_CONTENTS (bv)) + start;
  *out_len = count;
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

static SCM
gm_errno_to_string (SCM s_err)
{
  int code = scm_to_int (s_err);
  unsigned int ucode = (code < 0) ? (0U - (unsigned int) code) : (unsigned int) code;
  int ecode = (ucode > (unsigned int) INT_MAX) ? 0 : (int) ucode;
  char buf[256];
  const char *msg = strerror_r (ecode, buf, sizeof (buf));
  const char *res = msg ? msg : "unknown error";
  return gm_utf8_to_scm_lossy (res, strlen (res));
}

GM_API void
scm_init_guixmacs_kernel (void)
{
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
  scm_c_define ("GM_EMFILE", scm_from_int (EMFILE));

  gm_init_utf8 ();
  gm_init_fds ();
  gm_init_pty ();
  gm_init_pool ();
}
