/* guixmacs --- Non-reentrant C11 controlling-TTY leaf & emergency restore
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * Hard invariants:
 *   - INV-C1: Zero C-to-Scheme upcalls
 *   - INV-C2: Strictly non-blocking (O_NONBLOCK | O_CLOEXEC, VMIN=0, VTIME=0)
 *   - INV-C3: Zero SCM fields in C structs/unions; pin bytevectors with scm_remember_upto_here_*
 *   - INV-C5: GM_RETRY_EINTR on restartable syscalls; never retry close(2)
 *   - INV-U1: Zero scm_from_utf8_string* outside utf8.c
 *   - ELF visibility: gm_init_tty and gm_tty_emergency_restore are hidden (no GM_API)
 */

#include "kernel.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <termios.h>
#include <unistd.h>

static pthread_mutex_t g_tty_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t g_tty_init_once = PTHREAD_ONCE_INIT;
/* 0 = inactive, 1 = busy (exclusive owner accessing globals), 2 = active */
static _Atomic int g_tty_raw_state = 0;
/* Protected non-atomic state: accessed ONLY while owning g_tty_raw_state == 1. */
static int g_tty_raw_fd = -1;
static pid_t g_tty_owner_pid = -1;
static dev_t g_tty_raw_dev = 0;
static dev_t g_tty_raw_rdev = 0;
static ino_t g_tty_raw_ino = 0;
static struct termios g_tty_saved_termios;

static const char g_tty_reset_seq[] =
  "\x1b[?2026l"   /* Disable DEC synchronized output */
  "\x1b[?2004l"   /* Disable bracketed paste */
  "\x1b[?1006l"   /* Disable SGR mouse encoding */
  "\x1b[?1002l"   /* Disable button-event mouse tracking */
  "\x1b[?1000l"   /* Disable normal mouse tracking */
  "\x1b[?1004l"   /* Disable focus reporting */
  "\x1b[<u"       /* Pop Kitty keyboard protocol flags */
  "\x1b[?25h"     /* Show cursor */
  "\x1b[0m"       /* Reset SGR attributes */
  "\x1b[?1049l";  /* Leave alternate screen */

/* Acquire exclusive busy state (1) while holding g_tty_lock. Returns previous state (0 or 2). */
static int
tty_acquire_busy_locked (void)
{
  for (;;)
    {
      int s = atomic_load_explicit (&g_tty_raw_state, memory_order_acquire);
      if (s == 1)
        {
          (void) sched_yield ();
          continue;
        }
      if (atomic_compare_exchange_weak_explicit (&g_tty_raw_state, &s, 1,
                                                 memory_order_acquire,
                                                 memory_order_relaxed))
        return s;
    }
}

static void
tty_atfork_prepare (void)
{
  pthread_mutex_lock (&g_tty_lock);
}

static void
tty_atfork_parent (void)
{
  pthread_mutex_unlock (&g_tty_lock);
}

static void
tty_atfork_child (void)
{
  atomic_store_explicit (&g_tty_raw_state, 0, memory_order_relaxed);
  g_tty_raw_fd = -1;
  g_tty_owner_pid = -1;
  g_tty_raw_dev = 0;
  g_tty_raw_rdev = 0;
  g_tty_raw_ino = 0;
  pthread_mutex_unlock (&g_tty_lock);
}

/* Async-signal-safe emergency terminal restore invoked on exit or fatal default signal. */
void
gm_tty_emergency_restore (void)
{
  int saved_errno = errno;
  int expected = 2;
  if (!atomic_compare_exchange_strong_explicit (&g_tty_raw_state, &expected, 1,
                                                memory_order_acquire,
                                                memory_order_relaxed))
    {
      errno = saved_errno;
      return;
    }

  pid_t owner = g_tty_owner_pid;
  if (owner <= 0 || getpid () != owner)
    {
      atomic_store_explicit (&g_tty_raw_state, 0, memory_order_release);
      errno = saved_errno;
      return;
    }

  int fd = g_tty_raw_fd;
  dev_t exp_dev = g_tty_raw_dev;
  dev_t exp_rdev = g_tty_raw_rdev;
  ino_t exp_ino = g_tty_raw_ino;
  struct termios saved = g_tty_saved_termios;
  g_tty_raw_fd = -1;
  g_tty_owner_pid = -1;
  g_tty_raw_dev = 0;
  g_tty_raw_rdev = 0;
  g_tty_raw_ino = 0;
  atomic_store_explicit (&g_tty_raw_state, 0, memory_order_release);

  if (fd < 0)
    {
      errno = saved_errno;
      return;
    }

  struct stat st;
  struct termios cur;
  if (fstat (fd, &st) != 0
      || !S_ISCHR (st.st_mode)
      || st.st_dev != exp_dev
      || st.st_rdev != exp_rdev
      || st.st_ino != exp_ino
      || tcgetattr (fd, &cur) != 0)
    {
      errno = saved_errno;
      return;
    }

  const char *p = g_tty_reset_seq;
  size_t rem = sizeof (g_tty_reset_seq) - 1U;
  while (rem > 0U)
    {
      ssize_t n;
      GM_RETRY_EINTR (n, write (fd, p, rem));
      if (n <= 0)
        break;
      p += (size_t) n;
      rem -= (size_t) n;
    }

  int rc;
  GM_RETRY_EINTR (rc, tcsetattr (fd, TCSANOW, &saved));
  (void) rc;
  errno = saved_errno;
}

void
gm_tty_notify_fd_close (int fd)
{
  if (fd < 0 || atomic_load_explicit (&g_tty_raw_state, memory_order_acquire) == 0)
    return;

  pthread_mutex_lock (&g_tty_lock);
  int prev = tty_acquire_busy_locked ();
  if (prev == 2 && g_tty_raw_fd == fd)
    {
      g_tty_raw_fd = -1;
      g_tty_owner_pid = -1;
      g_tty_raw_dev = 0;
      g_tty_raw_rdev = 0;
      g_tty_raw_ino = 0;
      atomic_store_explicit (&g_tty_raw_state, 0, memory_order_release);
    }
  else
    {
      atomic_store_explicit (&g_tty_raw_state, prev, memory_order_release);
    }
  pthread_mutex_unlock (&g_tty_lock);
}

static void
init_tty_hooks (void)
{
  (void) pthread_atfork (tty_atfork_prepare, tty_atfork_parent, tty_atfork_child);
  (void) atexit (gm_tty_emergency_restore);
}

static SCM
gm_tty_open (SCM s_target)
{
  int fd = -1;
  int flags = O_RDWR | O_NOCTTY | O_CLOEXEC | O_NONBLOCK;

  if (SCM_UNBNDP (s_target) || scm_is_false (s_target))
    {
      GM_RETRY_EINTR (fd, open ("/dev/tty", flags));
      if (fd < 0)
        return scm_from_int (-errno);
    }
  else if (scm_is_integer (s_target) && scm_is_true (scm_exact_p (s_target)))
    {
      int src_fd = scm_to_int (s_target);
      if (src_fd < 0)
        return scm_from_int (-EBADF);

      char pbuf[64];
      int plen = snprintf (pbuf, sizeof (pbuf), "/proc/self/fd/%d", src_fd);
      if (plen > 0 && (size_t) plen < sizeof (pbuf))
        {
          GM_RETRY_EINTR (fd, open (pbuf, flags));
        }
      if (fd < 0)
        {
          /* Fallback when /proc/self/fd is unavailable. */
          int dup_fd;
          GM_RETRY_EINTR (dup_fd, fcntl (src_fd, F_DUPFD_CLOEXEC, 0));
          if (dup_fd < 0)
            return scm_from_int (-errno);
          fd = dup_fd;
        }
    }
  else
    {
      char *path = gm_scm_to_c_bytes (s_target, "gm-tty-open", 1);
      GM_RETRY_EINTR (fd, open (path, flags));
      int saved_err = (fd < 0) ? errno : 0;
      free (path);
      if (fd < 0)
        return scm_from_int (-saved_err);
    }

  if (isatty (fd) != 1)
    {
      int err = (errno != 0) ? errno : ENOTTY;
      (void) close (fd);
      return scm_from_int (-err);
    }

  int nb_rc = gm_set_nonblock_cloexec (fd);
  if (nb_rc < 0)
    {
      (void) close (fd);
      return scm_from_int (nb_rc);
    }

  return scm_from_int (fd);
}

static SCM
gm_tty_isatty_p (SCM s_fd)
{
  int fd = scm_to_int (s_fd);
  return scm_from_bool (fd >= 0 && isatty (fd) == 1);
}

static SCM
gm_tty_ptsname (SCM s_master_fd)
{
  int fd = scm_to_int (s_master_fd);
  if (fd < 0)
    return scm_from_int (-EBADF);
  char buf[PATH_MAX];
  buf[0] = '\0';
  int rc = ptsname_r (fd, buf, sizeof (buf));
  if (rc != 0)
    {
      int err = (rc > 0) ? rc : (errno != 0 ? errno : EINVAL);
      return scm_from_int (-err);
    }
  return gm_utf8_to_scm_lossy (buf, strlen (buf));
}

static SCM
gm_tty_winsize (SCM s_fd)
{
  int fd = scm_to_int (s_fd);
  if (fd < 0)
    return scm_from_int (-EBADF);
  struct winsize ws;
  memset (&ws, 0, sizeof (ws));
  int rc;
  GM_RETRY_EINTR (rc, ioctl (fd, TIOCGWINSZ, &ws));
  if (rc < 0)
    return scm_from_int (-errno);

  SCM v = scm_c_make_vector (4, SCM_INUM0);
  scm_c_vector_set_x (v, 0, scm_from_ushort (ws.ws_row));
  scm_c_vector_set_x (v, 1, scm_from_ushort (ws.ws_col));
  scm_c_vector_set_x (v, 2, scm_from_ushort (ws.ws_xpixel));
  scm_c_vector_set_x (v, 3, scm_from_ushort (ws.ws_ypixel));
  return v;
}

static SCM
gm_tty_set_winsize_x (SCM s_fd, SCM s_rows, SCM s_cols, SCM s_xpix, SCM s_ypix)
{
  int fd = scm_to_int (s_fd);
  if (fd < 0)
    return scm_from_int (-EBADF);
  unsigned int rows = scm_to_uint (s_rows);
  unsigned int cols = scm_to_uint (s_cols);
  unsigned int xpix = SCM_UNBNDP (s_xpix) ? 0U : scm_to_uint (s_xpix);
  unsigned int ypix = SCM_UNBNDP (s_ypix) ? 0U : scm_to_uint (s_ypix);
  if (rows > 65535U)
    scm_out_of_range ("gm-tty-set-winsize!", s_rows);
  if (cols > 65535U)
    scm_out_of_range ("gm-tty-set-winsize!", s_cols);
  if (xpix > 65535U)
    scm_out_of_range ("gm-tty-set-winsize!", s_xpix);
  if (ypix > 65535U)
    scm_out_of_range ("gm-tty-set-winsize!", s_ypix);

  struct winsize ws;
  ws.ws_row = (unsigned short) rows;
  ws.ws_col = (unsigned short) cols;
  ws.ws_xpixel = (unsigned short) xpix;
  ws.ws_ypixel = (unsigned short) ypix;

  int rc;
  GM_RETRY_EINTR (rc, ioctl (fd, TIOCSWINSZ, &ws));
  if (rc < 0)
    return scm_from_int (-errno);
  return scm_from_int (0);
}

static SCM
gm_tty_enter_raw_x (SCM s_fd)
{
  int fd = scm_to_int (s_fd);
  if (fd < 0)
    return scm_from_int (-EBADF);

  (void) pthread_once (&g_tty_init_once, init_tty_hooks);

  struct stat st;
  if (fstat (fd, &st) != 0)
    return scm_from_int (-errno);
  if (!S_ISCHR (st.st_mode))
    return scm_from_int (-ENOTTY);

  struct termios orig;
  int rc;
  GM_RETRY_EINTR (rc, tcgetattr (fd, &orig));
  if (rc < 0)
    return scm_from_int (-errno);

  struct termios raw = orig;
  cfmakeraw (&raw);
  raw.c_cc[VMIN] = 0;
  raw.c_cc[VTIME] = 0;

  GM_RETRY_EINTR (rc, tcsetattr (fd, TCSANOW, &raw));
  if (rc < 0)
    return scm_from_int (-errno);

  pthread_mutex_lock (&g_tty_lock);
  (void) tty_acquire_busy_locked ();
  g_tty_saved_termios = orig;
  g_tty_raw_fd = fd;
  g_tty_owner_pid = getpid ();
  g_tty_raw_dev = st.st_dev;
  g_tty_raw_rdev = st.st_rdev;
  g_tty_raw_ino = st.st_ino;
  atomic_store_explicit (&g_tty_raw_state, 2, memory_order_release);
  pthread_mutex_unlock (&g_tty_lock);

  SCM bv = scm_c_make_bytevector (sizeof (struct termios));
  memcpy (SCM_BYTEVECTOR_CONTENTS (bv), &orig, sizeof (struct termios));
  scm_remember_upto_here_1 (bv);
  return bv;
}

static SCM
gm_tty_leave_raw_x (SCM s_fd, SCM s_saved_bv)
{
  int fd = scm_to_int (s_fd);
  if (fd < 0)
    return scm_from_int (-EBADF);

  struct termios restore;
  if (SCM_UNBNDP (s_saved_bv) || scm_is_false (s_saved_bv))
    {
      int have = 0;
      pthread_mutex_lock (&g_tty_lock);
      int prev = tty_acquire_busy_locked ();
      if (prev == 2 && g_tty_raw_fd == fd)
        {
          restore = g_tty_saved_termios;
          have = 1;
        }
      atomic_store_explicit (&g_tty_raw_state, prev, memory_order_release);
      pthread_mutex_unlock (&g_tty_lock);
      if (!have)
        return scm_from_int (-EINVAL);
    }
  else
    {
      if (!scm_is_bytevector (s_saved_bv)
          || SCM_BYTEVECTOR_LENGTH (s_saved_bv) != sizeof (struct termios))
        scm_wrong_type_arg_msg ("gm-tty-leave-raw!", 2, s_saved_bv,
                                "saved termios bytevector");
      memcpy (&restore, SCM_BYTEVECTOR_CONTENTS (s_saved_bv), sizeof (struct termios));
      scm_remember_upto_here_1 (s_saved_bv);
    }

  int rc;
  GM_RETRY_EINTR (rc, tcsetattr (fd, TCSANOW, &restore));
  if (rc < 0)
    return scm_from_int (-errno);

  pthread_mutex_lock (&g_tty_lock);
  int prev = tty_acquire_busy_locked ();
  if (prev == 2 && g_tty_raw_fd == fd)
    {
      g_tty_raw_fd = -1;
      g_tty_owner_pid = -1;
      g_tty_raw_dev = 0;
      g_tty_raw_rdev = 0;
      g_tty_raw_ino = 0;
      atomic_store_explicit (&g_tty_raw_state, 0, memory_order_release);
    }
  else
    {
      atomic_store_explicit (&g_tty_raw_state, prev, memory_order_release);
    }
  pthread_mutex_unlock (&g_tty_lock);
  return scm_from_int (0);
}

static SCM
gm_tty_termios_raw_p (SCM s_fd)
{
  int fd = scm_to_int (s_fd);
  if (fd < 0)
    return scm_from_int (-EBADF);

  struct termios cur;
  int rc;
  GM_RETRY_EINTR (rc, tcgetattr (fd, &cur));
  if (rc < 0)
    return scm_from_int (-errno);

  int is_raw = ((cur.c_lflag & (ICANON | ECHO | ISIG | IEXTEN)) == 0)
               && ((cur.c_iflag & (IXON | ICRNL)) == 0)
               && ((cur.c_oflag & OPOST) == 0);
  return scm_from_bool (is_raw);
}

static SCM
gm_tty_read_x (SCM s_fd, SCM s_bv, SCM s_start, SCM s_count)
{
  int fd = scm_to_int (s_fd);
  size_t start = 0U;
  size_t count = 0U;
  gm_mutable_bytevector_slice_bounds (s_bv, 2, s_start, s_count,
                                      &start, &count, "gm-tty-read!");
  if (fd < 0)
    return scm_from_int (-EBADF);
  if (count == 0U)
    return scm_from_int (0);

  uint8_t *base = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv);
  ssize_t n;
  GM_RETRY_EINTR (n, read (fd, base + start, count));
  int saved_err = (n < 0) ? errno : 0;
  scm_remember_upto_here_1 (s_bv);

  if (n < 0)
    {
      if (saved_err == EAGAIN || saved_err == EWOULDBLOCK)
        return SCM_BOOL_F;
      return scm_from_int (-saved_err);
    }
  return scm_from_ssize_t (n);
}

static SCM
gm_tty_write_x (SCM s_fd, SCM s_bv, SCM s_start, SCM s_count)
{
  int fd = scm_to_int (s_fd);
  const uint8_t *ptr = NULL;
  size_t count = 0U;
  gm_bytevector_slice (s_bv, 2, s_start, s_count, &ptr, &count, "gm-tty-write!");
  if (fd < 0)
    return scm_from_int (-EBADF);
  if (count == 0U)
    return scm_from_int (0);

  ssize_t n;
  GM_RETRY_EINTR (n, write (fd, ptr, count));
  int saved_err = (n < 0) ? errno : 0;
  scm_remember_upto_here_1 (s_bv);

  if (n < 0)
    {
      if (saved_err == EAGAIN || saved_err == EWOULDBLOCK)
        return SCM_BOOL_F;
      return scm_from_int (-saved_err);
    }
  return scm_from_ssize_t (n);
}

void
gm_init_tty (void)
{
  GM_DEF_GSUBR ("gm-tty-open", 0, 1, 0, gm_tty_open);
  GM_DEF_GSUBR ("gm-tty-isatty?", 1, 0, 0, gm_tty_isatty_p);
  GM_DEF_GSUBR ("gm-tty-ptsname", 1, 0, 0, gm_tty_ptsname);
  GM_DEF_GSUBR ("gm-tty-winsize", 1, 0, 0, gm_tty_winsize);
  GM_DEF_GSUBR ("gm-tty-set-winsize!", 3, 2, 0, gm_tty_set_winsize_x);
  GM_DEF_GSUBR ("gm-tty-enter-raw!", 1, 0, 0, gm_tty_enter_raw_x);
  GM_DEF_GSUBR ("gm-tty-leave-raw!", 1, 1, 0, gm_tty_leave_raw_x);
  GM_DEF_GSUBR ("gm-tty-termios-raw?", 1, 0, 0, gm_tty_termios_raw_p);
  GM_DEF_GSUBR ("gm-tty-read!", 2, 2, 0, gm_tty_read_x);
  GM_DEF_GSUBR ("gm-tty-write!", 2, 2, 0, gm_tty_write_x);
}
