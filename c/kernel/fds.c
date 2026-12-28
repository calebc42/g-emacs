/* guixmacs --- Non-blocking Linux eventfd / epoll / signalfd / timerfd leaves
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "kernel.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/signalfd.h>
#include <sys/stat.h>
#include <sys/timerfd.h>
#include <unistd.h>

#define GM_EPOLL_MAX_BATCH 256

/* --- eventfd --- */

static SCM
gm_eventfd_create (SCM s_initval)
{
  unsigned int initval = SCM_UNBNDP (s_initval) ? 0U : scm_to_uint (s_initval);
  int evfd = eventfd (initval, EFD_NONBLOCK | EFD_CLOEXEC);
  if (evfd < 0)
    return scm_from_int (-errno);
  return scm_from_int (evfd);
}

static SCM
gm_eventfd_signal_x (SCM s_fd, SCM s_delta)
{
  int evfd = scm_to_int (s_fd);
  uint64_t delta = SCM_UNBNDP (s_delta) ? 1ULL : scm_to_uint64 (s_delta);
  ssize_t n;
  GM_RETRY_EINTR (n, write (evfd, &delta, sizeof (delta)));
  if (n < 0)
    return scm_from_int (-errno);
  return scm_from_int (0);
}

static SCM
gm_eventfd_drain_x (SCM s_fd)
{
  int evfd = scm_to_int (s_fd);
  uint64_t val = 0;
  ssize_t n;
  GM_RETRY_EINTR (n, read (evfd, &val, sizeof (val)));
  if (n < 0)
    {
      int saved_err = errno;
      if (saved_err == EAGAIN || saved_err == EWOULDBLOCK)
        return scm_from_uint64 (0);
      return scm_from_int (-saved_err);
    }
  return scm_from_uint64 (val);
}

/* --- epoll (strictly non-blocking timeout=0) --- */

static SCM
gm_epoll_create (void)
{
  int epfd = epoll_create1 (EPOLL_CLOEXEC);
  if (epfd < 0)
    return scm_from_int (-errno);
  return scm_from_int (epfd);
}

static SCM
gm_epoll_ctl_x (SCM s_epfd, SCM s_op, SCM s_fd, SCM s_events)
{
  int epfd = scm_to_int (s_epfd);
  int op = scm_to_int (s_op);
  int target_fd = scm_to_int (s_fd);
  uint32_t events = scm_to_uint32 (s_events);

  struct epoll_event ev;
  memset (&ev, 0, sizeof (ev));
  ev.events = events;
  ev.data.fd = target_fd;

  if (epoll_ctl (epfd, op, target_fd, (op == EPOLL_CTL_DEL) ? NULL : &ev) != 0)
    return scm_from_int (-errno);
  return scm_from_int (0);
}

static SCM
gm_epoll_poll_x (SCM s_epfd, SCM s_fds_bv, SCM s_events_bv)
{
  static const char fn[] = "gm-epoll-poll!";
  int epfd = scm_to_int (s_epfd);

  gm_assert_mutable_bytevector (s_fds_bv, 2, fn);
  gm_assert_mutable_bytevector (s_events_bv, 3, fn);

  size_t cap_fds = SCM_BYTEVECTOR_LENGTH (s_fds_bv) / sizeof (int32_t);
  size_t cap_evs = SCM_BYTEVECTOR_LENGTH (s_events_bv) / sizeof (uint32_t);
  size_t cap = cap_fds < cap_evs ? cap_fds : cap_evs;
  if (cap == 0)
    return scm_from_int (0);
  if (cap > GM_EPOLL_MAX_BATCH)
    cap = GM_EPOLL_MAX_BATCH;

  struct epoll_event evs[GM_EPOLL_MAX_BATCH];
  int n;
  GM_RETRY_EINTR (n, epoll_wait (epfd, evs, (int) cap, 0));
  if (n < 0)
    return scm_from_int (-errno);
  if (n == 0)
    return scm_from_int (0);

  uint8_t *fds_out = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_fds_bv);
  uint8_t *evs_out = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_events_bv);
  for (int i = 0; i < n; i++)
    {
      int32_t ready_fd = evs[i].data.fd;
      uint32_t ready_ev = evs[i].events;
      memcpy (fds_out + ((size_t) i * sizeof (int32_t)), &ready_fd, sizeof (int32_t));
      memcpy (evs_out + ((size_t) i * sizeof (uint32_t)), &ready_ev, sizeof (uint32_t));
    }

  scm_remember_upto_here_2 (s_fds_bv, s_events_bv);
  return scm_from_int (n);
}

/* --- signalfd & pure-C11 default-signal watchdog --- */

#define GM_DEF_SIGINT  (1U << 0)
#define GM_DEF_SIGTERM (1U << 1)
#define GM_DEF_SIGHUP  (1U << 2)
#define GM_SFD_INLINE_CAP 64

typedef struct
{
  int fd;
  uint8_t default_bits;
} gm_sfd_entry_t;

static pthread_mutex_t g_sig_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t g_atfork_once = PTHREAD_ONCE_INIT;
static int g_default_sfd = -1;
static int g_wake_evfd = -1;
static int g_watchdog_started = 0;
static size_t g_default_refcount[3] = { 0, 0, 0 };
static gm_sfd_entry_t g_sfd_inline[GM_SFD_INLINE_CAP];
static gm_sfd_entry_t *g_sfd_entries = g_sfd_inline;
static size_t g_sfd_len = 0;
static size_t g_sfd_cap = GM_SFD_INLINE_CAP;

static int
default_sig_slot (int sig)
{
  if (sig == SIGINT)
    return 0;
  if (sig == SIGTERM)
    return 1;
  if (sig == SIGHUP)
    return 2;
  return -1;
}

static uint8_t
default_sig_bit (int sig)
{
  if (sig == SIGINT)
    return GM_DEF_SIGINT;
  if (sig == SIGTERM)
    return GM_DEF_SIGTERM;
  if (sig == SIGHUP)
    return GM_DEF_SIGHUP;
  return 0;
}

static int
gm_is_managed_signal (int sig)
{
  return (sig == SIGINT
          || sig == SIGTERM
          || sig == SIGHUP
          || sig == SIGCHLD
          || sig == SIGWINCH
          || sig == SIGUSR1
          || sig == SIGUSR2);
}

static int
parse_signal_list (const char *fn, SCM s_sig_list,
                   sigset_t *out_mask, uint8_t *out_default_bits)
{
  long llen = scm_ilength (s_sig_list);
  if (llen < 0)
    scm_wrong_type_arg (fn, 1, s_sig_list);

  sigemptyset (out_mask);
  uint8_t dbits = 0;

  SCM cur = s_sig_list;
  for (long i = 0; i < llen; i++, cur = scm_cdr (cur))
    {
      int sig = scm_to_int (scm_car (cur));
      if (!gm_is_managed_signal (sig))
        return -EINVAL;
      if (sigaddset (out_mask, sig) != 0)
        return -errno;
      dbits |= default_sig_bit (sig);
    }

  if (out_default_bits)
    *out_default_bits = dbits;
  return 0;
}

static void
sig_atfork_prepare (void)
{
  pthread_mutex_lock (&g_sig_lock);
}

static void
sig_atfork_parent (void)
{
  pthread_mutex_unlock (&g_sig_lock);
}

static void
sig_atfork_child (void)
{
  g_watchdog_started = 0;
  g_default_sfd = -1;
  g_wake_evfd = -1;
  g_default_refcount[0] = 0;
  g_default_refcount[1] = 0;
  g_default_refcount[2] = 0;
  g_sfd_len = 0;
  pthread_mutex_unlock (&g_sig_lock);
}

static void
register_sig_atfork (void)
{
  (void) pthread_atfork (sig_atfork_prepare, sig_atfork_parent, sig_atfork_child);
}

static void
build_default_mask_locked (sigset_t *out)
{
  sigemptyset (out);
  if (g_default_refcount[0] == 0)
    sigaddset (out, SIGINT);
  if (g_default_refcount[1] == 0)
    sigaddset (out, SIGTERM);
  if (g_default_refcount[2] == 0)
    sigaddset (out, SIGHUP);
}

static void
update_default_sfd_locked (int wake_on_rearm)
{
  if (g_default_sfd < 0)
    return;
  sigset_t dmask;
  build_default_mask_locked (&dmask);
  (void) signalfd (g_default_sfd, &dmask, 0);
  if (wake_on_rearm && g_wake_evfd >= 0)
    {
      uint64_t one = 1;
      ssize_t ignored;
      GM_RETRY_EINTR (ignored, write (g_wake_evfd, &one, sizeof (one)));
      (void) ignored;
    }
}

static void
add_default_refcounts_locked (uint8_t bits)
{
  if (bits & GM_DEF_SIGINT)
    g_default_refcount[0]++;
  if (bits & GM_DEF_SIGTERM)
    g_default_refcount[1]++;
  if (bits & GM_DEF_SIGHUP)
    g_default_refcount[2]++;
}

static int
sub_default_refcounts_locked (uint8_t bits)
{
  int rearmed = 0;
  if ((bits & GM_DEF_SIGINT) && g_default_refcount[0] > 0)
    {
      g_default_refcount[0]--;
      if (g_default_refcount[0] == 0)
        rearmed = 1;
    }
  if ((bits & GM_DEF_SIGTERM) && g_default_refcount[1] > 0)
    {
      g_default_refcount[1]--;
      if (g_default_refcount[1] == 0)
        rearmed = 1;
    }
  if ((bits & GM_DEF_SIGHUP) && g_default_refcount[2] > 0)
    {
      g_default_refcount[2]--;
      if (g_default_refcount[2] == 0)
        rearmed = 1;
    }
  return rearmed;
}

static int
purge_sfd_entry_locked (int sfd)
{
  for (size_t i = 0; i < g_sfd_len; i++)
    {
      if (g_sfd_entries[i].fd == sfd)
        {
          uint8_t bits = g_sfd_entries[i].default_bits;
          g_sfd_entries[i] = g_sfd_entries[g_sfd_len - 1];
          g_sfd_len--;
          return sub_default_refcounts_locked (bits);
        }
    }
  return 0;
}

/* Returns 0 on success, 1 if replacing a stale reused FD re-armed a signal,
 * or -ENOMEM on allocation failure. */
static int
record_sfd_entry_locked (int sfd, uint8_t bits)
{
  for (size_t i = 0; i < g_sfd_len; i++)
    {
      if (g_sfd_entries[i].fd == sfd)
        {
          uint8_t stale = g_sfd_entries[i].default_bits;
          g_sfd_entries[i].default_bits = bits;
          return sub_default_refcounts_locked (stale);
        }
    }

  if (g_sfd_len == g_sfd_cap)
    {
      if (g_sfd_cap > ((size_t) -1) / (2 * sizeof (gm_sfd_entry_t)))
        return -ENOMEM;
      size_t new_cap = g_sfd_cap * 2;
      gm_sfd_entry_t *next;
      if (g_sfd_entries == g_sfd_inline)
        {
          next = (gm_sfd_entry_t *) malloc (new_cap * sizeof (gm_sfd_entry_t));
          if (!next)
            return -ENOMEM;
          memcpy (next, g_sfd_inline, g_sfd_len * sizeof (gm_sfd_entry_t));
        }
      else
        {
          next = (gm_sfd_entry_t *) realloc (g_sfd_entries, new_cap * sizeof (gm_sfd_entry_t));
          if (!next)
            return -ENOMEM;
        }
      g_sfd_entries = next;
      g_sfd_cap = new_cap;
    }

  g_sfd_entries[g_sfd_len].fd = sfd;
  g_sfd_entries[g_sfd_len].default_bits = bits;
  g_sfd_len++;
  return 0;
}

static void *
sig_watchdog_main (void *arg)
{
  (void) arg;
  pthread_mutex_lock (&g_sig_lock);
  int sfd = g_default_sfd;
  int evfd = g_wake_evfd;
  pthread_mutex_unlock (&g_sig_lock);

  if (sfd < 0 || evfd < 0)
    return NULL;

  struct pollfd pfds[2];
  for (;;)
    {
      pfds[0].fd = sfd;
      pfds[0].events = POLLIN;
      pfds[0].revents = 0;
      pfds[1].fd = evfd;
      pfds[1].events = POLLIN;
      pfds[1].revents = 0;

      int n;
      GM_RETRY_EINTR (n, poll (pfds, 2, -1));
      if (n < 0)
        break;

      if (pfds[1].revents & POLLIN)
        {
          uint64_t val = 0;
          ssize_t r;
          GM_RETRY_EINTR (r, read (evfd, &val, sizeof (val)));
          (void) r;
        }

      if (pfds[0].revents & POLLIN)
        {
          pthread_mutex_lock (&g_sig_lock);
          struct signalfd_siginfo ssi;
          ssize_t r;
          GM_RETRY_EINTR (r, read (sfd, &ssi, sizeof (ssi)));
          int signo = (r == (ssize_t) sizeof (ssi)) ? (int) ssi.ssi_signo : 0;
          int slot = default_sig_slot (signo);
          int should_deliver = (slot >= 0 && g_default_refcount[slot] == 0);

          if (should_deliver)
            {
              struct sigaction cur;
              if (sigaction (signo, NULL, &cur) == 0)
                {
                  int is_ign = ((cur.sa_flags & SA_SIGINFO) == 0
                                && cur.sa_handler == SIG_IGN);
                  int is_dfl = ((cur.sa_flags & SA_SIGINFO) == 0
                                && cur.sa_handler == SIG_DFL);
                  if (!is_ign)
                    {
                      if (is_dfl)
                        gm_tty_emergency_restore ();
                      sigset_t unblock, prev;
                      sigemptyset (&unblock);
                      sigaddset (&unblock, signo);
                      (void) pthread_sigmask (SIG_UNBLOCK, &unblock, &prev);
                      (void) raise (signo);
                      if (is_dfl)
                        {
                          struct sigaction after;
                          if (sigaction (signo, NULL, &after) == 0
                              && (after.sa_flags & SA_SIGINFO) == 0
                              && after.sa_handler == SIG_DFL)
                            _exit (128 + signo);
                        }
                      (void) pthread_sigmask (SIG_SETMASK, &prev, NULL);
                    }
                }
            }
          pthread_mutex_unlock (&g_sig_lock);
        }

      if ((pfds[0].revents & (POLLERR | POLLHUP | POLLNVAL))
          || (pfds[1].revents & (POLLERR | POLLHUP | POLLNVAL)))
        break;
    }

  return NULL;
}

GM_API int
gm_signal_watchdog_start (void)
{
  (void) pthread_once (&g_atfork_once, register_sig_atfork);

  pthread_mutex_lock (&g_sig_lock);
  if (g_watchdog_started)
    {
      pthread_mutex_unlock (&g_sig_lock);
      return 0;
    }

  sigset_t dmask;
  build_default_mask_locked (&dmask);

  int sfd = signalfd (-1, &dmask, SFD_NONBLOCK | SFD_CLOEXEC);
  if (sfd < 0)
    {
      int saved_err = errno;
      pthread_mutex_unlock (&g_sig_lock);
      return -saved_err;
    }

  int evfd = eventfd (0, EFD_NONBLOCK | EFD_CLOEXEC);
  if (evfd < 0)
    {
      int saved_err = errno;
      close (sfd);
      pthread_mutex_unlock (&g_sig_lock);
      return -saved_err;
    }

  g_default_sfd = sfd;
  g_wake_evfd = evfd;

  sigset_t worker_mask, old_mask;
  sigfillset (&worker_mask);
  sigdelset (&worker_mask, SIGSEGV);
  sigdelset (&worker_mask, SIGBUS);
  sigdelset (&worker_mask, SIGFPE);
  sigdelset (&worker_mask, SIGILL);
  sigdelset (&worker_mask, SIGABRT);
#ifdef SIGSYS
  sigdelset (&worker_mask, SIGSYS);
#endif

  pthread_attr_t attr;
  pthread_attr_init (&attr);
  pthread_attr_setdetachstate (&attr, PTHREAD_CREATE_DETACHED);

  int masked = (pthread_sigmask (SIG_SETMASK, &worker_mask, &old_mask) == 0);
  pthread_t tid;
  int rc = pthread_create (&tid, &attr, sig_watchdog_main, NULL);
  if (masked)
    (void) pthread_sigmask (SIG_SETMASK, &old_mask, NULL);
  pthread_attr_destroy (&attr);

  if (rc != 0)
    {
      close (evfd);
      close (sfd);
      g_default_sfd = -1;
      g_wake_evfd = -1;
      pthread_mutex_unlock (&g_sig_lock);
      return -rc;
    }

  g_watchdog_started = 1;
  pthread_mutex_unlock (&g_sig_lock);
  return 0;
}

static SCM
gm_signalfd_create (SCM s_sig_list)
{
  static const char fn[] = "gm-signalfd-create";
  sigset_t mask;
  uint8_t default_bits = 0;

  (void) pthread_once (&g_atfork_once, register_sig_atfork);

  int prc = parse_signal_list (fn, s_sig_list, &mask, &default_bits);
  if (prc < 0)
    return scm_from_int (prc);

  int rc = pthread_sigmask (SIG_BLOCK, &mask, NULL);
  if (rc != 0)
    return scm_from_int (-rc);

  pthread_mutex_lock (&g_sig_lock);
  if (default_bits != 0)
    {
      add_default_refcounts_locked (default_bits);
      update_default_sfd_locked (0);
    }

  int sfd = signalfd (-1, &mask, SFD_NONBLOCK | SFD_CLOEXEC);
  if (sfd < 0)
    {
      int saved_err = errno;
      if (default_bits != 0)
        {
          int rearmed = sub_default_refcounts_locked (default_bits);
          update_default_sfd_locked (rearmed);
        }
      pthread_mutex_unlock (&g_sig_lock);
      return scm_from_int (-saved_err);
    }

  if (default_bits != 0)
    {
      int rrc = record_sfd_entry_locked (sfd, default_bits);
      if (rrc < 0)
        {
          close (sfd);
          int rearmed = sub_default_refcounts_locked (default_bits);
          update_default_sfd_locked (rearmed);
          pthread_mutex_unlock (&g_sig_lock);
          return scm_from_int (rrc);
        }
      if (rrc > 0)
        update_default_sfd_locked (1);
    }
  else if (purge_sfd_entry_locked (sfd))
    {
      update_default_sfd_locked (1);
    }

  pthread_mutex_unlock (&g_sig_lock);
  return scm_from_int (sfd);
}

static SCM
gm_signalfd_release_fd_x (SCM s_fd)
{
  int sfd = scm_to_int (s_fd);
  if (sfd < 0)
    return scm_from_int (0);

  pthread_mutex_lock (&g_sig_lock);
  if (purge_sfd_entry_locked (sfd))
    update_default_sfd_locked (1);
  pthread_mutex_unlock (&g_sig_lock);
  return scm_from_int (0);
}

static SCM
gm_signalfd_read_x (SCM s_fd)
{
  int sfd = scm_to_int (s_fd);
  struct signalfd_siginfo ssi;
  ssize_t n;
  GM_RETRY_EINTR (n, read (sfd, &ssi, sizeof (ssi)));
  if (n < 0)
    {
      int saved_err = errno;
      if (saved_err == EAGAIN || saved_err == EWOULDBLOCK)
        return scm_values (scm_list_3 (SCM_BOOL_F, scm_from_int (0), scm_from_int (0)));
      return scm_values (scm_list_3 (scm_from_int (-saved_err), scm_from_int (0), scm_from_int (0)));
    }
  if ((size_t) n < sizeof (ssi))
    return scm_values (scm_list_3 (scm_from_int (-EIO), scm_from_int (0), scm_from_int (0)));

  return scm_values (scm_list_3 (scm_from_uint32 (ssi.ssi_signo),
                                 scm_from_int32 ((int32_t) ssi.ssi_pid),
                                 scm_from_int32 (ssi.ssi_status)));
}

/* --- timerfd --- */

static SCM
gm_timerfd_create (void)
{
  int tfd = timerfd_create (CLOCK_MONOTONIC, TFD_NONBLOCK | TFD_CLOEXEC);
  if (tfd < 0)
    return scm_from_int (-errno);
  return scm_from_int (tfd);
}

static void
ns_to_timespec (uint64_t ns, struct timespec *out)
{
  uint64_t sec = ns / 1000000000ULL;
  uint64_t rem = ns % 1000000000ULL;
  uint64_t max_sec = (sizeof (time_t) >= 8) ? (uint64_t) (INT64_MAX / 2)
                                            : (uint64_t) (INT32_MAX - 2);
  if (sec > max_sec)
    {
      out->tv_sec = (time_t) max_sec;
      out->tv_nsec = 0;
    }
  else
    {
      out->tv_sec = (time_t) sec;
      out->tv_nsec = (long) rem;
    }
}

static SCM
gm_timerfd_arm_x (SCM s_fd, SCM s_initial_ns, SCM s_interval_ns)
{
  int tfd = scm_to_int (s_fd);
  uint64_t initial_ns = scm_to_uint64 (s_initial_ns);
  uint64_t interval_ns = scm_to_uint64 (s_interval_ns);

  struct itimerspec its;
  ns_to_timespec (initial_ns, &its.it_value);
  ns_to_timespec (interval_ns, &its.it_interval);

  if (timerfd_settime (tfd, 0, &its, NULL) != 0)
    return scm_from_int (-errno);
  return scm_from_int (0);
}

static SCM
gm_timerfd_read_x (SCM s_fd)
{
  int tfd = scm_to_int (s_fd);
  uint64_t expirations = 0;
  ssize_t n;
  GM_RETRY_EINTR (n, read (tfd, &expirations, sizeof (expirations)));
  if (n < 0)
    {
      int saved_err = errno;
      if (saved_err == EAGAIN || saved_err == EWOULDBLOCK)
        return scm_from_uint64 (0);
      return scm_from_int (-saved_err);
    }
  return scm_from_uint64 (expirations);
}

/* --- Lossless bounded regular-file reader (S-05, INV-C2, INV-C5) --- */

#define GM_READ_FILE_HARD_MAX_BYTES (512U * 1024U * 1024U)

typedef struct
{
  const char *path;
  size_t max_bytes;
  uint8_t *buf;
  size_t len;
  int err_code;
} gm_read_file_req_t;

static void *
read_regular_file_without_guile (void *arg)
{
  gm_read_file_req_t *req = (gm_read_file_req_t *) arg;
  req->buf = NULL;
  req->len = 0U;
  req->err_code = 0;

  int fd;
  GM_RETRY_EINTR (fd, open (req->path, O_RDONLY | O_CLOEXEC | O_NONBLOCK));
  if (fd < 0)
    {
      req->err_code = errno;
      return NULL;
    }

  struct stat st;
  if (fstat (fd, &st) != 0)
    {
      req->err_code = errno;
      close (fd);
      return NULL;
    }
  if (!S_ISREG (st.st_mode))
    {
      req->err_code = EINVAL;
      close (fd);
      return NULL;
    }
  if (st.st_size < 0 || (uint64_t) st.st_size > (uint64_t) req->max_bytes)
    {
      req->err_code = EFBIG;
      close (fd);
      return NULL;
    }

  size_t cap = (st.st_size > 0) ? (size_t) st.st_size : 4096U;
  if (cap > req->max_bytes)
    cap = req->max_bytes;

  uint8_t *buf = NULL;
  if (cap > 0U)
    {
      buf = (uint8_t *) malloc (cap);
      if (!buf)
        {
          req->err_code = ENOMEM;
          close (fd);
          return NULL;
        }
    }

  size_t total = 0U;
  for (;;)
    {
      if (total == cap)
        {
          if (total == req->max_bytes)
            {
              uint8_t extra = 0U;
              ssize_t r;
              GM_RETRY_EINTR (r, read (fd, &extra, 1U));
              if (r < 0)
                {
                  req->err_code = errno;
                  free (buf);
                  close (fd);
                  return NULL;
                }
              if (r == 0)
                break;
              req->err_code = EFBIG;
              free (buf);
              close (fd);
              return NULL;
            }
          size_t new_cap = (cap == 0U)
                             ? 4096U
                             : ((cap <= req->max_bytes / 2U) ? (cap * 2U) : req->max_bytes);
          if (new_cap > req->max_bytes)
            new_cap = req->max_bytes;
          uint8_t *nb = (uint8_t *) realloc (buf, new_cap);
          if (!nb)
            {
              req->err_code = ENOMEM;
              free (buf);
              close (fd);
              return NULL;
            }
          buf = nb;
          cap = new_cap;
        }

      ssize_t n;
      GM_RETRY_EINTR (n, read (fd, buf + total, cap - total));
      if (n < 0)
        {
          req->err_code = errno;
          free (buf);
          close (fd);
          return NULL;
        }
      if (n == 0)
        break;
      total += (size_t) n;
    }

  /* INV-C5: never retry close(2). */
  close (fd);
  req->buf = buf;
  req->len = total;
  return NULL;
}

static SCM
gm_read_regular_file_bounded (SCM s_path_bv, SCM s_max_bytes)
{
  static const char fn[] = "gm-read-regular-file-bounded";
  if (!scm_is_bytevector (s_path_bv))
    scm_wrong_type_arg_msg (fn, 1, s_path_bv, "bytevector");
  size_t plen = SCM_BYTEVECTOR_LENGTH (s_path_bv);
  if (plen == 0U)
    scm_misc_error (fn, "path bytevector must not be empty", SCM_EOL);

  uint64_t max64 = scm_to_uint64 (s_max_bytes);
  if (max64 > (uint64_t) GM_READ_FILE_HARD_MAX_BYTES)
    scm_out_of_range (fn, s_max_bytes);

  scm_dynwind_begin (0);
  char stack_path[4096];
  char *cpath = stack_path;
  if (plen >= sizeof (stack_path))
    {
      if (plen == SIZE_MAX)
        scm_misc_error (fn, "out of memory", SCM_EOL);
      cpath = (char *) malloc (plen + 1U);
      if (!cpath)
        scm_misc_error (fn, "out of memory", SCM_EOL);
      scm_dynwind_free (cpath);
    }
  memcpy (cpath, SCM_BYTEVECTOR_CONTENTS (s_path_bv), plen);
  cpath[plen] = '\0';
  scm_remember_upto_here_1 (s_path_bv);

  if (memchr (cpath, '\0', plen) != NULL)
    scm_misc_error (fn, "path bytevector contains NUL byte", SCM_EOL);

  gm_read_file_req_t req;
  memset (&req, 0, sizeof (req));
  req.path = cpath;
  req.max_bytes = (size_t) max64;

  scm_without_guile (read_regular_file_without_guile, &req);

  if (req.err_code != 0)
    {
      int err = req.err_code;
      scm_dynwind_end ();
      return scm_from_int (-err);
    }

  if (req.buf)
    scm_dynwind_free (req.buf);

  SCM bv = scm_c_make_bytevector (req.len);
  if (req.len > 0U && req.buf != NULL)
    memcpy (SCM_BYTEVECTOR_CONTENTS (bv), req.buf, req.len);
  scm_remember_upto_here_1 (bv);

  scm_dynwind_end ();
  return bv;
}

void
gm_init_fds (void)
{
  GM_DEF_GSUBR ("gm-read-regular-file-bounded", 2, 0, 0, gm_read_regular_file_bounded);
  GM_DEF_GSUBR ("gm-eventfd-create", 0, 1, 0, gm_eventfd_create);
  GM_DEF_GSUBR ("gm-eventfd-signal!", 1, 1, 0, gm_eventfd_signal_x);
  GM_DEF_GSUBR ("gm-eventfd-drain!", 1, 0, 0, gm_eventfd_drain_x);

  GM_DEF_GSUBR ("gm-epoll-create", 0, 0, 0, gm_epoll_create);
  GM_DEF_GSUBR ("gm-epoll-ctl!", 4, 0, 0, gm_epoll_ctl_x);
  GM_DEF_GSUBR ("gm-epoll-poll!", 3, 0, 0, gm_epoll_poll_x);

  GM_DEF_GSUBR ("gm-signalfd-create", 1, 0, 0, gm_signalfd_create);
  GM_DEF_GSUBR ("gm-signalfd-read!", 1, 0, 0, gm_signalfd_read_x);
  GM_DEF_GSUBR ("gm-signalfd-release-fd!", 1, 0, 0, gm_signalfd_release_fd_x);

  GM_DEF_GSUBR ("gm-timerfd-create", 0, 0, 0, gm_timerfd_create);
  GM_DEF_GSUBR ("gm-timerfd-arm!", 3, 0, 0, gm_timerfd_arm_x);
  GM_DEF_GSUBR ("gm-timerfd-read!", 1, 0, 0, gm_timerfd_read_x);

  scm_c_define ("GM_EPOLL_MAX_BATCH", scm_from_int (GM_EPOLL_MAX_BATCH));
  scm_c_define ("GM_EPOLL_CTL_ADD", scm_from_int (EPOLL_CTL_ADD));
  scm_c_define ("GM_EPOLL_CTL_MOD", scm_from_int (EPOLL_CTL_MOD));
  scm_c_define ("GM_EPOLL_CTL_DEL", scm_from_int (EPOLL_CTL_DEL));

  scm_c_define ("GM_EPOLLIN", scm_from_uint32 (EPOLLIN));
  scm_c_define ("GM_EPOLLOUT", scm_from_uint32 (EPOLLOUT));
  scm_c_define ("GM_EPOLLERR", scm_from_uint32 (EPOLLERR));
  scm_c_define ("GM_EPOLLHUP", scm_from_uint32 (EPOLLHUP));
  scm_c_define ("GM_EPOLLRDHUP", scm_from_uint32 (EPOLLRDHUP));
  scm_c_define ("GM_EPOLLET", scm_from_uint32 (EPOLLET));
  scm_c_define ("GM_EPOLLONESHOT", scm_from_uint32 (EPOLLONESHOT));

  scm_c_define ("GM_SIGINT", scm_from_int (SIGINT));
  scm_c_define ("GM_SIGTERM", scm_from_int (SIGTERM));
  scm_c_define ("GM_SIGHUP", scm_from_int (SIGHUP));
  scm_c_define ("GM_SIGCHLD", scm_from_int (SIGCHLD));
  scm_c_define ("GM_SIGWINCH", scm_from_int (SIGWINCH));
  scm_c_define ("GM_SIGUSR1", scm_from_int (SIGUSR1));
  scm_c_define ("GM_SIGUSR2", scm_from_int (SIGUSR2));
}
