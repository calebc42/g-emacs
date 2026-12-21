/* guixmacs --- Non-blocking Linux eventfd / epoll / signalfd / timerfd leaves
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "kernel.h"

#include <errno.h>
#include <signal.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/signalfd.h>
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

  if (!scm_is_bytevector (s_fds_bv))
    scm_wrong_type_arg (fn, 2, s_fds_bv);
  if (!scm_is_bytevector (s_events_bv))
    scm_wrong_type_arg (fn, 3, s_events_bv);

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

/* --- signalfd --- */

static SCM
gm_signalfd_create (SCM s_sig_list)
{
  static const char fn[] = "gm-signalfd-create";
  sigset_t mask;
  sigemptyset (&mask);

  for (SCM cur = s_sig_list; !scm_is_null (cur); cur = scm_cdr (cur))
    {
      if (!scm_is_pair (cur))
        scm_wrong_type_arg (fn, 1, s_sig_list);
      int sig = scm_to_int (scm_car (cur));
      if (sigaddset (&mask, sig) != 0)
        return scm_from_int (-errno);
    }

  int rc = pthread_sigmask (SIG_BLOCK, &mask, NULL);
  if (rc != 0)
    return scm_from_int (-rc);

  int sfd = signalfd (-1, &mask, SFD_NONBLOCK | SFD_CLOEXEC);
  if (sfd < 0)
    return scm_from_int (-errno);
  return scm_from_int (sfd);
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

static SCM
gm_timerfd_arm_x (SCM s_fd, SCM s_initial_ns, SCM s_interval_ns)
{
  int tfd = scm_to_int (s_fd);
  uint64_t initial_ns = scm_to_uint64 (s_initial_ns);
  uint64_t interval_ns = scm_to_uint64 (s_interval_ns);

  struct itimerspec its;
  its.it_value.tv_sec = (time_t) (initial_ns / 1000000000ULL);
  its.it_value.tv_nsec = (long) (initial_ns % 1000000000ULL);
  its.it_interval.tv_sec = (time_t) (interval_ns / 1000000000ULL);
  its.it_interval.tv_nsec = (long) (interval_ns % 1000000000ULL);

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

void
gm_init_fds (void)
{
  GM_DEF_GSUBR ("gm-eventfd-create", 0, 1, 0, gm_eventfd_create);
  GM_DEF_GSUBR ("gm-eventfd-signal!", 1, 1, 0, gm_eventfd_signal_x);
  GM_DEF_GSUBR ("gm-eventfd-drain!", 1, 0, 0, gm_eventfd_drain_x);

  GM_DEF_GSUBR ("gm-epoll-create", 0, 0, 0, gm_epoll_create);
  GM_DEF_GSUBR ("gm-epoll-ctl!", 4, 0, 0, gm_epoll_ctl_x);
  GM_DEF_GSUBR ("gm-epoll-poll!", 3, 0, 0, gm_epoll_poll_x);

  GM_DEF_GSUBR ("gm-signalfd-create", 1, 0, 0, gm_signalfd_create);
  GM_DEF_GSUBR ("gm-signalfd-read!", 1, 0, 0, gm_signalfd_read_x);

  GM_DEF_GSUBR ("gm-timerfd-create", 0, 0, 0, gm_timerfd_create);
  GM_DEF_GSUBR ("gm-timerfd-arm!", 3, 0, 0, gm_timerfd_arm_x);
  GM_DEF_GSUBR ("gm-timerfd-read!", 1, 0, 0, gm_timerfd_read_x);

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
