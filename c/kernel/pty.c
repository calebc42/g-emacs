/* guixmacs --- Async-signal-safe POSIX PTY microkernel leaf
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "kernel.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <termios.h>
#include <unistd.h>

extern char **environ;

typedef struct
{
  _Atomic size_t refcount;
  _Atomic int master_fd;
  _Atomic int pidfd;
  pthread_rwlock_t fd_rwlock;
  pid_t pid;
} gm_pty_t;

static SCM pty_type;
static int pty_type_init = 0;

static gm_pty_t *
pty_acquire (SCM s_pty)
{
  gm_pty_t *p = (gm_pty_t *) scm_foreign_object_ref (s_pty, 0);
  if (p)
    atomic_fetch_add_explicit (&p->refcount, 1, memory_order_relaxed);
  scm_remember_upto_here_1 (s_pty);
  return p;
}

static void
pty_unref (gm_pty_t *p)
{
  if (atomic_fetch_sub_explicit (&p->refcount, 1, memory_order_acq_rel) == 1)
    {
      pthread_rwlock_destroy (&p->fd_rwlock);
      free (p);
    }
}

static int
pty_detach_fd_locked (gm_pty_t *p)
{
  pthread_rwlock_wrlock (&p->fd_rwlock);
  int fd = atomic_exchange (&p->master_fd, -1);
  pthread_rwlock_unlock (&p->fd_rwlock);
  return fd;
}

static int
pty_detach_pidfd_internal (gm_pty_t *p)
{
  return atomic_exchange (&p->pidfd, -1);
}

static void
pty_spawn_cleanup_unwind (void *arg)
{
  gm_pty_t **pp = (gm_pty_t **) arg;
  gm_pty_t *p = *pp;
  if (!p)
    return;
  *pp = NULL;
  int fd = pty_detach_fd_locked (p);
  if (fd >= 0)
    close (fd);
  int pfd = pty_detach_pidfd_internal (p);
  if (pfd >= 0)
    close (pfd);
  pty_unref (p);
}

static void
pty_finalizer (SCM obj)
{
  gm_pty_t *p = (gm_pty_t *) scm_foreign_object_ref (obj, 0);
  if (!p)
    return;
  scm_foreign_object_set_x (obj, 0, NULL);
  int fd = pty_detach_fd_locked (p);
  if (fd >= 0)
    close (fd);
  int pfd = pty_detach_pidfd_internal (p);
  if (pfd >= 0)
    close (pfd);
  pty_unref (p);
}

static const char *
find_path_in_envp (char *const *envp)
{
  if (envp)
    {
      for (size_t i = 0; envp[i] != NULL; i++)
        {
          if (strncmp (envp[i], "PATH=", 5) == 0)
            return envp[i] + 5;
        }
    }
  const char *env_path = getenv ("PATH");
  return (env_path && env_path[0] != '\0') ? env_path : "/bin:/usr/bin";
}

static char *
resolve_executable (const char *cmd, char *const *envp)
{
  if (!cmd || cmd[0] == '\0')
    {
      errno = ENOENT;
      return NULL;
    }
  if (strchr (cmd, '/') != NULL)
    {
      struct stat st;
      if (access (cmd, X_OK) != 0)
        return NULL;
      if (stat (cmd, &st) != 0)
        return NULL;
      if (S_ISDIR (st.st_mode))
        {
          errno = EACCES;
          return NULL;
        }
      return strdup (cmd);
    }

  const char *path_str = find_path_in_envp (envp);
  size_t cmd_len = strlen (cmd);
  const char *cur = path_str;
  while (*cur != '\0')
    {
      const char *sep = strchr (cur, ':');
      size_t dir_len = sep ? (size_t) (sep - cur) : strlen (cur);
      size_t total = (dir_len ? dir_len : 1) + 1 + cmd_len + 1;
      char *cand = (char *) malloc (total);
      if (!cand)
        {
          errno = ENOMEM;
          return NULL;
        }
      if (dir_len == 0)
        {
          cand[0] = '.';
          cand[1] = '/';
          memcpy (cand + 2, cmd, cmd_len + 1);
        }
      else
        {
          memcpy (cand, cur, dir_len);
          cand[dir_len] = '/';
          memcpy (cand + dir_len + 1, cmd, cmd_len + 1);
        }
      struct stat st;
      if (access (cand, X_OK) == 0 && stat (cand, &st) == 0 && !S_ISDIR (st.st_mode))
        return cand;
      free (cand);
      if (!sep)
        break;
      cur = sep + 1;
    }

  errno = ENOENT;
  return NULL;
}

static char **
scm_list_to_c_strv (SCM lst, const char *func_name, int arg_pos, int allow_empty)
{
  long llen = scm_ilength (lst);
  if (llen < 0 || (!allow_empty && llen == 0))
    scm_wrong_type_arg (func_name, arg_pos, lst);

  size_t count = (size_t) llen;
  char **vec = (char **) calloc (count + 1, sizeof (char *));
  if (!vec)
    scm_misc_error (func_name, "out of memory", SCM_EOL);
  scm_dynwind_free (vec);

  SCM cur = lst;
  for (size_t i = 0; i < count; i++, cur = scm_cdr (cur))
    {
      char *s = gm_scm_to_c_bytes (scm_car (cur), func_name, arg_pos);
      scm_dynwind_free (s);
      vec[i] = s;
    }
  vec[count] = NULL;
  return vec;
}

struct pty_err_read_ctx
{
  int fd;
  int child_err;
  ssize_t nread;
};

static void *
read_err_pipe_noguile (void *arg)
{
  struct pty_err_read_ctx *ctx = (struct pty_err_read_ctx *) arg;
  ctx->child_err = 0;
  ssize_t r;
  GM_RETRY_EINTR (r, read (ctx->fd, &ctx->child_err, sizeof (ctx->child_err)));
  ctx->nread = r;
  return NULL;
}

struct pty_reap_ctx
{
  pid_t pid;
};

static void *
reap_failed_child_noguile (void *arg)
{
  struct pty_reap_ctx *ctx = (struct pty_reap_ctx *) arg;
  int st = 0;
  pid_t r;
  GM_RETRY_EINTR (r, waitpid (ctx->pid, &st, 0));
  (void) r;
  return NULL;
}

static void
child_fail_and_exit (int err_fd, int err_code)
{
  ssize_t ignored = write (err_fd, &err_code, sizeof (err_code));
  (void) ignored;
  _exit (127);
}

static SCM
gm_pty_spawn (SCM s_argv, SCM s_envp, SCM s_cwd, SCM s_rows, SCM s_cols)
{
  static const char fn[] = "gm-pty-spawn";
  int rows = scm_to_int (s_rows);
  int cols = scm_to_int (s_cols);
  if (rows < 1 || rows > 65535)
    scm_out_of_range (fn, s_rows);
  if (cols < 1 || cols > 65535)
    scm_out_of_range (fn, s_cols);

  scm_dynwind_begin (0);

  char **c_argv = scm_list_to_c_strv (s_argv, fn, 1, 0);
  char **c_envp = NULL;
  if (scm_is_true (s_envp))
    c_envp = scm_list_to_c_strv (s_envp, fn, 2, 1);

  char *c_cwd = NULL;
  if (scm_is_true (s_cwd))
    {
      c_cwd = gm_scm_to_c_bytes (s_cwd, fn, 3);
      scm_dynwind_free (c_cwd);
    }

  char *exe_path = resolve_executable (c_argv[0], c_envp);
  if (!exe_path)
    {
      int saved_err = errno;
      scm_dynwind_end ();
      return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_int (saved_err)));
    }
  scm_dynwind_free (exe_path);

  int master_fd;
  GM_RETRY_EINTR (master_fd, posix_openpt (O_RDWR | O_NOCTTY | O_CLOEXEC));
  if (master_fd < 0)
    {
      int saved_err = errno;
      scm_dynwind_end ();
      return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_int (saved_err)));
    }

  char slave_path[PATH_MAX];
  if (grantpt (master_fd) != 0 || unlockpt (master_fd) != 0
      || ptsname_r (master_fd, slave_path, sizeof (slave_path)) != 0)
    {
      int saved_err = errno;
      close (master_fd);
      scm_dynwind_end ();
      return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_int (saved_err)));
    }

  struct winsize ws;
  memset (&ws, 0, sizeof (ws));
  ws.ws_row = (unsigned short) rows;
  ws.ws_col = (unsigned short) cols;
  int ws_rc;
  GM_RETRY_EINTR (ws_rc, ioctl (master_fd, TIOCSWINSZ, &ws));
  (void) ws_rc;

  if (gm_set_nonblock_cloexec (master_fd) != 0)
    {
      int saved_err = errno;
      close (master_fd);
      scm_dynwind_end ();
      return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_int (saved_err)));
    }

  int err_pipe[2] = { -1, -1 };
  if (pipe2 (err_pipe, O_CLOEXEC) != 0)
    {
      int saved_err = errno;
      close (master_fd);
      scm_dynwind_end ();
      return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_int (saved_err)));
    }

  char *const *exec_env = c_envp ? (char *const *) c_envp : (char *const *) environ;
  pid_t child = fork ();
  if (child < 0)
    {
      int saved_err = errno;
      close (err_pipe[0]);
      close (err_pipe[1]);
      close (master_fd);
      scm_dynwind_end ();
      return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_int (saved_err)));
    }

  if (child == 0)
    {
      /* Child: strictly async-signal-safe POSIX calls only. */
      close (master_fd);
      close (err_pipe[0]);

      sigset_t empty_mask;
      sigemptyset (&empty_mask);
      sigprocmask (SIG_SETMASK, &empty_mask, NULL);

      static const int reset_sigs[] = {
        SIGPIPE, SIGXCPU, SIGINT, SIGTERM, SIGHUP, SIGCHLD, SIGWINCH,
        SIGUSR1, SIGUSR2
      };
      struct sigaction sa;
      memset (&sa, 0, sizeof (sa));
      sa.sa_handler = SIG_DFL;
      sigemptyset (&sa.sa_mask);
      for (size_t i = 0; i < sizeof (reset_sigs) / sizeof (reset_sigs[0]); i++)
        sigaction (reset_sigs[i], &sa, NULL);

      if (setsid () < 0)
        child_fail_and_exit (err_pipe[1], errno);

      int slave_fd = open (slave_path, O_RDWR);
      if (slave_fd < 0)
        child_fail_and_exit (err_pipe[1], errno);

      (void) ioctl (slave_fd, TIOCSCTTY, 0);
      (void) ioctl (slave_fd, TIOCSWINSZ, &ws);

      if (dup2 (slave_fd, STDIN_FILENO) < 0
          || dup2 (slave_fd, STDOUT_FILENO) < 0
          || dup2 (slave_fd, STDERR_FILENO) < 0)
        child_fail_and_exit (err_pipe[1], errno);

      if (slave_fd > STDERR_FILENO)
        close (slave_fd);

      if (c_cwd != NULL && chdir (c_cwd) != 0)
        child_fail_and_exit (err_pipe[1], errno);

      execve (exe_path, c_argv, exec_env);
      child_fail_and_exit (err_pipe[1], errno);
    }

  /* Parent */
  close (err_pipe[1]);
  struct pty_err_read_ctx rctx;
  rctx.fd = err_pipe[0];
  rctx.child_err = 0;
  rctx.nread = 0;
  scm_without_guile (read_err_pipe_noguile, &rctx);
  close (err_pipe[0]);

  if (rctx.nread > 0)
    {
      struct pty_reap_ctx reap_ctx = { child };
      scm_without_guile (reap_failed_child_noguile, &reap_ctx);
      close (master_fd);
      scm_dynwind_end ();
      return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_int (rctx.child_err)));
    }

  int pidfd = -1;
#ifdef SYS_pidfd_open
  {
    long pr;
    GM_RETRY_EINTR (pr, syscall (SYS_pidfd_open, child, 0U));
    if (pr >= 0)
      pidfd = (int) pr;
  }
#endif

  gm_pty_t *p = (gm_pty_t *) calloc (1, sizeof (gm_pty_t));
  if (!p)
    {
      if (pidfd >= 0)
        close (pidfd);
      close (master_fd);
      scm_dynwind_end ();
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  atomic_init (&p->refcount, 1);
  atomic_init (&p->master_fd, master_fd);
  atomic_init (&p->pidfd, pidfd);
  pthread_rwlock_init (&p->fd_rwlock, NULL);
  p->pid = child;

  gm_pty_t *owned_p = p;
  scm_dynwind_unwind_handler (pty_spawn_cleanup_unwind, &owned_p, SCM_F_WIND_EXPLICITLY);
  SCM obj = scm_make_foreign_object_1 (pty_type, p);
  owned_p = NULL;
  scm_dynwind_end ();
  return scm_values (scm_list_2 (obj, scm_from_int (0)));
}

static SCM
gm_pty_p (SCM obj)
{
  return scm_from_bool (SCM_STRUCTP (obj) && scm_is_eq (scm_struct_vtable (obj), pty_type));
}

static SCM
gm_pty_fd (SCM s_pty)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  gm_pty_t *p = pty_acquire (s_pty);
  int fd = p ? atomic_load (&p->master_fd) : -1;
  if (p)
    pty_unref (p);
  return scm_from_int (fd);
}

static SCM
gm_pty_pid (SCM s_pty)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  gm_pty_t *p = pty_acquire (s_pty);
  pid_t pid = p ? p->pid : -1;
  if (p)
    pty_unref (p);
  return scm_from_int ((int) pid);
}

static SCM
gm_pty_resize_x (SCM s_pty, SCM s_rows, SCM s_cols, SCM s_xpix, SCM s_ypix)
{
  static const char fn[] = "gm-pty-resize!";
  scm_assert_foreign_object_type (pty_type, s_pty);

  int rows = scm_to_int (s_rows);
  int cols = scm_to_int (s_cols);
  int xpix = SCM_UNBNDP (s_xpix) ? 0 : scm_to_int (s_xpix);
  int ypix = SCM_UNBNDP (s_ypix) ? 0 : scm_to_int (s_ypix);
  if (rows < 1 || rows > 65535)
    scm_out_of_range (fn, s_rows);
  if (cols < 1 || cols > 65535)
    scm_out_of_range (fn, s_cols);

  gm_pty_t *p = pty_acquire (s_pty);
  if (!p)
    return scm_from_int (-EBADF);

  struct winsize ws;
  ws.ws_row = (unsigned short) rows;
  ws.ws_col = (unsigned short) cols;
  ws.ws_xpixel = (unsigned short) (xpix > 0 ? xpix : 0);
  ws.ws_ypixel = (unsigned short) (ypix > 0 ? ypix : 0);

  pthread_rwlock_rdlock (&p->fd_rwlock);
  int fd = atomic_load (&p->master_fd);
  if (fd < 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      pty_unref (p);
      return scm_from_int (-EBADF);
    }

  int rc;
  GM_RETRY_EINTR (rc, ioctl (fd, TIOCSWINSZ, &ws));
  int err = (rc < 0) ? -errno : 0;
  pthread_rwlock_unlock (&p->fd_rwlock);
  pty_unref (p);
  return scm_from_int (err);
}

static SCM
gm_pty_read_x (SCM s_pty, SCM s_bv, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-pty-read!";
  scm_assert_foreign_object_type (pty_type, s_pty);

  size_t start = 0;
  size_t count = 0;
  gm_bytevector_slice_bounds (s_bv, 2, s_start, s_count, &start, &count, fn);

  gm_pty_t *p = pty_acquire (s_pty);
  if (!p)
    return scm_from_int (-EBADF);

  uint8_t *ptr = ((uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv)) + start;

  pthread_rwlock_rdlock (&p->fd_rwlock);
  int fd = atomic_load (&p->master_fd);
  if (fd < 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      scm_remember_upto_here_1 (s_bv);
      pty_unref (p);
      return scm_from_int (-EBADF);
    }
  if (count == 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      scm_remember_upto_here_1 (s_bv);
      pty_unref (p);
      return scm_from_int (0);
    }

  ssize_t n;
  GM_RETRY_EINTR (n, read (fd, ptr, count));
  int saved_err = (n < 0) ? errno : 0;
  pthread_rwlock_unlock (&p->fd_rwlock);
  scm_remember_upto_here_1 (s_bv);
  pty_unref (p);

  if (n < 0)
    {
      if (saved_err == EAGAIN || saved_err == EWOULDBLOCK)
        return SCM_BOOL_F;
      if (saved_err == EIO)
        return scm_from_int (0); /* Linux PTY master returns EIO when slave closes. */
      return scm_from_int (-saved_err);
    }
  return scm_from_ssize_t (n);
}

static SCM
gm_pty_write_x (SCM s_pty, SCM s_bv, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-pty-write!";
  scm_assert_foreign_object_type (pty_type, s_pty);

  size_t start = 0;
  size_t count = 0;
  gm_bytevector_slice_bounds (s_bv, 2, s_start, s_count, &start, &count, fn);

  gm_pty_t *p = pty_acquire (s_pty);
  if (!p)
    return scm_from_int (-EBADF);

  uint8_t *ptr = ((uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv)) + start;

  pthread_rwlock_rdlock (&p->fd_rwlock);
  int fd = atomic_load (&p->master_fd);
  if (fd < 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      scm_remember_upto_here_1 (s_bv);
      pty_unref (p);
      return scm_from_int (-EBADF);
    }
  if (count == 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      scm_remember_upto_here_1 (s_bv);
      pty_unref (p);
      return scm_from_int (0);
    }

  ssize_t n;
  GM_RETRY_EINTR (n, write (fd, ptr, count));
  int saved_err = (n < 0) ? errno : 0;
  pthread_rwlock_unlock (&p->fd_rwlock);
  scm_remember_upto_here_1 (s_bv);
  pty_unref (p);

  if (n < 0)
    {
      if (saved_err == EAGAIN || saved_err == EWOULDBLOCK)
        return SCM_BOOL_F;
      return scm_from_int (-saved_err);
    }
  return scm_from_ssize_t (n);
}

static SCM
gm_pty_kill_x (SCM s_pty, SCM s_sig, SCM s_group)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  int sig = scm_to_int (s_sig);
  int send_group = SCM_UNBNDP (s_group) ? 1 : scm_is_true (s_group);

  gm_pty_t *p = pty_acquire (s_pty);
  pid_t pid = p ? p->pid : -1;
  if (p)
    pty_unref (p);
  if (pid <= 0)
    return scm_from_int (-ESRCH);

  pid_t target = send_group ? -pid : pid;
  if (kill (target, sig) != 0)
    return scm_from_int (-errno);
  return scm_from_int (0);
}

static SCM
gm_pty_waitpid (SCM s_pty)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  gm_pty_t *p = pty_acquire (s_pty);
  pid_t pid = p ? p->pid : -1;
  if (p)
    pty_unref (p);
  if (pid <= 0)
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("error"), scm_from_int (ESRCH)));

  int st = 0;
  pid_t r;
  GM_RETRY_EINTR (r, waitpid (pid, &st, WNOHANG));
  int saved_err = (r < 0) ? errno : 0;
  if (r == 0)
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("running"), scm_from_int (0)));
  if (r < 0)
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("error"), scm_from_int (saved_err)));
  if (WIFEXITED (st))
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("exited"), scm_from_int (WEXITSTATUS (st))));
  if (WIFSIGNALED (st))
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("signaled"), scm_from_int (WTERMSIG (st))));
  return scm_values (scm_list_2 (scm_from_utf8_symbol ("running"), scm_from_int (0)));
}

static SCM
gm_pty_pidfd (SCM s_pty)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  gm_pty_t *p = pty_acquire (s_pty);
  int pfd = p ? atomic_load (&p->pidfd) : -1;
  if (p)
    pty_unref (p);
  return scm_from_int (pfd);
}

static SCM
gm_pty_detach_pidfd_x (SCM s_pty)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  gm_pty_t *p = pty_acquire (s_pty);
  int pfd = p ? pty_detach_pidfd_internal (p) : -1;
  if (p)
    pty_unref (p);
  return scm_from_int (pfd);
}

static SCM
gm_pty_detach_fd_x (SCM s_pty)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  gm_pty_t *p = pty_acquire (s_pty);
  int fd = p ? pty_detach_fd_locked (p) : -1;
  if (p)
    pty_unref (p);
  return scm_from_int (fd);
}

static SCM
gm_pty_close_x (SCM s_pty)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  gm_pty_t *p = pty_acquire (s_pty);
  int fd = p ? pty_detach_fd_locked (p) : -1;
  if (p)
    pty_unref (p);
  if (fd < 0)
    return scm_from_int (0);
  if (close (fd) != 0)
    return scm_from_int (-errno);
  return scm_from_int (0);
}

void
gm_init_pty (void)
{
  if (!pty_type_init)
    {
      pty_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-pty>"),
                                      scm_list_1 (scm_from_utf8_symbol ("ptr")),
                                      pty_finalizer));
      scm_gc_register_root (&pty_type);
      pty_type_init = 1;
    }
  scm_c_define ("<gm-pty>", pty_type);

  GM_DEF_GSUBR ("gm-pty-spawn", 5, 0, 0, gm_pty_spawn);
  GM_DEF_GSUBR ("gm-pty?", 1, 0, 0, gm_pty_p);
  GM_DEF_GSUBR ("gm-pty-fd", 1, 0, 0, gm_pty_fd);
  GM_DEF_GSUBR ("gm-pty-pid", 1, 0, 0, gm_pty_pid);
  GM_DEF_GSUBR ("gm-pty-resize!", 3, 2, 0, gm_pty_resize_x);
  GM_DEF_GSUBR ("gm-pty-read!", 2, 2, 0, gm_pty_read_x);
  GM_DEF_GSUBR ("gm-pty-write!", 2, 2, 0, gm_pty_write_x);
  GM_DEF_GSUBR ("gm-pty-kill!", 2, 1, 0, gm_pty_kill_x);
  GM_DEF_GSUBR ("gm-pty-waitpid", 1, 0, 0, gm_pty_waitpid);
  GM_DEF_GSUBR ("gm-pty-pidfd", 1, 0, 0, gm_pty_pidfd);
  GM_DEF_GSUBR ("gm-pty-detach-pidfd!", 1, 0, 0, gm_pty_detach_pidfd_x);
  GM_DEF_GSUBR ("gm-pty-detach-fd!", 1, 0, 0, gm_pty_detach_fd_x);
  GM_DEF_GSUBR ("gm-pty-close!", 1, 0, 0, gm_pty_close_x);
}
