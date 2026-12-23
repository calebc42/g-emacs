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
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#ifdef __linux__
#include <linux/close_range.h>
#endif

enum
{
  GM_PTY_RUNNING = 0,
  GM_PTY_EXITED = 1,
  GM_PTY_SIGNALED = 2,
  GM_PTY_LOST = 3
};

typedef struct
{
  _Atomic size_t refcount;
  _Atomic int master_fd;
  _Atomic int pidfd;
  pthread_rwlock_t fd_rwlock;
  pthread_mutex_t proc_lock;
  pid_t pid;
  int proc_state;
  int exit_code;
} gm_pty_t;

typedef struct gm_abandoned_pid
{
  struct gm_abandoned_pid *next;
  pid_t pid;
} gm_abandoned_pid_t;

static pthread_mutex_t g_abandoned_lock = PTHREAD_MUTEX_INITIALIZER;
static gm_abandoned_pid_t *g_abandoned_head = NULL;
static pthread_mutex_t g_pty_slot_lock = PTHREAD_MUTEX_INITIALIZER;
static gm_handle_table_t g_pty_handles = GM_HANDLE_TABLE_INIT;

static SCM pty_type;
static int pty_type_init = 0;

static void
reap_abandoned_pids_nb (void)
{
  pthread_mutex_lock (&g_abandoned_lock);
  gm_abandoned_pid_t **pp = &g_abandoned_head;
  while (*pp)
    {
      gm_abandoned_pid_t *node = *pp;
      int st = 0;
      pid_t r;
      GM_RETRY_EINTR (r, waitpid (node->pid, &st, WNOHANG));
      if (r > 0 || (r < 0 && errno == ECHILD))
        {
          *pp = node->next;
          free (node);
        }
      else
        {
          pp = &node->next;
        }
    }
  pthread_mutex_unlock (&g_abandoned_lock);
}

static void
track_abandoned_pid (pid_t pid)
{
  if (pid <= 0)
    return;
  gm_abandoned_pid_t *node = (gm_abandoned_pid_t *) malloc (sizeof (gm_abandoned_pid_t));
  if (!node)
    return;
  node->pid = pid;
  pthread_mutex_lock (&g_abandoned_lock);
  node->next = g_abandoned_head;
  g_abandoned_head = node;
  pthread_mutex_unlock (&g_abandoned_lock);
}

static int
pty_try_reap_locked (gm_pty_t *p, int ext_pidfd, int *out_err)
{
  if (out_err)
    *out_err = 0;
  if (p->proc_state == GM_PTY_LOST)
    {
      if (out_err)
        *out_err = p->exit_code;
      return -1;
    }
  if (p->proc_state != GM_PTY_RUNNING)
    return 0;
  if (p->pid <= 0)
    {
      if (out_err)
        *out_err = ESRCH;
      return -1;
    }

#ifdef SYS_pidfd_send_signal
  {
    int pfd = (ext_pidfd >= 0) ? ext_pidfd : atomic_load (&p->pidfd);
    if (pfd >= 0)
      {
        long pr;
        GM_RETRY_EINTR (pr, syscall (SYS_pidfd_send_signal, pfd, 0, NULL, 0U));
        if (pr < 0 && errno == ESRCH)
          {
            p->proc_state = GM_PTY_LOST;
            p->exit_code = ECHILD;
            if (out_err)
              *out_err = ECHILD;
            return -1;
          }
      }
  }
#else
  (void) ext_pidfd;
#endif

  int st = 0;
  pid_t r;
  GM_RETRY_EINTR (r, waitpid (p->pid, &st, WNOHANG));
  if (r > 0)
    {
      if (WIFEXITED (st))
        {
          p->proc_state = GM_PTY_EXITED;
          p->exit_code = WEXITSTATUS (st);
        }
      else if (WIFSIGNALED (st))
        {
          p->proc_state = GM_PTY_SIGNALED;
          p->exit_code = WTERMSIG (st);
        }
      return 0;
    }
  if (r == 0)
    return 0;
  int saved_err = errno;
  if (saved_err == ECHILD)
    {
      p->proc_state = GM_PTY_LOST;
      p->exit_code = ECHILD;
    }
  if (out_err)
    *out_err = saved_err;
  return -1;
}

static gm_pty_t *
pty_acquire (SCM s_pty, const char *func_name)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  int forged = 0;
  gm_pty_t *p = NULL;
  pthread_mutex_lock (&g_pty_slot_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_ref (s_pty, 0);
  if (tok != 0)
    {
      p = (gm_pty_t *) gm_handle_lookup_locked (&g_pty_handles, tok);
      if (p)
        atomic_fetch_add_explicit (&p->refcount, 1, memory_order_relaxed);
      else
        forged = 1;
    }
  pthread_mutex_unlock (&g_pty_slot_lock);
  scm_remember_upto_here_1 (s_pty);
  if (forged)
    scm_wrong_type_arg_msg (func_name, 1, s_pty, "valid <gm-pty> handle");
  return p;
}

static void
pty_unref (gm_pty_t *p)
{
  if (atomic_fetch_sub_explicit (&p->refcount, 1, memory_order_acq_rel) == 1)
    {
      pthread_mutex_destroy (&p->proc_lock);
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

struct pty_kill_reap_ctx
{
  pid_t pid;
};

static void *
kill_and_reap_child_noguile (void *arg)
{
  struct pty_kill_reap_ctx *ctx = (struct pty_kill_reap_ctx *) arg;
  if (ctx->pid > 0)
    {
      (void) kill (-ctx->pid, SIGKILL);
      int st = 0;
      pid_t r;
      GM_RETRY_EINTR (r, waitpid (ctx->pid, &st, 0));
      (void) r;
    }
  return NULL;
}

struct pty_spawn_owned
{
  gm_pty_t *p;
  uintptr_t tok;
};

static void
pty_spawn_cleanup_unwind (void *arg)
{
  struct pty_spawn_owned *owned = (struct pty_spawn_owned *) arg;
  if (owned->tok != 0)
    {
      pthread_mutex_lock (&g_pty_slot_lock);
      (void) gm_handle_take_locked (&g_pty_handles, owned->tok);
      pthread_mutex_unlock (&g_pty_slot_lock);
      owned->tok = 0;
    }
  gm_pty_t *p = owned->p;
  if (!p)
    return;
  owned->p = NULL;
  int fd = pty_detach_fd_locked (p);
  if (fd >= 0)
    close (fd);
  int pfd = pty_detach_pidfd_internal (p);
  if (pfd >= 0)
    close (pfd);
  if (p->pid > 0 && p->proc_state == GM_PTY_RUNNING)
    {
      struct pty_kill_reap_ctx kctx = { p->pid };
      scm_without_guile (kill_and_reap_child_noguile, &kctx);
      p->proc_state = GM_PTY_SIGNALED;
      p->exit_code = SIGKILL;
    }
  pty_unref (p);
}

static void
pty_finalizer (SCM obj)
{
  gm_pty_t *p = NULL;
  pthread_mutex_lock (&g_pty_slot_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_ref (obj, 0);
  if (tok != 0)
    {
      scm_foreign_object_set_x (obj, 0, NULL);
      p = (gm_pty_t *) gm_handle_take_locked (&g_pty_handles, tok);
    }
  pthread_mutex_unlock (&g_pty_slot_lock);
  scm_remember_upto_here_1 (obj);
  if (!p)
    return;
  int fd = pty_detach_fd_locked (p);
  if (fd >= 0)
    close (fd);

  pthread_mutex_lock (&p->proc_lock);
  if (p->proc_state == GM_PTY_RUNNING && p->pid > 0)
    {
      int ignored = 0;
      (void) pty_try_reap_locked (p, -1, &ignored);
      if (p->proc_state == GM_PTY_RUNNING)
        track_abandoned_pid (p->pid);
    }
  int pfd = pty_detach_pidfd_internal (p);
  pthread_mutex_unlock (&p->proc_lock);
  if (pfd >= 0)
    close (pfd);

  reap_abandoned_pids_nb ();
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
  /* No PATH= entry in envp snapshot: use POSIX default. */
  return "/bin:/usr/bin";
}

static char *
resolve_executable_at (int base_fd, const char *cmd, char *const *envp)
{
  if (!cmd || cmd[0] == '\0')
    {
      errno = ENOENT;
      return NULL;
    }
  size_t cmd_len = strlen (cmd);
  if (cmd_len >= (size_t) PATH_MAX)
    {
      errno = ENAMETOOLONG;
      return NULL;
    }
  if (strchr (cmd, '/') != NULL)
    {
      struct stat st;
      if (fstatat (base_fd, cmd, &st, 0) != 0)
        return NULL;
      if (S_ISDIR (st.st_mode))
        {
          errno = EACCES;
          return NULL;
        }
      if (faccessat (base_fd, cmd, X_OK, 0) != 0)
        return NULL;
      char *dup = strdup (cmd);
      if (!dup)
        errno = ENOMEM;
      return dup;
    }

  const char *path_str = find_path_in_envp (envp);
  if (path_str[0] == '\0')
    {
      errno = ENOENT;
      return NULL;
    }

  const char *cur = path_str;
  int saw_eacces = 0;
  int saw_enametoolong = 0;
  char cand[PATH_MAX];
  for (;;)
    {
      const char *sep = strchr (cur, ':');
      size_t dir_len = sep ? (size_t) (sep - cur) : strlen (cur);
      size_t eff_dir_len = (dir_len == 0) ? 1U : dir_len;
      if (eff_dir_len >= (size_t) PATH_MAX - 1U - cmd_len)
        {
          saw_enametoolong = 1;
          if (!sep)
            break;
          cur = sep + 1;
          continue;
        }
      if (dir_len == 0)
        {
          cand[0] = '.';
          cand[1] = '/';
          memcpy (cand + 2, cmd, cmd_len + 1U);
        }
      else
        {
          memcpy (cand, cur, dir_len);
          cand[dir_len] = '/';
          memcpy (cand + dir_len + 1U, cmd, cmd_len + 1U);
        }

      struct stat st;
      if (fstatat (base_fd, cand, &st, 0) == 0)
        {
          if (S_ISDIR (st.st_mode))
            {
              saw_eacces = 1;
            }
          else if (faccessat (base_fd, cand, X_OK, 0) == 0)
            {
              char *dup = strdup (cand);
              if (!dup)
                errno = ENOMEM;
              return dup;
            }
          else if (errno == EACCES || errno == EPERM)
            {
              saw_eacces = 1;
            }
        }
      else if (errno == EACCES)
        {
          saw_eacces = 1;
        }
      else if (errno == ENAMETOOLONG)
        {
          saw_enametoolong = 1;
        }

      if (!sep)
        break;
      cur = sep + 1;
    }

  errno = saw_eacces ? EACCES : (saw_enametoolong ? ENAMETOOLONG : ENOENT);
  return NULL;
}

static void
free_c_strv_unwind (void *arg)
{
  char **vec = (char **) arg;
  if (!vec)
    return;
  for (size_t i = 0; vec[i] != NULL; i++)
    free (vec[i]);
  free (vec);
}

static char **
scm_list_to_c_strv (SCM lst, const char *func_name, int arg_pos, int allow_empty)
{
  long llen = scm_ilength (lst);
  if (llen < 0 || (!allow_empty && llen == 0))
    scm_wrong_type_arg (func_name, arg_pos, lst);

  size_t count = (size_t) llen;
  if (count > (SIZE_MAX / sizeof (char *)) - 1U)
    scm_misc_error (func_name, "out of memory", SCM_EOL);
  char **vec = (char **) calloc (count + 1U, sizeof (char *));
  if (!vec)
    scm_misc_error (func_name, "out of memory", SCM_EOL);
  scm_dynwind_unwind_handler (free_c_strv_unwind, vec, SCM_F_WIND_EXPLICITLY);

  SCM cur = lst;
  for (size_t i = 0; i < count; i++, cur = scm_cdr (cur))
    vec[i] = gm_scm_to_c_bytes (scm_car (cur), func_name, arg_pos);
  vec[count] = NULL;
  return vec;
}

static void
child_fail_and_exit (int err_fd, int err_code)
{
  ssize_t ignored;
  GM_RETRY_EINTR (ignored, write (err_fd, &err_code, sizeof (err_code)));
  (void) ignored;
  _exit (127);
}

struct pty_spawn_ctx
{
  char *const *c_argv;
  char *const *c_envp;
  const char *c_cwd;
  int rows;
  int cols;
  int master_fd;
  int pidfd;
  pid_t child_pid;
  int err;
};

static void *
spawn_pty_noguile (void *arg)
{
  struct pty_spawn_ctx *ctx = (struct pty_spawn_ctx *) arg;
  ctx->master_fd = -1;
  ctx->pidfd = -1;
  ctx->child_pid = -1;
  ctx->err = 0;

  reap_abandoned_pids_nb ();

  int base_fd = AT_FDCWD;
  if (ctx->c_cwd != NULL)
    {
      GM_RETRY_EINTR (base_fd, open (ctx->c_cwd, O_PATH | O_DIRECTORY | O_CLOEXEC));
      if (base_fd < 0)
        {
          ctx->err = errno;
          return NULL;
        }
    }

  char *exe_path = resolve_executable_at (base_fd, ctx->c_argv[0], ctx->c_envp);
  int res_err = exe_path ? 0 : errno;
  if (base_fd != AT_FDCWD)
    close (base_fd);
  if (!exe_path)
    {
      ctx->err = res_err;
      return NULL;
    }

  int master_fd;
  GM_RETRY_EINTR (master_fd, posix_openpt (O_RDWR | O_NOCTTY | O_CLOEXEC));
  if (master_fd < 0)
    {
      ctx->err = errno;
      free (exe_path);
      return NULL;
    }

  char slave_path[PATH_MAX];
  if (grantpt (master_fd) != 0 || unlockpt (master_fd) != 0
      || ptsname_r (master_fd, slave_path, sizeof (slave_path)) != 0)
    {
      ctx->err = errno;
      close (master_fd);
      free (exe_path);
      return NULL;
    }

  struct winsize ws;
  memset (&ws, 0, sizeof (ws));
  ws.ws_row = (unsigned short) ctx->rows;
  ws.ws_col = (unsigned short) ctx->cols;
  int ws_rc;
  GM_RETRY_EINTR (ws_rc, ioctl (master_fd, TIOCSWINSZ, &ws));
  (void) ws_rc;

  if (gm_set_nonblock_cloexec (master_fd) != 0)
    {
      ctx->err = errno;
      close (master_fd);
      free (exe_path);
      return NULL;
    }

  int err_pipe[2] = { -1, -1 };
  if (pipe2 (err_pipe, O_CLOEXEC) != 0)
    {
      ctx->err = errno;
      close (master_fd);
      free (exe_path);
      return NULL;
    }

  int max_fd = 1024;
  struct rlimit rl;
  if (getrlimit (RLIMIT_NOFILE, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY)
    {
      if (rl.rlim_cur > 65536)
        max_fd = 65536;
      else if (rl.rlim_cur > 1024)
        max_fd = (int) rl.rlim_cur;
    }

  static char *const empty_env[] = { NULL };
  char *const *exec_env = ctx->c_envp ? ctx->c_envp : empty_env;
  pid_t child = fork ();
  if (child < 0)
    {
      ctx->err = errno;
      close (err_pipe[0]);
      close (err_pipe[1]);
      close (master_fd);
      free (exe_path);
      return NULL;
    }

  if (child == 0)
    {
      /* Child: strictly async-signal-safe POSIX/Linux calls only. */
      close (master_fd);
      close (err_pipe[0]);

      int err_fd = err_pipe[1];
      if (err_fd <= STDERR_FILENO)
        {
          int moved = fcntl (err_fd, F_DUPFD_CLOEXEC, 3);
          if (moved < 0)
            child_fail_and_exit (err_fd, errno);
          close (err_fd);
          err_fd = moved;
        }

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
        child_fail_and_exit (err_fd, errno);

      int slave_fd;
      GM_RETRY_EINTR (slave_fd, open (slave_path, O_RDWR));
      if (slave_fd < 0)
        child_fail_and_exit (err_fd, errno);

      (void) ioctl (slave_fd, TIOCSCTTY, 0);
      (void) ioctl (slave_fd, TIOCSWINSZ, &ws);

      int drc;
      GM_RETRY_EINTR (drc, dup2 (slave_fd, STDIN_FILENO));
      if (drc < 0)
        child_fail_and_exit (err_fd, errno);
      GM_RETRY_EINTR (drc, dup2 (slave_fd, STDOUT_FILENO));
      if (drc < 0)
        child_fail_and_exit (err_fd, errno);
      GM_RETRY_EINTR (drc, dup2 (slave_fd, STDERR_FILENO));
      if (drc < 0)
        child_fail_and_exit (err_fd, errno);

      (void) fcntl (STDIN_FILENO, F_SETFD, 0);
      (void) fcntl (STDOUT_FILENO, F_SETFD, 0);
      (void) fcntl (STDERR_FILENO, F_SETFD, 0);

      if (slave_fd > STDERR_FILENO)
        close (slave_fd);

      int cr_ok = 0;
#ifdef CLOSE_RANGE_CLOEXEC
      if (close_range (3U, ~0U, CLOSE_RANGE_CLOEXEC) == 0)
        cr_ok = 1;
#endif
      if (!cr_ok)
        {
          for (int fd = 3; fd < max_fd; fd++)
            {
              if (fd != err_fd)
                close (fd);
            }
        }

      if (ctx->c_cwd != NULL && chdir (ctx->c_cwd) != 0)
        child_fail_and_exit (err_fd, errno);

      execve (exe_path, ctx->c_argv, exec_env);
      child_fail_and_exit (err_fd, errno);
    }

  /* Parent */
  close (err_pipe[1]);
  int child_err = 0;
  ssize_t nread;
  GM_RETRY_EINTR (nread, read (err_pipe[0], &child_err, sizeof (child_err)));
  close (err_pipe[0]);
  free (exe_path);

  if (nread > 0)
    {
      int st = 0;
      pid_t r;
      GM_RETRY_EINTR (r, waitpid (child, &st, 0));
      (void) r;
      close (master_fd);
      ctx->err = child_err;
      return NULL;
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

  ctx->master_fd = master_fd;
  ctx->pidfd = pidfd;
  ctx->child_pid = child;
  ctx->err = 0;
  return NULL;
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
    {
      c_envp = scm_list_to_c_strv (s_envp, fn, 2, 1);
    }
  else
    {
      c_envp = gm_copy_process_environ ();
      if (!c_envp)
        scm_misc_error (fn, "out of memory", SCM_EOL);
      scm_dynwind_unwind_handler (free_c_strv_unwind, c_envp, SCM_F_WIND_EXPLICITLY);
    }

  char *c_cwd = NULL;
  if (scm_is_true (s_cwd))
    {
      c_cwd = gm_scm_to_c_bytes (s_cwd, fn, 3);
      scm_dynwind_free (c_cwd);
    }

  struct pty_spawn_ctx sctx;
  memset (&sctx, 0, sizeof (sctx));
  sctx.c_argv = (char *const *) c_argv;
  sctx.c_envp = (char *const *) c_envp;
  sctx.c_cwd = c_cwd;
  sctx.rows = rows;
  sctx.cols = cols;
  scm_without_guile (spawn_pty_noguile, &sctx);

  if (sctx.err != 0)
    {
      scm_dynwind_end ();
      return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_int (sctx.err)));
    }

  gm_pty_t *p = (gm_pty_t *) calloc (1, sizeof (gm_pty_t));
  if (!p)
    {
      if (sctx.pidfd >= 0)
        close (sctx.pidfd);
      close (sctx.master_fd);
      struct pty_kill_reap_ctx kctx = { sctx.child_pid };
      scm_without_guile (kill_and_reap_child_noguile, &kctx);
      scm_dynwind_end ();
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  atomic_init (&p->refcount, 1);
  atomic_init (&p->master_fd, sctx.master_fd);
  atomic_init (&p->pidfd, sctx.pidfd);
  pthread_rwlock_init (&p->fd_rwlock, NULL);
  pthread_mutex_init (&p->proc_lock, NULL);
  p->pid = sctx.child_pid;
  p->proc_state = GM_PTY_RUNNING;
  p->exit_code = 0;

  pthread_mutex_lock (&g_pty_slot_lock);
  uintptr_t tok = gm_handle_register_locked (&g_pty_handles, p);
  pthread_mutex_unlock (&g_pty_slot_lock);
  if (tok == 0)
    {
      struct pty_spawn_owned cleanup = { p, 0 };
      pty_spawn_cleanup_unwind (&cleanup);
      scm_dynwind_end ();
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }

  struct pty_spawn_owned owned = { p, tok };
  scm_dynwind_unwind_handler (pty_spawn_cleanup_unwind, &owned, SCM_F_WIND_EXPLICITLY);
  SCM obj = scm_make_foreign_object_1 (pty_type, (void *) tok);
  owned.p = NULL;
  owned.tok = 0;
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
  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-fd");
  int fd = p ? atomic_load (&p->master_fd) : -1;
  if (p)
    pty_unref (p);
  return scm_from_int (fd);
}

static SCM
gm_pty_pid (SCM s_pty)
{
  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-pid");
  pid_t pid = p ? p->pid : -1;
  if (p)
    pty_unref (p);
  return scm_from_int ((int) pid);
}

static SCM
gm_pty_resize_x (SCM s_target, SCM s_rows, SCM s_cols, SCM s_xpix, SCM s_ypix)
{
  static const char fn[] = "gm-pty-resize!";
  int direct_fd = -1;
  int use_direct_fd = scm_is_exact_integer (s_target);
  if (use_direct_fd)
    direct_fd = scm_to_int (s_target);
  else
    scm_assert_foreign_object_type (pty_type, s_target);

  int rows = scm_to_int (s_rows);
  int cols = scm_to_int (s_cols);
  int xpix = SCM_UNBNDP (s_xpix) ? 0 : scm_to_int (s_xpix);
  int ypix = SCM_UNBNDP (s_ypix) ? 0 : scm_to_int (s_ypix);
  if (rows < 1 || rows > 65535)
    scm_out_of_range (fn, s_rows);
  if (cols < 1 || cols > 65535)
    scm_out_of_range (fn, s_cols);
  if (xpix < 0 || xpix > 65535)
    scm_out_of_range (fn, s_xpix);
  if (ypix < 0 || ypix > 65535)
    scm_out_of_range (fn, s_ypix);

  struct winsize ws;
  memset (&ws, 0, sizeof (ws));
  ws.ws_row = (unsigned short) rows;
  ws.ws_col = (unsigned short) cols;
  ws.ws_xpixel = (unsigned short) xpix;
  ws.ws_ypixel = (unsigned short) ypix;

  if (use_direct_fd)
    {
      if (direct_fd < 0)
        return scm_from_int (-EBADF);
      int rc;
      GM_RETRY_EINTR (rc, ioctl (direct_fd, TIOCSWINSZ, &ws));
      return scm_from_int ((rc < 0) ? -errno : 0);
    }

  gm_pty_t *p = pty_acquire (s_target, fn);
  if (!p)
    return scm_from_int (-EBADF);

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

static int
pty_validate_direct_nonblock_fd (int fd)
{
  if (fd < 0)
    return -EBADF;
  int fl = fcntl (fd, F_GETFL, 0);
  if (fl < 0)
    return -errno;
  if ((fl & O_NONBLOCK) == 0)
    return -EINVAL;
  return 0;
}

static SCM
gm_pty_read_x (SCM s_target, SCM s_bv, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-pty-read!";
  int direct_fd = -1;
  int use_direct_fd = scm_is_exact_integer (s_target);
  if (use_direct_fd)
    direct_fd = scm_to_int (s_target);
  else
    scm_assert_foreign_object_type (pty_type, s_target);

  size_t start = 0;
  size_t count = 0;
  gm_mutable_bytevector_slice_bounds (s_bv, 2, s_start, s_count, &start, &count, fn);

  if (use_direct_fd)
    {
      int vrc = pty_validate_direct_nonblock_fd (direct_fd);
      if (vrc < 0)
        return scm_from_int (vrc);
      if (count == 0)
        return scm_from_int (0);
      uint8_t *base = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv);
      uint8_t *ptr = base + start;
      ssize_t n;
      GM_RETRY_EINTR (n, read (direct_fd, ptr, count));
      int saved_err = (n < 0) ? errno : 0;
      scm_remember_upto_here_1 (s_bv);
      if (n < 0)
        {
          if (saved_err == EAGAIN || saved_err == EWOULDBLOCK)
            return SCM_BOOL_F;
          if (saved_err == EIO)
            return scm_from_int (0);
          return scm_from_int (-saved_err);
        }
      return scm_from_ssize_t (n);
    }

  gm_pty_t *p = pty_acquire (s_target, fn);
  if (!p)
    return scm_from_int (-EBADF);

  pthread_rwlock_rdlock (&p->fd_rwlock);
  int fd = atomic_load (&p->master_fd);
  if (fd < 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      pty_unref (p);
      return scm_from_int (-EBADF);
    }
  if (count == 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      pty_unref (p);
      return scm_from_int (0);
    }

  uint8_t *base = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv);
  uint8_t *ptr = base + start;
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
gm_pty_write_x (SCM s_target, SCM s_bv, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-pty-write!";
  int direct_fd = -1;
  int use_direct_fd = scm_is_exact_integer (s_target);
  if (use_direct_fd)
    direct_fd = scm_to_int (s_target);
  else
    scm_assert_foreign_object_type (pty_type, s_target);

  size_t start = 0;
  size_t count = 0;
  gm_bytevector_slice_bounds (s_bv, 2, s_start, s_count, &start, &count, fn);

  if (use_direct_fd)
    {
      int vrc = pty_validate_direct_nonblock_fd (direct_fd);
      if (vrc < 0)
        return scm_from_int (vrc);
      if (count == 0)
        return scm_from_int (0);
      const uint8_t *base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv);
      const uint8_t *ptr = base + start;
      ssize_t n;
      GM_RETRY_EINTR (n, write (direct_fd, ptr, count));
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

  gm_pty_t *p = pty_acquire (s_target, fn);
  if (!p)
    return scm_from_int (-EBADF);

  pthread_rwlock_rdlock (&p->fd_rwlock);
  int fd = atomic_load (&p->master_fd);
  if (fd < 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      pty_unref (p);
      return scm_from_int (-EBADF);
    }
  if (count == 0)
    {
      pthread_rwlock_unlock (&p->fd_rwlock);
      pty_unref (p);
      return scm_from_int (0);
    }

  const uint8_t *base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv);
  const uint8_t *ptr = base + start;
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
gm_pty_kill_x (SCM s_pty, SCM s_sig, SCM s_group, SCM s_pidfd)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  int sig = scm_to_int (s_sig);
  int send_group = SCM_UNBNDP (s_group) ? 1 : scm_is_true (s_group);
  int ext_pidfd = (SCM_UNBNDP (s_pidfd) || scm_is_false (s_pidfd))
                    ? -1
                    : scm_to_int (s_pidfd);

  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-kill!");
  if (!p)
    return scm_from_int (-ESRCH);

  int rc = 0;
  pthread_mutex_lock (&p->proc_lock);
  (void) pty_try_reap_locked (p, ext_pidfd, NULL);
  if (p->proc_state != GM_PTY_RUNNING || p->pid <= 0)
    {
      rc = -ESRCH;
    }
  else
    {
      int sent = 0;
#ifdef SYS_pidfd_send_signal
      int pfd = (ext_pidfd >= 0) ? ext_pidfd : atomic_load (&p->pidfd);
      if (!send_group && pfd >= 0)
        {
          long sr;
          GM_RETRY_EINTR (sr, syscall (SYS_pidfd_send_signal, pfd, sig, NULL, 0U));
          if (sr == 0)
            {
              sent = 1;
            }
          else if (errno != ENOSYS)
            {
              sent = 1;
              rc = -errno;
            }
        }
#endif
      if (!sent)
        {
          pid_t target = send_group ? -p->pid : p->pid;
          if (kill (target, sig) != 0)
            rc = -errno;
        }
    }
  pthread_mutex_unlock (&p->proc_lock);
  pty_unref (p);
  return scm_from_int (rc);
}

static SCM
gm_pty_waitpid (SCM s_pty, SCM s_pidfd)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  int ext_pidfd = (SCM_UNBNDP (s_pidfd) || scm_is_false (s_pidfd))
                    ? -1
                    : scm_to_int (s_pidfd);
  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-waitpid");
  if (!p)
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("error"), scm_from_int (ESRCH)));

  int saved_err = 0;
  pthread_mutex_lock (&p->proc_lock);
  int rc = pty_try_reap_locked (p, ext_pidfd, &saved_err);
  int state = p->proc_state;
  int code = p->exit_code;
  pthread_mutex_unlock (&p->proc_lock);
  pty_unref (p);

  if (rc < 0)
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("error"), scm_from_int (saved_err)));
  if (state == GM_PTY_EXITED)
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("exited"), scm_from_int (code)));
  if (state == GM_PTY_SIGNALED)
    return scm_values (scm_list_2 (scm_from_utf8_symbol ("signaled"), scm_from_int (code)));
  return scm_values (scm_list_2 (scm_from_utf8_symbol ("running"), scm_from_int (0)));
}

struct pty_reap_term_ctx
{
  gm_pty_t *p;
  int timeout_ms;
};

static int
wait_reap_bounded (gm_pty_t *p, int timeout_ms)
{
  int elapsed = 0;
  for (;;)
    {
      int ignored = 0;
      pthread_mutex_lock (&p->proc_lock);
      (void) pty_try_reap_locked (p, -1, &ignored);
      int done = (p->proc_state != GM_PTY_RUNNING);
      pthread_mutex_unlock (&p->proc_lock);
      if (done)
        return 1;
      if (elapsed >= timeout_ms)
        return 0;
      int step = (timeout_ms - elapsed < 5) ? (timeout_ms - elapsed) : 5;
      struct timespec req, rem;
      req.tv_sec = 0;
      req.tv_nsec = (long) step * 1000000L;
      while (nanosleep (&req, &rem) < 0 && errno == EINTR)
        req = rem;
      elapsed += step;
    }
}

static void *
reap_terminate_noguile (void *arg)
{
  struct pty_reap_term_ctx *ctx = (struct pty_reap_term_ctx *) arg;
  gm_pty_t *p = ctx->p;
  int timeout_ms = (ctx->timeout_ms > 0) ? ctx->timeout_ms : 250;

  if (wait_reap_bounded (p, timeout_ms))
    return NULL;

  pthread_mutex_lock (&p->proc_lock);
  if (p->proc_state == GM_PTY_RUNNING && p->pid > 0)
    (void) kill (-p->pid, SIGTERM);
  pthread_mutex_unlock (&p->proc_lock);

  if (wait_reap_bounded (p, timeout_ms))
    return NULL;

  pthread_mutex_lock (&p->proc_lock);
  if (p->proc_state == GM_PTY_RUNNING && p->pid > 0)
    {
      int ignored = 0;
      (void) pty_try_reap_locked (p, -1, &ignored);
    }
  if (p->proc_state == GM_PTY_RUNNING && p->pid > 0)
    {
      (void) kill (-p->pid, SIGKILL);
      int st = 0;
      pid_t r;
      GM_RETRY_EINTR (r, waitpid (p->pid, &st, 0));
      if (r > 0)
        {
          if (WIFEXITED (st))
            {
              p->proc_state = GM_PTY_EXITED;
              p->exit_code = WEXITSTATUS (st);
            }
          else if (WIFSIGNALED (st))
            {
              p->proc_state = GM_PTY_SIGNALED;
              p->exit_code = WTERMSIG (st);
            }
        }
      else if (errno == ECHILD)
        {
          p->proc_state = GM_PTY_LOST;
          p->exit_code = ECHILD;
        }
      else
        {
          p->proc_state = GM_PTY_SIGNALED;
          p->exit_code = SIGKILL;
        }
    }
  pthread_mutex_unlock (&p->proc_lock);
  return NULL;
}

static SCM
gm_pty_reap_terminate_x (SCM s_pty, SCM s_timeout_ms)
{
  scm_assert_foreign_object_type (pty_type, s_pty);
  int timeout_ms = SCM_UNBNDP (s_timeout_ms) ? 250 : scm_to_int (s_timeout_ms);
  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-reap-terminate!");
  if (!p)
    return SCM_BOOL_F;

  struct pty_reap_term_ctx ctx = { p, timeout_ms };
  scm_without_guile (reap_terminate_noguile, &ctx);
  pty_unref (p);
  return SCM_BOOL_T;
}

static SCM
gm_pty_pidfd (SCM s_pty)
{
  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-pidfd");
  int pfd = p ? atomic_load (&p->pidfd) : -1;
  if (p)
    pty_unref (p);
  return scm_from_int (pfd);
}

static SCM
gm_pty_detach_pidfd_x (SCM s_pty)
{
  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-detach-pidfd!");
  int pfd = -1;
  if (p)
    {
      pthread_mutex_lock (&p->proc_lock);
      pfd = pty_detach_pidfd_internal (p);
      pthread_mutex_unlock (&p->proc_lock);
      pty_unref (p);
    }
  return scm_from_int (pfd);
}

static SCM
gm_pty_detach_fd_x (SCM s_pty)
{
  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-detach-fd!");
  int fd = p ? pty_detach_fd_locked (p) : -1;
  if (p)
    pty_unref (p);
  return scm_from_int (fd);
}

static SCM
gm_pty_close_x (SCM s_pty)
{
  gm_pty_t *p = pty_acquire (s_pty, "gm-pty-close!");
  if (!p)
    return scm_from_int (0);

  int fd = pty_detach_fd_locked (p);
  int rc = 0;
  if (fd >= 0 && close (fd) != 0)
    rc = -errno;

  pthread_mutex_lock (&p->proc_lock);
  int ignored = 0;
  (void) pty_try_reap_locked (p, -1, &ignored);
  int pfd = pty_detach_pidfd_internal (p);
  pthread_mutex_unlock (&p->proc_lock);
  if (pfd >= 0 && close (pfd) != 0 && rc == 0)
    rc = -errno;

  reap_abandoned_pids_nb ();
  pty_unref (p);
  return scm_from_int (rc);
}

void
gm_init_pty (void)
{
  if (!pty_type_init)
    {
      pty_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-pty>"),
                                      scm_list_1 (scm_from_utf8_symbol ("handle")),
                                      pty_finalizer));
      scm_gc_register_root (&pty_type);
      pty_type_init = 1;
    }

  GM_DEF_GSUBR ("gm-pty-spawn", 5, 0, 0, gm_pty_spawn);
  GM_DEF_GSUBR ("gm-pty?", 1, 0, 0, gm_pty_p);
  GM_DEF_GSUBR ("gm-pty-fd", 1, 0, 0, gm_pty_fd);
  GM_DEF_GSUBR ("gm-pty-pid", 1, 0, 0, gm_pty_pid);
  GM_DEF_GSUBR ("gm-pty-resize!", 3, 2, 0, gm_pty_resize_x);
  GM_DEF_GSUBR ("gm-pty-read!", 2, 2, 0, gm_pty_read_x);
  GM_DEF_GSUBR ("gm-pty-write!", 2, 2, 0, gm_pty_write_x);
  GM_DEF_GSUBR ("gm-pty-kill!", 2, 2, 0, gm_pty_kill_x);
  GM_DEF_GSUBR ("gm-pty-waitpid", 1, 1, 0, gm_pty_waitpid);
  GM_DEF_GSUBR ("gm-pty-reap-terminate!", 1, 1, 0, gm_pty_reap_terminate_x);
  GM_DEF_GSUBR ("gm-pty-pidfd", 1, 0, 0, gm_pty_pidfd);
  GM_DEF_GSUBR ("gm-pty-detach-pidfd!", 1, 0, 0, gm_pty_detach_pidfd_x);
  GM_DEF_GSUBR ("gm-pty-detach-fd!", 1, 0, 0, gm_pty_detach_fd_x);
  GM_DEF_GSUBR ("gm-pty-close!", 1, 0, 0, gm_pty_close_x);
}
