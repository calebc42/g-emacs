/* guixmacs --- Native C11 ELF launcher (triggers Guix etc/ld.so.cache)
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "kernel.h"

#include <errno.h>
#include <fcntl.h>
#include <langinfo.h>
#include <libguile.h>
#include <libguile/loader.h>
#include <limits.h>
#include <locale.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <unistd.h>

#ifndef GUIXMACS_GUILE_EFF_VER
#define GUIXMACS_GUILE_EFF_VER "3.0"
#endif

#ifndef GUIXMACS_BAKED_LOAD_PATH
#define GUIXMACS_BAKED_LOAD_PATH ""
#endif

#ifndef GUIXMACS_BAKED_COMPILED_PATH
#define GUIXMACS_BAKED_COMPILED_PATH ""
#endif

#ifndef GUIXMACS_BAKED_TS_GRAMMAR_PATHS
#define GUIXMACS_BAKED_TS_GRAMMAR_PATHS ""
#endif

static int
is_dev_mode (void)
{
  const char *dev_mode = getenv ("GUIXMACS_DEV");
  return (dev_mode && dev_mode[0] != '\0' && strcmp (dev_mode, "0") != 0);
}

static void
merge_env_path (const char *var, const char *baked, int prepend)
{
  if (!baked || baked[0] == '\0')
    return;
  const char *existing = getenv (var);
  if (!existing || existing[0] == '\0')
    {
      setenv (var, baked, 1);
      return;
    }
  size_t blen = strlen (baked);
  size_t elen = strlen (existing);
  if (blen > SIZE_MAX - 2U || elen > SIZE_MAX - blen - 2U)
    return;
  size_t len = blen + 1U + elen + 1U;
  char *combined = (char *) malloc (len);
  if (!combined)
    return;
  if (prepend)
    snprintf (combined, len, "%s:%s", baked, existing);
  else
    snprintf (combined, len, "%s:%s", existing, baked);
  setenv (var, combined, 1);
  free (combined);
}

static int
resolve_core_go (char *buf, size_t cap)
{
  const char *override = getenv ("GUIXMACS_CORE_GO");
  if (override && override[0] != '\0')
    {
      int n = snprintf (buf, cap, "%s", override);
      return (n > 0 && (size_t) n < cap);
    }

  char exe[PATH_MAX];
  ssize_t nread = readlink ("/proc/self/exe", exe, sizeof (exe) - 1);
  if (nread <= 0 || (size_t) nread >= sizeof (exe) - 1U)
    return 0;
  exe[nread] = '\0';

  /* Strip /guixmacs and /bin -> <prefix>/lib/guixmacs/core.go */
  char *slash = strrchr (exe, '/');
  if (!slash)
    return 0;
  *slash = '\0';
  slash = strrchr (exe, '/');
  if (!slash)
    return 0;
  *slash = '\0';

  int n = snprintf (buf, cap, "%s/lib/guixmacs/core.go", exe);
  return (n > 0 && (size_t) n < cap);
}

static void
gm_ext_init (void *unused)
{
  (void) unused;
  scm_init_guixmacs_kernel ();
}

static void
close_fd_unwind (void *data)
{
  int *fdp = (int *) data;
  if (*fdp >= 0)
    {
      close (*fdp);
      *fdp = -1;
    }
}

static void
inner_main (void *closure, int argc, char **argv)
{
  (void) closure;

  scm_c_register_extension ("libguixmacs-kernel",
                            "scm_init_guixmacs_kernel",
                            gm_ext_init, NULL);

  int skip_core_go = is_dev_mode ();
  int loaded_boot = 0;

  if (!skip_core_go)
    {
      char core_path[PATH_MAX];
      if (resolve_core_go (core_path, sizeof (core_path)))
        {
          int core_fd = open (core_path, O_RDONLY | O_CLOEXEC);
          if (core_fd >= 0)
            {
              char fd_path[64];
              snprintf (fd_path, sizeof (fd_path), "/proc/self/fd/%d", core_fd);
              scm_dynwind_begin (0);
              scm_dynwind_unwind_handler (close_fd_unwind, &core_fd, SCM_F_WIND_EXPLICITLY);
              SCM thunk = scm_load_thunk_from_file (scm_from_latin1_string (fd_path));
              scm_dynwind_end ();
              scm_call_0 (thunk);
              loaded_boot = 1;
            }
        }
    }

  if (loaded_boot || skip_core_go)
    {
      SCM mod = scm_c_resolve_module ("guixmacs boot");
      SCM var = scm_module_variable (mod, scm_from_utf8_symbol ("guixmacs-main"));
      if (scm_is_true (var) && scm_is_true (scm_variable_bound_p (var)))
        {
          SCM res = scm_call_1 (scm_variable_ref (var), scm_program_arguments ());
          int status = scm_is_signed_integer (res, INT_MIN, INT_MAX) ? scm_to_int (res) : 0;
          exit (status);
        }
    }

  /* Minimal fallback when core.go is not yet built (Component 3 standalone). */
  if (argc >= 2 && strcmp (argv[1], "--version") == 0)
    {
      printf ("guixmacs %s (Guile %s, %s)\n",
              GUIXMACS_VERSION,
              GUIXMACS_GUILE_EFF_VER,
              GUIXMACS_WHIPPET ? "whippet" : "bdw-gc");
      exit (0);
    }

  if (argc >= 3 && strcmp (argv[1], "--eval") == 0)
    {
      scm_c_eval_string (argv[2]);
      exit (0);
    }

  if (argc >= 3 && strcmp (argv[1], "--run-script") == 0)
    {
      scm_set_program_arguments (argc - 2, argv + 2, argv[2]);
      scm_c_primitive_load (argv[2]);
      exit (0);
    }

  fprintf (stderr, "guixmacs %s: core.go not found (use --version, --eval, or --run-script)\n",
           GUIXMACS_VERSION);
  exit (2);
}

static int
is_oneshot_cli_mode (int argc, char **argv)
{
  if (argc != 2)
    return 0;
  return (strcmp (argv[1], "--version") == 0
          || strcmp (argv[1], "--info") == 0
          || strcmp (argv[1], "--help") == 0
          || strcmp (argv[1], "-h") == 0
          || strcmp (argv[1], "--boot-probe") == 0
          || strcmp (argv[1], "--boot-probe=verbose") == 0);
}

static void
block_process_signals (int argc, char **argv)
{
  /* Block signalfd-managed signals BEFORE scm_boot_guile spawns GC/background
     threads so every thread in the process inherits the blocked mask.
     Never block SIGPWR or SIGXCPU (used by BDW-GC / Fibers preemption). */
  sigset_t mask;
  sigemptyset (&mask);
  sigaddset (&mask, SIGWINCH);
  sigaddset (&mask, SIGCHLD);
  sigaddset (&mask, SIGUSR1);
  sigaddset (&mask, SIGUSR2);
  if (!is_oneshot_cli_mode (argc, argv))
    {
      sigaddset (&mask, SIGINT);
      sigaddset (&mask, SIGTERM);
      sigaddset (&mask, SIGHUP);
    }
  (void) pthread_sigmask (SIG_BLOCK, &mask, NULL);
}

static void
init_process_locale (void)
{
  const char *loc = setlocale (LC_ALL, "");
  const char *codeset = loc ? nl_langinfo (CODESET) : NULL;
  if (!codeset
      || (strcasecmp (codeset, "UTF-8") != 0
          && strcasecmp (codeset, "UTF8") != 0))
    {
      (void) setlocale (LC_CTYPE, "C.UTF-8");
    }
  (void) setlocale (LC_NUMERIC, "C");
}

static void
sanitize_stdio_fds (void)
{
  for (int fd = 0; fd <= 2; fd++)
    {
      if (fcntl (fd, F_GETFD) < 0 && errno == EBADF)
        {
          int flags = (fd == STDIN_FILENO) ? O_RDONLY : O_WRONLY;
          int nfd = open ("/dev/null", flags);
          if (nfd < 0)
            _exit (127);
          if (nfd != fd)
            {
              if (dup2 (nfd, fd) < 0)
                _exit (127);
              close (nfd);
            }
        }
    }
}

int
main (int argc, char **argv)
{
  sanitize_stdio_fds ();
  init_process_locale ();
  block_process_signals (argc, argv);
  gm_kernel_set_raw_argv (argc, argv);

  setenv ("GUILE_AUTO_COMPILE", "0", 0);
#if GUIXMACS_WHIPPET
  setenv ("GUILE_GC_OPTIONS",
          "heap-size-policy=growable,heap-size=32m,heap-expansiveness=2.5", 0);
#endif
  int prepend_baked = !is_dev_mode ();
  merge_env_path ("GUILE_LOAD_PATH", GUIXMACS_BAKED_LOAD_PATH, prepend_baked);
  merge_env_path ("GUILE_LOAD_COMPILED_PATH", GUIXMACS_BAKED_COMPILED_PATH, prepend_baked);
  merge_env_path ("TS_GRAMMAR_PATHS", GUIXMACS_BAKED_TS_GRAMMAR_PATHS, prepend_baked);

  if (!is_oneshot_cli_mode (argc, argv))
    (void) gm_signal_watchdog_start ();

  scm_boot_guile (argc, argv, inner_main, NULL);
  return 0;
}
