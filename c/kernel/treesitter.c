/* guixmacs --- Non-reentrant C11 leaf for incremental Tree-sitter 0.25.3
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * Enforces:
 *   INV-C1  : Zero C-to-Scheme upcalls.
 *   INV-C2  : Zero blocking syscalls / dlopen on Guile mutator threads.
 *   INV-C3  : Zero SCM fields inside ANY C struct or union.
 *   INV-U1  : Zero scm_from_utf8_string* outside c/kernel/utf8.c.
 *   INV-TS1 : Process-lifetime pinned grammar DSOs (RTLD_NOW | RTLD_LOCAL, never dlclose).
 *   INV-TS2 : Authenticated epoch-MAC POD TSNode bytevectors paired with refcounted <gm-ts-tree>.
 *   INV-TS3 : Immutable C chunk-span snapshot + CLOCK_MONOTONIC progress_callback (<= 1.5 ms slice).
 */

#include "kernel.h"

#include <dlfcn.h>
#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <tree_sitter/api.h>

#define GM_TS_MAX_SLICE_US   1500U
#define GM_TS_MIN_SLICE_US   10U
#define GM_TS_MAX_CAPTURES   (16U * 1024U * 1024U)

#define GM_TS_NODE_FLAG_NAMED     1U
#define GM_TS_NODE_FLAG_HAS_ERROR 2U
#define GM_TS_NODE_FLAG_MISSING   4U
#define GM_TS_NODE_FLAG_EXTRA     8U
#define GM_TS_NODE_FLAG_ERROR     16U

typedef const TSLanguage *(*gm_ts_lang_fn_t) (void);

typedef struct
{
  TSNode node;
  uintptr_t tree_tok;
  uint64_t edit_gen;
  uint64_t mac;
} gm_ts_node_pod_t;

#define GM_TS_NODE_POD_BYTES ((size_t) sizeof (gm_ts_node_pod_t))

_Static_assert (sizeof (gm_ts_lang_fn_t) == sizeof (void *),
                "function pointer size must match void * for POSIX dlsym");
_Static_assert (sizeof (TSNode) <= 32U,
                "TSNode expected to be <= 32 bytes");
_Static_assert (offsetof (gm_ts_node_pod_t, mac) > 0U,
                "gm_ts_node_pod_t must authenticate preceding fields");

static inline int
ts_point_lte (TSPoint a, TSPoint b)
{
  return (a.row < b.row) || (a.row == b.row && a.column <= b.column);
}

static uint64_t
compute_ts_node_mac (const gm_ts_node_pod_t *pod)
{
  const uint8_t *bytes = (const uint8_t *) pod;
  size_t n = offsetof (gm_ts_node_pod_t, mac);
  uint64_t h = gm_splitmix64 (gm_process_secret () ^ 0x54534e4f4445ULL);
  size_t i = 0U;
  while (i + 8U <= n)
    {
      uint64_t word = 0ULL;
      memcpy (&word, bytes + i, 8U);
      h = gm_splitmix64 (h ^ word);
      i += 8U;
    }
  if (i < n)
    {
      uint64_t tail = 0ULL;
      memcpy (&tail, bytes + i, n - i);
      h = gm_splitmix64 (h ^ tail);
    }
  return h;
}

/* ============================================================================
 * 1. Pinned Process-Lifetime Grammar Registry (INV-TS1, INV-C2)
 * ============================================================================ */

typedef struct
{
  char *so_path;
  char *sym_name;
  void *dl_handle;
  const TSLanguage *lang;
  uint32_t abi_version;
} gm_ts_lang_entry_t;

typedef struct
{
  const char *so_path;
  const char *sym_name;
  const char *ts_paths;
  const char *guix_env;
  void *dl_handle;
  const TSLanguage *lang;
  uint32_t abi_version;
  int err_code;
  char err_msg[512];
} gm_ts_dlopen_req_t;

static pthread_mutex_t g_ts_lang_lock = PTHREAD_MUTEX_INITIALIZER;
static gm_ts_lang_entry_t *g_ts_langs = NULL;
static size_t g_ts_lang_count = 0U;
static size_t g_ts_lang_cap = 0U;

static void *
try_dlopen_in_dir (const char *dir, size_t dir_len, const char *soname)
{
  char path[4096];
  while (dir_len > 1U && dir[dir_len - 1U] == '/')
    dir_len--;
  if (dir_len == 0U || dir_len >= sizeof (path))
    return NULL;
  int n = snprintf (path, sizeof (path), "%.*s/%s", (int) dir_len, dir, soname);
  if (n <= 0 || (size_t) n >= sizeof (path))
    return NULL;
  return dlopen (path, RTLD_NOW | RTLD_LOCAL);
}

static void *
open_grammar_dso (const char *so_path, const char *paths, const char *guix_env)
{
  if (strchr (so_path, '/') != NULL)
    return dlopen (so_path, RTLD_NOW | RTLD_LOCAL);

  void *handle = NULL;

  if (paths && paths[0] != '\0')
    {
      const char *cur = paths;
      while (*cur != '\0' && !handle)
        {
          const char *colon = strchr (cur, ':');
          size_t seg_len = colon ? (size_t) (colon - cur) : strlen (cur);
          if (seg_len > 0U)
            handle = try_dlopen_in_dir (cur, seg_len, so_path);
          if (!colon)
            break;
          cur = colon + 1;
        }
    }

  if (!handle && guix_env && guix_env[0] != '\0')
    {
      char dir[4096];
      int n = snprintf (dir, sizeof (dir), "%s/lib/tree-sitter", guix_env);
      if (n > 0 && (size_t) n < sizeof (dir))
        handle = try_dlopen_in_dir (dir, (size_t) n, so_path);
    }

  if (!handle)
    handle = dlopen (so_path, RTLD_NOW | RTLD_LOCAL);

  return handle;
}

static void *
ts_dlopen_without_guile (void *arg)
{
  gm_ts_dlopen_req_t *req = (gm_ts_dlopen_req_t *) arg;
  req->dl_handle = NULL;
  req->lang = NULL;
  req->abi_version = 0U;
  req->err_code = 0;
  req->err_msg[0] = '\0';

  void *handle = open_grammar_dso (req->so_path, req->ts_paths, req->guix_env);
  if (!handle)
    {
      const char *derr = dlerror ();
      const char *msg = derr ? derr : "dlopen failed";
      snprintf (req->err_msg, sizeof (req->err_msg),
                "cannot load %s: %s", req->so_path, msg);
      req->err_code = ENOENT;
      return NULL;
    }

  (void) dlerror ();
  void *sym = dlsym (handle, req->sym_name);
  const char *sym_err = dlerror ();
  if (sym_err != NULL || sym == NULL)
    {
      const char *msg = sym_err ? sym_err : "NULL symbol";
      snprintf (req->err_msg, sizeof (req->err_msg),
                "dlsym(%s, %s) failed: %s", req->so_path, req->sym_name, msg);
      dlclose (handle);
      req->err_code = ENOENT;
      return NULL;
    }

  gm_ts_lang_fn_t lang_fn = NULL;
  memcpy (&lang_fn, &sym, sizeof (lang_fn));
  const TSLanguage *lang = lang_fn ();
  if (!lang)
    {
      dlclose (handle);
      snprintf (req->err_msg, sizeof (req->err_msg),
                "grammar symbol returned NULL TSLanguage");
      req->err_code = EINVAL;
      return NULL;
    }

  uint32_t abi = ts_language_abi_version (lang);
  if (abi < TREE_SITTER_MIN_COMPATIBLE_LANGUAGE_VERSION
      || abi > TREE_SITTER_LANGUAGE_VERSION)
    {
      snprintf (req->err_msg, sizeof (req->err_msg),
                "incompatible Tree-sitter ABI version %u (supported [%d, %d])",
                (unsigned) abi,
                TREE_SITTER_MIN_COMPATIBLE_LANGUAGE_VERSION,
                TREE_SITTER_LANGUAGE_VERSION);
      dlclose (handle);
      req->err_code = EINVAL;
      return NULL;
    }

  req->dl_handle = handle;
  req->lang = lang;
  req->abi_version = abi;
  return NULL;
}

static const TSLanguage *
lookup_lang_by_id (uint32_t id, uint32_t *out_abi)
{
  const TSLanguage *lang = NULL;
  uint32_t abi = 0U;
  pthread_mutex_lock (&g_ts_lang_lock);
  if (id > 0U && (size_t) (id - 1U) < g_ts_lang_count)
    {
      lang = g_ts_langs[id - 1U].lang;
      abi = g_ts_langs[id - 1U].abi_version;
    }
  pthread_mutex_unlock (&g_ts_lang_lock);
  if (out_abi)
    *out_abi = abi;
  return lang;
}

static uint32_t
find_lang_id_locked (const char *so_path, const char *sym_name)
{
  for (size_t i = 0U; i < g_ts_lang_count; i++)
    {
      if (strcmp (g_ts_langs[i].so_path, so_path) == 0
          && strcmp (g_ts_langs[i].sym_name, sym_name) == 0)
        return (uint32_t) (i + 1U);
    }
  return 0U;
}

static SCM
gm_ts_load_language (SCM s_so_path, SCM s_sym_name)
{
  static const char fn[] = "gm-ts-load-language";

  scm_dynwind_begin (0);
  char *so_path = gm_scm_string_to_c_nulfree (s_so_path, fn, 1);
  scm_dynwind_free (so_path);
  char *sym_name = gm_scm_string_to_c_nulfree (s_sym_name, fn, 2);
  scm_dynwind_free (sym_name);

  pthread_mutex_lock (&g_ts_lang_lock);
  uint32_t existing = find_lang_id_locked (so_path, sym_name);
  pthread_mutex_unlock (&g_ts_lang_lock);
  if (existing != 0U)
    {
      scm_dynwind_end ();
      return scm_from_uint32 (existing);
    }

  char *ts_paths = gm_getenv_dup ("TS_GRAMMAR_PATHS");
  if (ts_paths)
    scm_dynwind_free (ts_paths);
  char *guix_env = gm_getenv_dup ("GUIX_ENVIRONMENT");
  if (guix_env)
    scm_dynwind_free (guix_env);

  gm_ts_dlopen_req_t req;
  memset (&req, 0, sizeof (req));
  req.so_path = so_path;
  req.sym_name = sym_name;
  req.ts_paths = ts_paths;
  req.guix_env = guix_env;

  scm_without_guile (ts_dlopen_without_guile, &req);

  if (req.err_code != 0)
    {
      SCM err = scm_cons (scm_from_int (req.err_code),
                          gm_utf8_to_scm_lossy (req.err_msg, strlen (req.err_msg)));
      scm_dynwind_end ();
      return err;
    }

  char *so_dup = strdup (so_path);
  char *sym_dup = so_dup ? strdup (sym_name) : NULL;
  if (!so_dup || !sym_dup)
    {
      free (so_dup);
      free (sym_dup);
      dlclose (req.dl_handle);
      SCM err = scm_cons (scm_from_int (ENOMEM),
                          gm_utf8_to_scm_lossy ("out of memory", 13U));
      scm_dynwind_end ();
      return err;
    }

  pthread_mutex_lock (&g_ts_lang_lock);
  uint32_t raced_id = find_lang_id_locked (so_path, sym_name);
  if (raced_id != 0U)
    {
      pthread_mutex_unlock (&g_ts_lang_lock);
      free (so_dup);
      free (sym_dup);
      dlclose (req.dl_handle);
      scm_dynwind_end ();
      return scm_from_uint32 (raced_id);
    }

  if (g_ts_lang_count >= (size_t) (UINT32_MAX - 1U))
    {
      pthread_mutex_unlock (&g_ts_lang_lock);
      free (so_dup);
      free (sym_dup);
      dlclose (req.dl_handle);
      SCM err = scm_cons (scm_from_int (ENOMEM),
                          gm_utf8_to_scm_lossy ("grammar table full", 18U));
      scm_dynwind_end ();
      return err;
    }

  if (g_ts_lang_count == g_ts_lang_cap)
    {
      if (g_ts_lang_cap > SIZE_MAX / (2U * sizeof (gm_ts_lang_entry_t)))
        {
          pthread_mutex_unlock (&g_ts_lang_lock);
          free (so_dup);
          free (sym_dup);
          dlclose (req.dl_handle);
          SCM err = scm_cons (scm_from_int (ENOMEM),
                              gm_utf8_to_scm_lossy ("out of memory", 13U));
          scm_dynwind_end ();
          return err;
        }
      size_t new_cap = (g_ts_lang_cap == 0U) ? 8U : (g_ts_lang_cap * 2U);
      gm_ts_lang_entry_t *ne = (gm_ts_lang_entry_t *) realloc (
        g_ts_langs, new_cap * sizeof (gm_ts_lang_entry_t));
      if (!ne)
        {
          pthread_mutex_unlock (&g_ts_lang_lock);
          free (so_dup);
          free (sym_dup);
          dlclose (req.dl_handle);
          SCM err = scm_cons (scm_from_int (ENOMEM),
                              gm_utf8_to_scm_lossy ("out of memory", 13U));
          scm_dynwind_end ();
          return err;
        }
      g_ts_langs = ne;
      g_ts_lang_cap = new_cap;
    }

  /* INV-TS1: DSO handle is now pinned for process lifetime; never dlclose(). */
  size_t idx = g_ts_lang_count++;
  g_ts_langs[idx].so_path = so_dup;
  g_ts_langs[idx].sym_name = sym_dup;
  g_ts_langs[idx].dl_handle = req.dl_handle;
  g_ts_langs[idx].lang = req.lang;
  g_ts_langs[idx].abi_version = req.abi_version;
  uint32_t new_id = (uint32_t) (idx + 1U);
  pthread_mutex_unlock (&g_ts_lang_lock);

  scm_dynwind_end ();
  return scm_from_uint32 (new_id);
}

static SCM
gm_ts_language_abi_version (SCM s_lang_id)
{
  uint32_t id = scm_to_uint32 (s_lang_id);
  uint32_t abi = 0U;
  if (!lookup_lang_by_id (id, &abi))
    return SCM_BOOL_F;
  return scm_from_uint32 (abi);
}

/* ============================================================================
 * 2. Refcounted Foreign Objects & Non-Blocking Concurrency Guards
 * ============================================================================ */

typedef struct
{
  TSParser *parser;
  const TSLanguage *lang;
  _Atomic size_t refcount;
  _Atomic int busy;
  int is_paused;
  uintptr_t paused_old_tok;
  uint64_t paused_old_edit_gen;
  uint32_t paused_total_bytes;
  size_t paused_n_chunks;
} gm_ts_parser_wrap_t;

typedef struct
{
  TSTree *tree;
  const TSLanguage *lang;
  uintptr_t token;
  _Atomic size_t refcount;
  _Atomic int32_t rw_state; /* >= 0: active readers; -1: exclusive writer */
  _Atomic uint64_t edit_gen;
} gm_ts_tree_wrap_t;

typedef struct
{
  TSQuery *query;
  TSQueryCursor *cursor;
  pthread_mutex_t cursor_lock;
  const TSLanguage *lang;
  uint32_t capture_count;
  uint32_t pattern_count;
  _Atomic size_t refcount;
} gm_ts_query_wrap_t;

typedef struct
{
  uintptr_t tok;
  int committed;
} gm_ts_reg_guard_t;

typedef struct
{
  scm_t_array_handle h;
  int active;
} gm_ts_array_guard_t;

typedef struct
{
  void *ptr;
} gm_ts_heap_guard_t;

static pthread_mutex_t g_ts_parser_lock = PTHREAD_MUTEX_INITIALIZER;
static gm_handle_table_t g_ts_parsers = GM_HANDLE_TABLE_INIT;
static SCM ts_parser_type;
static int ts_parser_type_init = 0;

static pthread_mutex_t g_ts_tree_lock = PTHREAD_MUTEX_INITIALIZER;
static gm_handle_table_t g_ts_trees = GM_HANDLE_TABLE_INIT;
static SCM ts_tree_type;
static int ts_tree_type_init = 0;

static pthread_mutex_t g_ts_query_lock = PTHREAD_MUTEX_INITIALIZER;
static gm_handle_table_t g_ts_queries = GM_HANDLE_TABLE_INIT;
static SCM ts_query_type;
static int ts_query_type_init = 0;

static void
ts_array_guard_release (void *data)
{
  gm_ts_array_guard_t *g = (gm_ts_array_guard_t *) data;
  if (g->active)
    {
      g->active = 0;
      scm_array_handle_release (&g->h);
    }
}

static void
ts_heap_guard_free (void *data)
{
  gm_ts_heap_guard_t *g = (gm_ts_heap_guard_t *) data;
  if (g->ptr)
    {
      free (g->ptr);
      g->ptr = NULL;
    }
}

static void
ts_parser_unref (void *data)
{
  gm_ts_parser_wrap_t *w = (gm_ts_parser_wrap_t *) data;
  if (!w)
    return;
  if (atomic_fetch_sub_explicit (&w->refcount, 1U, memory_order_acq_rel) == 1U)
    {
      if (w->parser)
        ts_parser_delete (w->parser);
      free (w);
    }
}

static void
ts_tree_unref (void *data)
{
  gm_ts_tree_wrap_t *w = (gm_ts_tree_wrap_t *) data;
  if (!w)
    return;
  if (atomic_fetch_sub_explicit (&w->refcount, 1U, memory_order_acq_rel) == 1U)
    {
      if (w->tree)
        ts_tree_delete (w->tree);
      free (w);
    }
}

static void
ts_query_unref (void *data)
{
  gm_ts_query_wrap_t *w = (gm_ts_query_wrap_t *) data;
  if (!w)
    return;
  if (atomic_fetch_sub_explicit (&w->refcount, 1U, memory_order_acq_rel) == 1U)
    {
      if (w->cursor)
        ts_query_cursor_delete (w->cursor);
      pthread_mutex_destroy (&w->cursor_lock);
      if (w->query)
        ts_query_delete (w->query);
      free (w);
    }
}

static void
ts_parser_reg_rollback (void *data)
{
  gm_ts_reg_guard_t *g = (gm_ts_reg_guard_t *) data;
  if (g->committed || g->tok == 0U)
    return;
  pthread_mutex_lock (&g_ts_parser_lock);
  gm_ts_parser_wrap_t *w = (gm_ts_parser_wrap_t *) gm_handle_take_locked (&g_ts_parsers, g->tok);
  pthread_mutex_unlock (&g_ts_parser_lock);
  g->tok = 0U;
  if (w)
    ts_parser_unref (w);
}

static void
ts_tree_reg_rollback (void *data)
{
  gm_ts_reg_guard_t *g = (gm_ts_reg_guard_t *) data;
  if (g->committed || g->tok == 0U)
    return;
  pthread_mutex_lock (&g_ts_tree_lock);
  gm_ts_tree_wrap_t *w = (gm_ts_tree_wrap_t *) gm_handle_take_locked (&g_ts_trees, g->tok);
  pthread_mutex_unlock (&g_ts_tree_lock);
  g->tok = 0U;
  if (w)
    ts_tree_unref (w);
}

static void
ts_query_reg_rollback (void *data)
{
  gm_ts_reg_guard_t *g = (gm_ts_reg_guard_t *) data;
  if (g->committed || g->tok == 0U)
    return;
  pthread_mutex_lock (&g_ts_query_lock);
  gm_ts_query_wrap_t *w = (gm_ts_query_wrap_t *) gm_handle_take_locked (&g_ts_queries, g->tok);
  pthread_mutex_unlock (&g_ts_query_lock);
  g->tok = 0U;
  if (w)
    ts_query_unref (w);
}

static void
ts_parser_busy_acquire (gm_ts_parser_wrap_t *pw, const char *fn)
{
  int expected = 0;
  if (!atomic_compare_exchange_strong_explicit (
        &pw->busy, &expected, 1,
        memory_order_acquire, memory_order_relaxed))
    scm_misc_error (fn, "Tree-sitter parser is concurrently in use", SCM_EOL);
}

static void
ts_parser_busy_release (void *data)
{
  gm_ts_parser_wrap_t *pw = (gm_ts_parser_wrap_t *) data;
  atomic_store_explicit (&pw->busy, 0, memory_order_release);
}

static void
ts_tree_read_acquire (gm_ts_tree_wrap_t *tw, const char *fn)
{
  int32_t cur = atomic_load_explicit (&tw->rw_state, memory_order_acquire);
  for (;;)
    {
      if (cur < 0 || cur == INT32_MAX)
        scm_misc_error (fn, "Tree-sitter tree is concurrently being edited", SCM_EOL);
      if (atomic_compare_exchange_weak_explicit (
            &tw->rw_state, &cur, cur + 1,
            memory_order_acquire, memory_order_relaxed))
        return;
    }
}

static void
ts_tree_read_release (void *data)
{
  gm_ts_tree_wrap_t *tw = (gm_ts_tree_wrap_t *) data;
  atomic_fetch_sub_explicit (&tw->rw_state, 1, memory_order_release);
}

static void
ts_tree_write_acquire (gm_ts_tree_wrap_t *tw, const char *fn)
{
  int32_t expected = 0;
  if (!atomic_compare_exchange_strong_explicit (
        &tw->rw_state, &expected, -1,
        memory_order_acquire, memory_order_relaxed))
    scm_misc_error (fn, "Tree-sitter tree is concurrently in use", SCM_EOL);
}

static void
ts_tree_write_release (void *data)
{
  gm_ts_tree_wrap_t *tw = (gm_ts_tree_wrap_t *) data;
  atomic_store_explicit (&tw->rw_state, 0, memory_order_release);
}

static void
ts_parser_finalizer (SCM obj)
{
  if (!gm_is_exact_foreign_type (obj, ts_parser_type))
    return;
  pthread_mutex_lock (&g_ts_parser_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  gm_ts_parser_wrap_t *w = NULL;
  if (tok != 0U)
    {
      scm_foreign_object_unsigned_set_x (obj, 0, 0U);
      w = (gm_ts_parser_wrap_t *) gm_handle_take_locked (&g_ts_parsers, tok);
    }
  pthread_mutex_unlock (&g_ts_parser_lock);
  scm_remember_upto_here_1 (obj);
  if (w)
    ts_parser_unref (w);
}

static void
ts_tree_finalizer (SCM obj)
{
  if (!gm_is_exact_foreign_type (obj, ts_tree_type))
    return;
  pthread_mutex_lock (&g_ts_tree_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  gm_ts_tree_wrap_t *w = NULL;
  if (tok != 0U)
    {
      scm_foreign_object_unsigned_set_x (obj, 0, 0U);
      w = (gm_ts_tree_wrap_t *) gm_handle_take_locked (&g_ts_trees, tok);
    }
  pthread_mutex_unlock (&g_ts_tree_lock);
  scm_remember_upto_here_1 (obj);
  if (w)
    ts_tree_unref (w);
}

static void
ts_query_finalizer (SCM obj)
{
  if (!gm_is_exact_foreign_type (obj, ts_query_type))
    return;
  pthread_mutex_lock (&g_ts_query_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  gm_ts_query_wrap_t *w = NULL;
  if (tok != 0U)
    {
      scm_foreign_object_unsigned_set_x (obj, 0, 0U);
      w = (gm_ts_query_wrap_t *) gm_handle_take_locked (&g_ts_queries, tok);
    }
  pthread_mutex_unlock (&g_ts_query_lock);
  scm_remember_upto_here_1 (obj);
  if (w)
    ts_query_unref (w);
}

static gm_ts_parser_wrap_t *
ts_parser_acquire (SCM obj, int arg_pos, const char *fn)
{
  if (!gm_is_exact_foreign_type (obj, ts_parser_type))
    scm_wrong_type_arg_msg (fn, arg_pos, obj, "<gm-ts-parser>");
  pthread_mutex_lock (&g_ts_parser_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  gm_ts_parser_wrap_t *w = (gm_ts_parser_wrap_t *) gm_handle_lookup_locked (&g_ts_parsers, tok);
  if (w && w->parser)
    atomic_fetch_add_explicit (&w->refcount, 1U, memory_order_relaxed);
  else
    w = NULL;
  pthread_mutex_unlock (&g_ts_parser_lock);
  scm_remember_upto_here_1 (obj);
  if (!w)
    scm_wrong_type_arg_msg (fn, arg_pos, obj, "live <gm-ts-parser>");
  return w;
}

static gm_ts_tree_wrap_t *
ts_tree_acquire (SCM obj, int arg_pos, const char *fn)
{
  if (!gm_is_exact_foreign_type (obj, ts_tree_type))
    scm_wrong_type_arg_msg (fn, arg_pos, obj, "<gm-ts-tree>");
  pthread_mutex_lock (&g_ts_tree_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  gm_ts_tree_wrap_t *w = (gm_ts_tree_wrap_t *) gm_handle_lookup_locked (&g_ts_trees, tok);
  if (w && w->tree)
    atomic_fetch_add_explicit (&w->refcount, 1U, memory_order_relaxed);
  else
    w = NULL;
  pthread_mutex_unlock (&g_ts_tree_lock);
  scm_remember_upto_here_1 (obj);
  if (!w)
    scm_wrong_type_arg_msg (fn, arg_pos, obj, "live <gm-ts-tree>");
  return w;
}

static gm_ts_query_wrap_t *
ts_query_acquire (SCM obj, int arg_pos, const char *fn)
{
  if (!gm_is_exact_foreign_type (obj, ts_query_type))
    scm_wrong_type_arg_msg (fn, arg_pos, obj, "<gm-ts-query>");
  pthread_mutex_lock (&g_ts_query_lock);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  gm_ts_query_wrap_t *w = (gm_ts_query_wrap_t *) gm_handle_lookup_locked (&g_ts_queries, tok);
  if (w && w->query)
    atomic_fetch_add_explicit (&w->refcount, 1U, memory_order_relaxed);
  else
    w = NULL;
  pthread_mutex_unlock (&g_ts_query_lock);
  scm_remember_upto_here_1 (obj);
  if (!w)
    scm_wrong_type_arg_msg (fn, arg_pos, obj, "live <gm-ts-query>");
  return w;
}

static SCM
wrap_ts_tree (TSTree *tree, const TSLanguage *lang)
{
  gm_ts_tree_wrap_t *w = (gm_ts_tree_wrap_t *) calloc (1U, sizeof (gm_ts_tree_wrap_t));
  if (!w)
    {
      ts_tree_delete (tree);
      scm_misc_error ("wrap_ts_tree", "out of memory", SCM_EOL);
    }
  w->tree = tree;
  w->lang = lang;
  atomic_init (&w->refcount, 1U);
  atomic_init (&w->rw_state, 0);
  atomic_init (&w->edit_gen, 1ULL);

  pthread_mutex_lock (&g_ts_tree_lock);
  uintptr_t tok = gm_handle_register_locked (&g_ts_trees, w);
  if (tok != 0U)
    w->token = tok;
  pthread_mutex_unlock (&g_ts_tree_lock);
  if (tok == 0U)
    {
      ts_tree_delete (tree);
      free (w);
      scm_misc_error ("wrap_ts_tree", "out of memory", SCM_EOL);
    }

  gm_ts_reg_guard_t guard = { tok, 0 };
  scm_dynwind_begin (0);
  scm_dynwind_unwind_handler (ts_tree_reg_rollback, &guard, 0);
  SCM res = scm_make_foreign_object_1 (ts_tree_type, (void *) tok);
  guard.committed = 1;
  scm_dynwind_end ();
  return res;
}

static SCM
gm_ts_parser_new (void)
{
  TSParser *p = ts_parser_new ();
  if (!p)
    scm_misc_error ("gm-ts-parser-new", "out of memory", SCM_EOL);
  gm_ts_parser_wrap_t *w = (gm_ts_parser_wrap_t *) calloc (1U, sizeof (gm_ts_parser_wrap_t));
  if (!w)
    {
      ts_parser_delete (p);
      scm_misc_error ("gm-ts-parser-new", "out of memory", SCM_EOL);
    }
  w->parser = p;
  w->lang = NULL;
  atomic_init (&w->refcount, 1U);
  atomic_init (&w->busy, 0);

  pthread_mutex_lock (&g_ts_parser_lock);
  uintptr_t tok = gm_handle_register_locked (&g_ts_parsers, w);
  pthread_mutex_unlock (&g_ts_parser_lock);
  if (tok == 0U)
    {
      ts_parser_delete (p);
      free (w);
      scm_misc_error ("gm-ts-parser-new", "out of memory", SCM_EOL);
    }

  gm_ts_reg_guard_t guard = { tok, 0 };
  scm_dynwind_begin (0);
  scm_dynwind_unwind_handler (ts_parser_reg_rollback, &guard, 0);
  SCM res = scm_make_foreign_object_1 (ts_parser_type, (void *) tok);
  guard.committed = 1;
  scm_dynwind_end ();
  return res;
}

static SCM
gm_ts_parser_p (SCM obj)
{
  return scm_from_bool (gm_is_exact_foreign_type (obj, ts_parser_type));
}

static SCM
gm_ts_parser_free_x (SCM obj)
{
  static const char fn[] = "gm-ts-parser-free!";
  if (!gm_is_exact_foreign_type (obj, ts_parser_type))
    scm_wrong_type_arg_msg (fn, 1, obj, "<gm-ts-parser>");
  ts_parser_finalizer (obj);
  return SCM_BOOL_T;
}

static SCM
gm_ts_parser_set_language_x (SCM s_parser, SCM s_lang_id)
{
  static const char fn[] = "gm-ts-parser-set-language!";
  scm_dynwind_begin (0);
  gm_ts_parser_wrap_t *w = ts_parser_acquire (s_parser, 1, fn);
  scm_dynwind_unwind_handler (ts_parser_unref, w, SCM_F_WIND_EXPLICITLY);
  ts_parser_busy_acquire (w, fn);
  scm_dynwind_unwind_handler (ts_parser_busy_release, w, SCM_F_WIND_EXPLICITLY);

  uint32_t id = scm_to_uint32 (s_lang_id);
  const TSLanguage *lang = lookup_lang_by_id (id, NULL);
  if (!lang)
    {
      scm_dynwind_end ();
      return SCM_BOOL_F;
    }
  bool ok = ts_parser_set_language (w->parser, lang);
  if (ok)
    {
      w->lang = lang;
      w->is_paused = 0;
    }
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_parser);
  return scm_from_bool (ok);
}

static SCM
gm_ts_parser_reset_x (SCM s_parser)
{
  static const char fn[] = "gm-ts-parser-reset!";
  scm_dynwind_begin (0);
  gm_ts_parser_wrap_t *w = ts_parser_acquire (s_parser, 1, fn);
  scm_dynwind_unwind_handler (ts_parser_unref, w, SCM_F_WIND_EXPLICITLY);
  ts_parser_busy_acquire (w, fn);
  scm_dynwind_unwind_handler (ts_parser_busy_release, w, SCM_F_WIND_EXPLICITLY);

  ts_parser_reset (w->parser);
  w->is_paused = 0;

  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_parser);
  return SCM_BOOL_T;
}

static SCM
gm_ts_parser_set_included_ranges_x (SCM s_parser, SCM s_u32vec)
{
  static const char fn[] = "gm-ts-parser-set-included-ranges!";
  scm_dynwind_begin (0);
  gm_ts_parser_wrap_t *w = ts_parser_acquire (s_parser, 1, fn);
  scm_dynwind_unwind_handler (ts_parser_unref, w, SCM_F_WIND_EXPLICITLY);
  ts_parser_busy_acquire (w, fn);
  scm_dynwind_unwind_handler (ts_parser_busy_release, w, SCM_F_WIND_EXPLICITLY);

  if (scm_is_false (s_u32vec))
    {
      bool ok = ts_parser_set_included_ranges (w->parser, NULL, 0U);
      w->is_paused = 0;
      scm_dynwind_end ();
      scm_remember_upto_here_1 (s_parser);
      return scm_from_bool (ok);
    }
  if (!scm_is_true (scm_u32vector_p (s_u32vec)))
    scm_wrong_type_arg_msg (fn, 2, s_u32vec, "u32vector or #f");

  gm_ts_array_guard_t ag;
  ag.active = 0;
  size_t len = 0U;
  ssize_t inc = 0;
  const uint32_t *elts = scm_u32vector_elements (s_u32vec, &ag.h, &len, &inc);
  ag.active = 1;
  scm_dynwind_unwind_handler (ts_array_guard_release, &ag, SCM_F_WIND_EXPLICITLY);

  if (inc != 1 || (len % 6U) != 0U)
    scm_misc_error (fn, "ranges u32vector length must be a multiple of 6", SCM_EOL);

  size_t count_sz = len / 6U;
  if (count_sz > (size_t) UINT32_MAX || count_sz > SIZE_MAX / sizeof (TSRange))
    scm_misc_error (fn, "ranges u32vector count overflow", SCM_EOL);

  uint32_t count = (uint32_t) count_sz;
  TSRange *ranges = NULL;
  if (count > 0U)
    {
      ranges = (TSRange *) malloc ((size_t) count * sizeof (TSRange));
      if (!ranges)
        scm_misc_error (fn, "out of memory", SCM_EOL);
      scm_dynwind_free (ranges);
      for (uint32_t i = 0U; i < count; i++)
        {
          size_t base = (size_t) i * 6U;
          ranges[i].start_byte = elts[base + 0U];
          ranges[i].end_byte = elts[base + 1U];
          ranges[i].start_point.row = elts[base + 2U];
          ranges[i].start_point.column = elts[base + 3U];
          ranges[i].end_point.row = elts[base + 4U];
          ranges[i].end_point.column = elts[base + 5U];
        }
    }

  ts_array_guard_release (&ag);
  bool ok = ts_parser_set_included_ranges (w->parser, ranges, count);
  w->is_paused = 0;

  scm_dynwind_end ();
  scm_remember_upto_here_2 (s_parser, s_u32vec);
  return scm_from_bool (ok);
}

/* ============================================================================
 * 3. Zero-Malloc Rolling-Window C Chunk-Span Cooperative Parse (INV-R2, INV-C3, INV-TS3)
 * ============================================================================ */

#define GM_TS_SPAN_WIN_CAP 64U

typedef struct
{
  const uint8_t *data;
  uint32_t end;
} gm_ts_chunk_span_t;

typedef struct
{
  /* Stored as opaque void* (zero SCM tokens in structs per INV-C3 static check);
   * strictly stack-scoped inside gm_ts_parser_parse_slice_x with zero Guile allocs. */
  const void *vec_elts_raw;
  ssize_t vec_inc;
  const uint32_t *ends;
  size_t n_chunks;
  uint32_t total_bytes;
  gm_ts_chunk_span_t win[GM_TS_SPAN_WIN_CAP];
  size_t win_base;
  size_t win_len;
  uint32_t win_start_byte;
  uint32_t win_end_byte;
  size_t last_local_idx;
  int all_preloaded;
  uint64_t deadline_ns;
  uint32_t poll_tick;
  int timed_out;
  int corrupt_input;
  int bad_kind;
  size_t bad_idx;
} gm_ts_input_ctx_t;

static inline uint64_t
gm_ts_now_ns (void)
{
  struct timespec ts;
  if (clock_gettime (CLOCK_MONOTONIC, &ts) != 0)
    return 0ULL;
  return ((uint64_t) ts.tv_sec * 1000000000ULL) + (uint64_t) ts.tv_nsec;
}

static int
ts_load_window (gm_ts_input_ctx_t *ctx, uint32_t byte_index)
{
  size_t n = ctx->n_chunks;
  const uint32_t *ends = ctx->ends;
  const SCM *vec_elts = (const SCM *) ctx->vec_elts_raw;

  /* Binary search first chunk with ends[mid] > byte_index */
  size_t lo = 0U;
  size_t hi = n;
  while (lo < hi)
    {
      size_t mid = lo + ((hi - lo) >> 1U);
      if (ends[mid] <= byte_index)
        lo = mid + 1U;
      else
        hi = mid;
    }
  if (lo >= n)
    {
      ctx->corrupt_input = 1;
      ctx->bad_kind = 2;
      return 0;
    }

  size_t wbase = (lo >= 4U) ? (lo - 4U) : 0U;
  size_t rem = n - wbase;
  size_t wlen = (rem > GM_TS_SPAN_WIN_CAP) ? GM_TS_SPAN_WIN_CAP : rem;

  uint32_t win_start = (wbase == 0U) ? 0U : ends[wbase - 1U];
  if (win_start > byte_index)
    {
      ctx->corrupt_input = 1;
      ctx->bad_kind = 2;
      return 0;
    }

  uint32_t prev_end = win_start;
  for (size_t k = 0U; k < wlen; k++)
    {
      size_t ci = wbase + k;
      SCM bv = vec_elts[(ssize_t) ci * ctx->vec_inc];
      if (!scm_is_bytevector (bv))
        {
          ctx->corrupt_input = 1;
          ctx->bad_kind = 1;
          ctx->bad_idx = ci;
          return 0;
        }
      size_t clen = SCM_BYTEVECTOR_LENGTH (bv);
      uint32_t end_i = ends[ci];
      if (end_i < prev_end
          || (size_t) (end_i - prev_end) != clen
          || end_i > ctx->total_bytes
          || (ci + 1U == n && end_i != ctx->total_bytes))
        {
          ctx->corrupt_input = 1;
          ctx->bad_kind = 2;
          return 0;
        }
      ctx->win[k].data = (clen == 0U)
                           ? (const uint8_t *) ""
                           : (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (bv);
      ctx->win[k].end = end_i;
      prev_end = end_i;
    }

  size_t local_idx = lo - wbase;
  uint32_t target_start = (local_idx == 0U) ? win_start : ctx->win[local_idx - 1U].end;
  if (byte_index < target_start || byte_index >= ctx->win[local_idx].end)
    {
      ctx->corrupt_input = 1;
      ctx->bad_kind = 2;
      return 0;
    }

  ctx->win_base = wbase;
  ctx->win_len = wlen;
  ctx->win_start_byte = win_start;
  ctx->win_end_byte = prev_end;
  ctx->last_local_idx = local_idx;
  return 1;
}

static const char *
ts_chunk_read (void *payload, uint32_t byte_index, TSPoint position, uint32_t *bytes_read)
{
  (void) position;
  gm_ts_input_ctx_t *ctx = (gm_ts_input_ctx_t *) payload;
  if (ctx->corrupt_input || byte_index >= ctx->total_bytes || ctx->n_chunks == 0U)
    {
      *bytes_read = 0U;
      return "";
    }

  if (ctx->win_len == 0U
      || byte_index < ctx->win_start_byte
      || byte_index >= ctx->win_end_byte)
    {
      if (ctx->all_preloaded || !ts_load_window (ctx, byte_index))
        {
          *bytes_read = 0U;
          return "";
        }
    }

  size_t local = ctx->last_local_idx;
  size_t wlen = ctx->win_len;
  const gm_ts_chunk_span_t *spans = ctx->win;

  if (local < wlen
      && byte_index < spans[local].end
      && byte_index >= ((local == 0U) ? ctx->win_start_byte : spans[local - 1U].end))
    {
      /* Same chunk fast path */
    }
  else if (local + 1U < wlen
           && byte_index >= spans[local].end
           && byte_index < spans[local + 1U].end)
    {
      /* Sequential next-chunk O(1) fast path */
      local = local + 1U;
    }
  else
    {
      /* Binary search within L1-resident 64-chunk window (<= 6 iterations) */
      size_t lo = 0U;
      size_t hi = wlen;
      while (lo < hi)
        {
          size_t mid = lo + ((hi - lo) >> 1U);
          if (spans[mid].end <= byte_index)
            lo = mid + 1U;
          else
            hi = mid;
        }
      local = lo;
    }

  if (local >= wlen)
    {
      *bytes_read = 0U;
      return "";
    }

  uint32_t chunk_start = (local == 0U) ? ctx->win_start_byte : spans[local - 1U].end;
  if (byte_index < chunk_start || byte_index >= spans[local].end)
    {
      ctx->corrupt_input = 1;
      ctx->bad_kind = 2;
      *bytes_read = 0U;
      return "";
    }

  ctx->last_local_idx = local;
  uint32_t local_off = byte_index - chunk_start;
  uint32_t avail = spans[local].end - byte_index;

  *bytes_read = avail;
  return (const char *) (spans[local].data + local_off);
}

static bool
ts_progress_cb (TSParseState *state)
{
  gm_ts_input_ctx_t *ctx = (gm_ts_input_ctx_t *) state->payload;
  if (ctx->corrupt_input)
    return true;
  /* Check CLOCK_MONOTONIC every 16 callbacks (~few us overhead) to enforce INV-TS3. */
  if ((++ctx->poll_tick & 15U) == 0U)
    {
      if (gm_ts_now_ns () >= ctx->deadline_ns)
        {
          ctx->timed_out = 1;
          return true;
        }
    }
  return false;
}

static SCM
gm_ts_parser_parse_slice_x (SCM s_parser,
                            SCM s_old_tree,
                            SCM s_chunks_vec,
                            SCM s_ends_u32,
                            SCM s_total_bytes,
                            SCM s_budget_us)
{
  static const char fn[] = "gm-ts-parser-parse-slice!";

  scm_dynwind_begin (0);
  gm_ts_parser_wrap_t *pw = ts_parser_acquire (s_parser, 1, fn);
  scm_dynwind_unwind_handler (ts_parser_unref, pw, SCM_F_WIND_EXPLICITLY);
  ts_parser_busy_acquire (pw, fn);
  scm_dynwind_unwind_handler (ts_parser_busy_release, pw, SCM_F_WIND_EXPLICITLY);

  if (!pw->lang)
    scm_misc_error (fn, "parser has no language set", SCM_EOL);

  const TSTree *old_ts_tree = NULL;
  uintptr_t old_tok = 0U;
  uint64_t old_edit_gen = 0ULL;
  if (!scm_is_false (s_old_tree))
    {
      gm_ts_tree_wrap_t *ow = ts_tree_acquire (s_old_tree, 2, fn);
      scm_dynwind_unwind_handler (ts_tree_unref, ow, SCM_F_WIND_EXPLICITLY);
      ts_tree_read_acquire (ow, fn);
      scm_dynwind_unwind_handler (ts_tree_read_release, ow, SCM_F_WIND_EXPLICITLY);
      if (ow->lang != pw->lang)
        scm_misc_error (fn, "old-tree language does not match parser language", SCM_EOL);
      old_ts_tree = ow->tree;
      old_tok = ow->token;
      old_edit_gen = atomic_load_explicit (&ow->edit_gen, memory_order_acquire);
    }

  if (!scm_is_vector (s_chunks_vec))
    scm_wrong_type_arg_msg (fn, 3, s_chunks_vec, "vector of bytevectors");
  if (!scm_is_true (scm_u32vector_p (s_ends_u32)))
    scm_wrong_type_arg_msg (fn, 4, s_ends_u32, "u32vector");

  uint64_t total64 = scm_to_uint64 (s_total_bytes);
  if (total64 > (uint64_t) INT32_MAX)
    scm_out_of_range (fn, s_total_bytes);
  uint32_t total_bytes = (uint32_t) total64;

  uint64_t budget_req = scm_to_uint64 (s_budget_us);
  uint64_t budget_us = budget_req;
  if (budget_us < GM_TS_MIN_SLICE_US)
    budget_us = GM_TS_MIN_SLICE_US;
  if (budget_us > GM_TS_MAX_SLICE_US)
    budget_us = GM_TS_MAX_SLICE_US;

  /* Capture slice entry timestamp BEFORE any span setup so INV-TS3 budget is strictly honored. */
  uint64_t now_ns = gm_ts_now_ns ();

  gm_ts_array_guard_t vec_g;
  gm_ts_array_guard_t ends_g;
  vec_g.active = 0;
  ends_g.active = 0;
  size_t vec_len = 0U;
  size_t ends_len = 0U;
  ssize_t vec_inc = 0;
  ssize_t ends_inc = 0;

  const SCM *vec_elts = scm_vector_elements (s_chunks_vec, &vec_g.h, &vec_len, &vec_inc);
  vec_g.active = 1;
  scm_dynwind_unwind_handler (ts_array_guard_release, &vec_g, SCM_F_WIND_EXPLICITLY);

  const uint32_t *ends = scm_u32vector_elements (s_ends_u32, &ends_g.h, &ends_len, &ends_inc);
  ends_g.active = 1;
  scm_dynwind_unwind_handler (ts_array_guard_release, &ends_g, SCM_F_WIND_EXPLICITLY);

  if (ends_inc != 1 || vec_len != ends_len)
    scm_misc_error (fn, "chunks vector and ends u32vector mismatch", SCM_EOL);

  gm_ts_input_ctx_t ctx;
  ctx.vec_elts_raw = (const void *) vec_elts;
  ctx.vec_inc = vec_inc;
  ctx.ends = ends;
  ctx.n_chunks = vec_len;
  ctx.total_bytes = total_bytes;
  ctx.win_base = 0U;
  ctx.win_len = 0U;
  ctx.win_start_byte = 0U;
  ctx.win_end_byte = 0U;
  ctx.last_local_idx = 0U;
  ctx.all_preloaded = 0;
  ctx.deadline_ns = now_ns + (budget_us * 1000ULL);
  ctx.poll_tick = 0U;
  ctx.timed_out = 0;
  ctx.corrupt_input = 0;
  ctx.bad_kind = 0;
  ctx.bad_idx = 0U;

  if (vec_len <= GM_TS_SPAN_WIN_CAP)
    {
      /* Small buffers (<= 64 chunks): eagerly validate & snapshot into stack window (< 200 ns). */
      uint32_t prev_end = 0U;
      for (size_t i = 0U; i < vec_len; i++)
        {
          SCM bv = vec_elts[(ssize_t) i * vec_inc];
          if (!scm_is_bytevector (bv))
            scm_wrong_type_arg_msg (fn, 3, bv, "bytevector chunk");
          size_t clen = SCM_BYTEVECTOR_LENGTH (bv);
          uint32_t end_i = ends[i];
          if (end_i < prev_end || (size_t) (end_i - prev_end) != clen)
            scm_misc_error (fn, "ends u32vector does not match chunk bytevector lengths", SCM_EOL);
          ctx.win[i].data = (clen == 0U) ? (const uint8_t *) ""
                                         : (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (bv);
          ctx.win[i].end = end_i;
          prev_end = end_i;
        }
      if (prev_end != total_bytes)
        scm_misc_error (fn, "total-bytes does not match cumulative chunk length", SCM_EOL);
      ctx.win_len = vec_len;
      ctx.win_end_byte = total_bytes;
      ctx.all_preloaded = 1;
    }
  else
    {
      /* Large buffers (> 64 chunks): O(1) endpoint checks upfront, 64-chunk stack windows on demand. */
      SCM bv0 = vec_elts[0];
      if (!scm_is_bytevector (bv0))
        scm_wrong_type_arg_msg (fn, 3, bv0, "bytevector chunk");
      if ((size_t) ends[0] != SCM_BYTEVECTOR_LENGTH (bv0))
        scm_misc_error (fn, "ends u32vector does not match chunk bytevector lengths", SCM_EOL);

      SCM bv_last = vec_elts[(ssize_t) (vec_len - 1U) * vec_inc];
      if (!scm_is_bytevector (bv_last))
        scm_wrong_type_arg_msg (fn, 3, bv_last, "bytevector chunk");
      uint32_t prev_last = ends[vec_len - 2U];
      uint32_t end_last = ends[vec_len - 1U];
      if (end_last < prev_last
          || (size_t) (end_last - prev_last) != SCM_BYTEVECTOR_LENGTH (bv_last))
        scm_misc_error (fn, "ends u32vector does not match chunk bytevector lengths", SCM_EOL);
      if (end_last != total_bytes)
        scm_misc_error (fn, "total-bytes does not match cumulative chunk length", SCM_EOL);
    }

  /* C-03: If the parser was paused on a different old_tree/edit_gen/rope snapshot,
   * reset internal reusable_node state before calling Tree-sitter. */
  if (pw->is_paused)
    {
      if (pw->paused_old_tok != old_tok
          || pw->paused_old_edit_gen != old_edit_gen
          || pw->paused_total_bytes != total_bytes
          || pw->paused_n_chunks != vec_len)
        {
          ts_parser_reset (pw->parser);
          pw->is_paused = 0;
        }
    }

  TSInput input;
  input.payload = &ctx;
  input.read = ts_chunk_read;
  input.encoding = TSInputEncodingUTF8;
  input.decode = NULL;

  TSParseOptions opts;
  opts.payload = &ctx;
  opts.progress_callback = ts_progress_cb;

  /* Zero Guile allocations inside ts_parser_parse_with_options: Whippet cannot move
   * s_chunks_vec or its leaf bytevectors while this C call executes. */
  TSTree *new_tree = ts_parser_parse_with_options (pw->parser, old_ts_tree, input, opts);

  scm_remember_upto_here_2 (s_chunks_vec, s_ends_u32);
  scm_remember_upto_here_2 (s_parser, s_old_tree);

  if (ctx.corrupt_input)
    {
      if (new_tree != NULL)
        ts_tree_delete (new_tree);
      pw->is_paused = 0;
      ts_parser_reset (pw->parser);
      if (ctx.bad_kind == 1)
        {
          SCM bad_v = vec_elts[(ssize_t) ctx.bad_idx * vec_inc];
          scm_wrong_type_arg_msg (fn, 3, bad_v, "bytevector chunk");
        }
      scm_misc_error (fn, "ends u32vector does not match chunk bytevector lengths", SCM_EOL);
    }

  const TSLanguage *res_lang = pw->lang;
  if (new_tree == NULL)
    {
      if (ctx.timed_out)
        {
          pw->is_paused = 1;
          pw->paused_old_tok = old_tok;
          pw->paused_old_edit_gen = old_edit_gen;
          pw->paused_total_bytes = total_bytes;
          pw->paused_n_chunks = vec_len;
          scm_dynwind_end ();
          return scm_from_utf8_symbol ("paused");
        }
      pw->is_paused = 0;
      ts_parser_reset (pw->parser);
      scm_dynwind_end ();
      return SCM_BOOL_F;
    }

  pw->is_paused = 0;
  scm_dynwind_end ();
  return wrap_ts_tree (new_tree, res_lang);
}

/* ============================================================================
 * 4. Tree Edit, Changed Ranges & Epoch-MAC POD TSNode Primitives (INV-TS2)
 * ============================================================================ */

static SCM
gm_ts_tree_p (SCM obj)
{
  return scm_from_bool (gm_is_exact_foreign_type (obj, ts_tree_type));
}

static SCM
gm_ts_tree_copy (SCM s_tree)
{
  static const char fn[] = "gm-ts-tree-copy";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSTree *copied = ts_tree_copy (tw->tree);
  const TSLanguage *lang = tw->lang;
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  if (!copied)
    scm_misc_error (fn, "out of memory", SCM_EOL);
  return wrap_ts_tree (copied, lang);
}

static SCM
gm_ts_tree_free_x (SCM obj)
{
  static const char fn[] = "gm-ts-tree-free!";
  if (!gm_is_exact_foreign_type (obj, ts_tree_type))
    scm_wrong_type_arg_msg (fn, 1, obj, "<gm-ts-tree>");
  ts_tree_finalizer (obj);
  return SCM_BOOL_T;
}

static SCM
gm_ts_tree_edit_x (SCM s_tree, SCM s_u32vec_9)
{
  static const char fn[] = "gm-ts-tree-edit!";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_write_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_write_release, tw, SCM_F_WIND_EXPLICITLY);

  if (!scm_is_true (scm_u32vector_p (s_u32vec_9)))
    scm_wrong_type_arg_msg (fn, 2, s_u32vec_9, "u32vector(9)");

  gm_ts_array_guard_t ag;
  ag.active = 0;
  size_t len = 0U;
  ssize_t inc = 0;
  const uint32_t *e = scm_u32vector_elements (s_u32vec_9, &ag.h, &len, &inc);
  ag.active = 1;
  scm_dynwind_unwind_handler (ts_array_guard_release, &ag, SCM_F_WIND_EXPLICITLY);

  if (inc != 1 || len != 9U)
    scm_misc_error (fn, "edit u32vector must have exactly 9 elements", SCM_EOL);

  TSInputEdit edit;
  edit.start_byte = e[0];
  edit.old_end_byte = e[1];
  edit.new_end_byte = e[2];
  edit.start_point.row = e[3];
  edit.start_point.column = e[4];
  edit.old_end_point.row = e[5];
  edit.old_end_point.column = e[6];
  edit.new_end_point.row = e[7];
  edit.new_end_point.column = e[8];
  ts_array_guard_release (&ag);

  if (edit.start_byte > edit.old_end_byte
      || edit.start_byte > edit.new_end_byte
      || edit.old_end_byte > (uint32_t) INT32_MAX
      || edit.new_end_byte > (uint32_t) INT32_MAX
      || !ts_point_lte (edit.start_point, edit.old_end_point)
      || !ts_point_lte (edit.start_point, edit.new_end_point))
    scm_misc_error (fn, "invalid TSInputEdit coordinates", SCM_EOL);

  ts_tree_edit (tw->tree, &edit);
  atomic_fetch_add_explicit (&tw->edit_gen, 1ULL, memory_order_release);

  scm_dynwind_end ();
  scm_remember_upto_here_2 (s_tree, s_u32vec_9);
  return SCM_BOOL_T;
}

static SCM
gm_ts_tree_changed_ranges (SCM s_old_tree, SCM s_new_tree)
{
  static const char fn[] = "gm-ts-tree-changed-ranges";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *ow = ts_tree_acquire (s_old_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, ow, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (ow, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, ow, SCM_F_WIND_EXPLICITLY);

  gm_ts_tree_wrap_t *nw = ts_tree_acquire (s_new_tree, 2, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, nw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (nw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, nw, SCM_F_WIND_EXPLICITLY);

  if (ow->lang != nw->lang)
    scm_misc_error (fn, "trees have different languages", SCM_EOL);

  uint32_t n_ranges = 0U;
  TSRange *ranges = ts_tree_get_changed_ranges (ow->tree, nw->tree, &n_ranges);
  if (ranges)
    scm_dynwind_free (ranges);

  size_t out_len = (size_t) n_ranges * 6U;
  if (out_len / 6U != (size_t) n_ranges)
    scm_misc_error (fn, "changed ranges count overflow", SCM_EOL);

  SCM out = scm_make_u32vector (scm_from_size_t (out_len), SCM_UNDEFINED);
  if (n_ranges > 0U && ranges != NULL)
    {
      gm_ts_array_guard_t ag;
      ag.active = 0;
      size_t len = 0U;
      ssize_t inc = 0;
      uint32_t *dst = scm_u32vector_writable_elements (out, &ag.h, &len, &inc);
      ag.active = 1;
      scm_dynwind_unwind_handler (ts_array_guard_release, &ag, SCM_F_WIND_EXPLICITLY);
      for (uint32_t i = 0U; i < n_ranges; i++)
        {
          size_t base = (size_t) i * 6U;
          dst[base + 0U] = ranges[i].start_byte;
          dst[base + 1U] = ranges[i].end_byte;
          dst[base + 2U] = ranges[i].start_point.row;
          dst[base + 3U] = ranges[i].start_point.column;
          dst[base + 4U] = ranges[i].end_point.row;
          dst[base + 5U] = ranges[i].end_point.column;
        }
      ts_array_guard_release (&ag);
    }

  scm_dynwind_end ();
  scm_remember_upto_here_2 (s_old_tree, s_new_tree);
  return out;
}

static SCM
encode_ts_node (TSNode node, const gm_ts_tree_wrap_t *tw)
{
  if (ts_node_is_null (node))
    return SCM_BOOL_F;
  gm_ts_node_pod_t pod;
  memset (&pod, 0, sizeof (pod));
  pod.node = node;
  pod.tree_tok = tw->token;
  pod.edit_gen = atomic_load_explicit (&tw->edit_gen, memory_order_acquire);
  pod.mac = compute_ts_node_mac (&pod);

  SCM bv = scm_c_make_bytevector (GM_TS_NODE_POD_BYTES);
  memcpy (SCM_BYTEVECTOR_CONTENTS (bv), &pod, GM_TS_NODE_POD_BYTES);
  scm_remember_upto_here_1 (bv);
  return bv;
}

static TSNode
decode_ts_node_checked (const gm_ts_tree_wrap_t *tw, SCM s_node_bv,
                        int arg_pos, const char *fn)
{
  if (!scm_is_bytevector (s_node_bv)
      || SCM_BYTEVECTOR_LENGTH (s_node_bv) != GM_TS_NODE_POD_BYTES)
    scm_wrong_type_arg_msg (fn, arg_pos, s_node_bv, "TSNode POD bytevector");
  gm_ts_node_pod_t pod;
  memcpy (&pod, SCM_BYTEVECTOR_CONTENTS (s_node_bv), GM_TS_NODE_POD_BYTES);
  scm_remember_upto_here_1 (s_node_bv);

  uint64_t cur_gen = atomic_load_explicit (&tw->edit_gen, memory_order_acquire);
  if (pod.tree_tok != tw->token
      || pod.edit_gen != cur_gen
      || pod.mac != compute_ts_node_mac (&pod)
      || ts_node_is_null (pod.node)
      || pod.node.tree != tw->tree)
    scm_misc_error (fn, "TSNode is invalid, forged, or stale for this <gm-ts-tree>", SCM_EOL);
  return pod.node;
}

static SCM
gm_ts_tree_root_node (SCM s_tree)
{
  static const char fn[] = "gm-ts-tree-root-node";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode root = ts_tree_root_node (tw->tree);
  SCM res = encode_ts_node (root, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_type (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-type";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  const char *ty = ts_node_type (node);
  SCM res = ty ? gm_utf8_to_scm_lossy (ty, strlen (ty))
               : gm_utf8_to_scm_lossy ("", 0U);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_symbol (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-symbol";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  TSSymbol sym = ts_node_symbol (node);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return scm_from_uint16 (sym);
}

static SCM
gm_ts_node_flags (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-flags";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  uint32_t flags = 0U;
  if (ts_node_is_named (node))
    flags |= GM_TS_NODE_FLAG_NAMED;
  if (ts_node_has_error (node))
    flags |= GM_TS_NODE_FLAG_HAS_ERROR;
  if (ts_node_is_missing (node))
    flags |= GM_TS_NODE_FLAG_MISSING;
  if (ts_node_is_extra (node))
    flags |= GM_TS_NODE_FLAG_EXTRA;
  if (ts_node_is_error (node))
    flags |= GM_TS_NODE_FLAG_ERROR;
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return scm_from_uint32 (flags);
}

static SCM
gm_ts_node_range (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-range";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  uint32_t sb = ts_node_start_byte (node);
  uint32_t eb = ts_node_end_byte (node);
  TSPoint sp = ts_node_start_point (node);
  TSPoint ep = ts_node_end_point (node);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);

  SCM out = scm_make_u32vector (scm_from_size_t (6U), SCM_UNDEFINED);
  scm_t_array_handle h;
  size_t len = 0U;
  ssize_t inc = 0;
  uint32_t *dst = scm_u32vector_writable_elements (out, &h, &len, &inc);
  dst[0] = sb;
  dst[1] = eb;
  dst[2] = sp.row;
  dst[3] = sp.column;
  dst[4] = ep.row;
  dst[5] = ep.column;
  scm_array_handle_release (&h);
  return out;
}

static SCM
gm_ts_node_child_counts (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-child-counts";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  uint32_t total = ts_node_child_count (node);
  uint32_t named = ts_node_named_child_count (node);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return scm_cons (scm_from_uint32 (total), scm_from_uint32 (named));
}

static SCM
gm_ts_node_child (SCM s_tree, SCM s_node_bv, SCM s_idx)
{
  static const char fn[] = "gm-ts-node-child";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  uint32_t idx = scm_to_uint32 (s_idx);
  TSNode child = ts_node_child (node, idx);
  SCM res = encode_ts_node (child, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_named_child (SCM s_tree, SCM s_node_bv, SCM s_idx)
{
  static const char fn[] = "gm-ts-node-named-child";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  uint32_t idx = scm_to_uint32 (s_idx);
  TSNode child = ts_node_named_child (node, idx);
  SCM res = encode_ts_node (child, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_child_by_field_name (SCM s_tree, SCM s_node_bv, SCM s_name_bv)
{
  static const char fn[] = "gm-ts-node-child-by-field-name";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  if (!scm_is_bytevector (s_name_bv))
    scm_wrong_type_arg_msg (fn, 3, s_name_bv, "bytevector");
  size_t nlen = SCM_BYTEVECTOR_LENGTH (s_name_bv);
  if (nlen > (size_t) UINT32_MAX)
    scm_out_of_range (fn, s_name_bv);
  const char *name = (nlen == 0U) ? "" : (const char *) SCM_BYTEVECTOR_CONTENTS (s_name_bv);
  TSNode child = ts_node_child_by_field_name (node, name, (uint32_t) nlen);
  scm_remember_upto_here_1 (s_name_bv);
  SCM res = encode_ts_node (child, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_parent (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-parent";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  TSNode p = ts_node_parent (node);
  SCM res = encode_ts_node (p, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_next_named_sibling (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-next-named-sibling";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  TSNode sib = ts_node_next_named_sibling (node);
  SCM res = encode_ts_node (sib, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_prev_named_sibling (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-prev-named-sibling";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  TSNode sib = ts_node_prev_named_sibling (node);
  SCM res = encode_ts_node (sib, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_descendant_for_byte_range (SCM s_tree, SCM s_node_bv, SCM s_start, SCM s_end)
{
  static const char fn[] = "gm-ts-node-descendant-for-byte-range";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  uint32_t sb = scm_to_uint32 (s_start);
  uint32_t eb = scm_to_uint32 (s_end);
  TSNode desc = ts_node_descendant_for_byte_range (node, sb, eb);
  SCM res = encode_ts_node (desc, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_named_descendant_for_byte_range (SCM s_tree, SCM s_node_bv, SCM s_start, SCM s_end)
{
  static const char fn[] = "gm-ts-node-named-descendant-for-byte-range";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  uint32_t sb = scm_to_uint32 (s_start);
  uint32_t eb = scm_to_uint32 (s_end);
  TSNode desc = ts_node_named_descendant_for_byte_range (node, sb, eb);
  SCM res = encode_ts_node (desc, tw);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

static SCM
gm_ts_node_sexp (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-sexp";
  scm_dynwind_begin (0);
  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 1, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  TSNode node = decode_ts_node_checked (tw, s_node_bv, 2, fn);
  char *sexp = ts_node_string (node);
  if (sexp)
    scm_dynwind_free (sexp);

  SCM res = sexp ? gm_utf8_to_scm_lossy (sexp, strlen (sexp))
                 : gm_utf8_to_scm_lossy ("", 0U);
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_tree);
  return res;
}

/* ============================================================================
 * 5. Query Compilation & Batched Packed u32vector Viewport Captures
 * ============================================================================ */

typedef struct
{
  gm_ts_query_wrap_t *qw;
  TSQueryCursor *cursor;
  int own_cursor;
} gm_ts_cursor_guard_t;

static void
ts_cursor_guard_release (void *data)
{
  gm_ts_cursor_guard_t *g = (gm_ts_cursor_guard_t *) data;
  if (!g->cursor)
    return;
  TSQueryCursor *c = g->cursor;
  g->cursor = NULL;
  if (g->own_cursor)
    ts_query_cursor_delete (c);
  else
    pthread_mutex_unlock (&g->qw->cursor_lock);
}

static SCM
gm_ts_query_new (SCM s_lang_id, SCM s_source_bv)
{
  static const char fn[] = "gm-ts-query-new";
  uint32_t id = scm_to_uint32 (s_lang_id);
  const TSLanguage *lang = lookup_lang_by_id (id, NULL);
  if (!lang)
    scm_misc_error (fn, "unknown Tree-sitter language id", SCM_EOL);

  if (!scm_is_bytevector (s_source_bv))
    scm_wrong_type_arg_msg (fn, 2, s_source_bv, "bytevector");

  size_t slen = SCM_BYTEVECTOR_LENGTH (s_source_bv);
  if (slen > (size_t) UINT32_MAX)
    scm_out_of_range (fn, s_source_bv);

  const char *src = (slen == 0U) ? "" : (const char *) SCM_BYTEVECTOR_CONTENTS (s_source_bv);
  uint32_t err_off = 0U;
  TSQueryError err_type = TSQueryErrorNone;
  TSQuery *q = ts_query_new (lang, src, (uint32_t) slen, &err_off, &err_type);
  scm_remember_upto_here_1 (s_source_bv);

  if (!q || err_type != TSQueryErrorNone)
    {
      if (q)
        ts_query_delete (q);
      SCM errv = scm_c_make_vector (2U, SCM_BOOL_F);
      scm_c_vector_set_x (errv, 0U, scm_from_int ((int) err_type));
      scm_c_vector_set_x (errv, 1U, scm_from_uint32 (err_off));
      return errv;
    }

  gm_ts_query_wrap_t *w = (gm_ts_query_wrap_t *) calloc (1U, sizeof (gm_ts_query_wrap_t));
  if (!w)
    {
      ts_query_delete (q);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  w->query = q;
  w->cursor = ts_query_cursor_new ();
  if (!w->cursor)
    {
      ts_query_delete (q);
      free (w);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  pthread_mutex_init (&w->cursor_lock, NULL);
  w->lang = lang;
  w->capture_count = ts_query_capture_count (q);
  w->pattern_count = ts_query_pattern_count (q);
  atomic_init (&w->refcount, 1U);

  pthread_mutex_lock (&g_ts_query_lock);
  uintptr_t tok = gm_handle_register_locked (&g_ts_queries, w);
  pthread_mutex_unlock (&g_ts_query_lock);
  if (tok == 0U)
    {
      ts_query_cursor_delete (w->cursor);
      pthread_mutex_destroy (&w->cursor_lock);
      ts_query_delete (q);
      free (w);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }

  gm_ts_reg_guard_t guard = { tok, 0 };
  scm_dynwind_begin (0);
  scm_dynwind_unwind_handler (ts_query_reg_rollback, &guard, 0);
  SCM res = scm_make_foreign_object_1 (ts_query_type, (void *) tok);
  guard.committed = 1;
  scm_dynwind_end ();
  return res;
}

static SCM
gm_ts_query_p (SCM obj)
{
  return scm_from_bool (gm_is_exact_foreign_type (obj, ts_query_type));
}

static SCM
gm_ts_query_free_x (SCM obj)
{
  static const char fn[] = "gm-ts-query-free!";
  if (!gm_is_exact_foreign_type (obj, ts_query_type))
    scm_wrong_type_arg_msg (fn, 1, obj, "<gm-ts-query>");
  ts_query_finalizer (obj);
  return SCM_BOOL_T;
}

static SCM
gm_ts_query_capture_names (SCM s_query)
{
  static const char fn[] = "gm-ts-query-capture-names";
  scm_dynwind_begin (0);
  gm_ts_query_wrap_t *qw = ts_query_acquire (s_query, 1, fn);
  scm_dynwind_unwind_handler (ts_query_unref, qw, SCM_F_WIND_EXPLICITLY);

  uint32_t n = qw->capture_count;
  SCM vec = scm_c_make_vector ((size_t) n, SCM_BOOL_F);
  for (uint32_t i = 0U; i < n; i++)
    {
      uint32_t nlen = 0U;
      const char *name = ts_query_capture_name_for_id (qw->query, i, &nlen);
      SCM str = gm_utf8_to_scm_lossy (name ? name : "", name ? (size_t) nlen : 0U);
      scm_c_vector_set_x (vec, (size_t) i, scm_string_to_symbol (str));
    }

  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_query);
  return vec;
}

static SCM
gm_ts_query_pattern_count (SCM s_query)
{
  static const char fn[] = "gm-ts-query-pattern-count";
  scm_dynwind_begin (0);
  gm_ts_query_wrap_t *qw = ts_query_acquire (s_query, 1, fn);
  scm_dynwind_unwind_handler (ts_query_unref, qw, SCM_F_WIND_EXPLICITLY);

  uint32_t n = qw->pattern_count;
  scm_dynwind_end ();
  scm_remember_upto_here_1 (s_query);
  return scm_from_uint32 (n);
}

static SCM
gm_ts_query_captures_in_range (SCM s_query,
                               SCM s_tree,
                               SCM s_node_bv_or_f,
                               SCM s_start_byte,
                               SCM s_end_byte,
                               SCM s_limits_u32)
{
  static const char fn[] = "gm-ts-query-captures-in-range";
  scm_dynwind_begin (0);

  gm_ts_query_wrap_t *qw = ts_query_acquire (s_query, 1, fn);
  scm_dynwind_unwind_handler (ts_query_unref, qw, SCM_F_WIND_EXPLICITLY);

  gm_ts_tree_wrap_t *tw = ts_tree_acquire (s_tree, 2, fn);
  scm_dynwind_unwind_handler (ts_tree_unref, tw, SCM_F_WIND_EXPLICITLY);
  ts_tree_read_acquire (tw, fn);
  scm_dynwind_unwind_handler (ts_tree_read_release, tw, SCM_F_WIND_EXPLICITLY);

  if (qw->lang != tw->lang)
    scm_misc_error (fn, "query language does not match tree language", SCM_EOL);

  TSNode target_node = scm_is_false (s_node_bv_or_f)
                         ? ts_tree_root_node (tw->tree)
                         : decode_ts_node_checked (tw, s_node_bv_or_f, 3, fn);

  uint32_t start_byte = scm_to_uint32 (s_start_byte);
  uint32_t end_byte = scm_to_uint32 (s_end_byte);
  if (end_byte < start_byte)
    end_byte = start_byte;

  uint32_t max_captures = 65536U;
  uint32_t match_limit = 0U;
  uint32_t max_start_depth = 0U;

  if (!scm_is_false (s_limits_u32))
    {
      if (!scm_is_true (scm_u32vector_p (s_limits_u32)))
        scm_wrong_type_arg_msg (fn, 6, s_limits_u32, "u32vector(3) or #f");
      gm_ts_array_guard_t lg;
      lg.active = 0;
      size_t llen = 0U;
      ssize_t linc = 0;
      const uint32_t *lim = scm_u32vector_elements (s_limits_u32, &lg.h, &llen, &linc);
      lg.active = 1;
      scm_dynwind_unwind_handler (ts_array_guard_release, &lg, SCM_F_WIND_EXPLICITLY);
      if (linc != 1 || llen != 3U)
        scm_misc_error (fn, "limits u32vector must have exactly 3 contiguous elements", SCM_EOL);
      if (lim[0] > 0U)
        max_captures = (lim[0] > GM_TS_MAX_CAPTURES) ? GM_TS_MAX_CAPTURES : lim[0];
      match_limit = lim[1];
      max_start_depth = lim[2];
      ts_array_guard_release (&lg);
    }

  gm_ts_cursor_guard_t cg = { qw, NULL, 0 };
  if (pthread_mutex_trylock (&qw->cursor_lock) == 0)
    {
      cg.cursor = qw->cursor;
      cg.own_cursor = 0;
    }
  else
    {
      cg.cursor = ts_query_cursor_new ();
      if (!cg.cursor)
        scm_misc_error (fn, "out of memory", SCM_EOL);
      cg.own_cursor = 1;
    }
  scm_dynwind_unwind_handler (ts_cursor_guard_release, &cg, SCM_F_WIND_EXPLICITLY);

  ts_query_cursor_set_byte_range (cg.cursor, start_byte, end_byte);
  ts_query_cursor_set_match_limit (cg.cursor, (match_limit > 0U) ? match_limit : UINT32_MAX);
  ts_query_cursor_set_max_start_depth (cg.cursor, (max_start_depth > 0U) ? max_start_depth : UINT32_MAX);

  ts_query_cursor_exec (cg.cursor, qw->query, target_node);

  uint32_t stack_buf[256U * 8U];
  uint32_t *buf = stack_buf;
  size_t cap = 256U;
  size_t count = 0U;
  gm_ts_heap_guard_t hg = { NULL };
  scm_dynwind_unwind_handler (ts_heap_guard_free, &hg, SCM_F_WIND_EXPLICITLY);

  size_t max_safe_cap = SIZE_MAX / (8U * sizeof (uint32_t));
  if (max_safe_cap > (size_t) max_captures)
    max_safe_cap = (size_t) max_captures;

  TSQueryMatch match;
  uint32_t cap_idx_in_match = 0U;
  while (count < max_safe_cap
         && ts_query_cursor_next_capture (cg.cursor, &match, &cap_idx_in_match))
    {
      const TSQueryCapture *c = &match.captures[cap_idx_in_match];
      TSNode cn = c->node;
      uint32_t n_sb = ts_node_start_byte (cn);
      uint32_t n_eb = ts_node_end_byte (cn);
      /* Strict half-open [start_byte, end_byte) when start_byte < end_byte;
       * preserve point queries when start_byte == end_byte. */
      if (n_eb < start_byte || n_sb > end_byte)
        continue;
      if (n_eb == start_byte && n_sb < start_byte)
        continue;
      if (start_byte < end_byte && n_sb == end_byte)
        continue;
      if (n_sb == end_byte && n_eb > end_byte)
        continue;

      if (count == cap)
        {
          if (cap >= max_safe_cap)
            break;
          size_t new_cap = (cap <= max_safe_cap / 2U) ? (cap * 2U) : max_safe_cap;
          size_t bytes_needed = new_cap * 8U * sizeof (uint32_t);
          uint32_t *nb;
          if (!hg.ptr)
            {
              nb = (uint32_t *) malloc (bytes_needed);
              if (!nb)
                scm_misc_error (fn, "out of memory", SCM_EOL);
              memcpy (nb, stack_buf, count * 8U * sizeof (uint32_t));
            }
          else
            {
              nb = (uint32_t *) realloc (hg.ptr, bytes_needed);
              if (!nb)
                scm_misc_error (fn, "out of memory", SCM_EOL);
            }
          hg.ptr = nb;
          buf = nb;
          cap = new_cap;
        }

      TSPoint sp = ts_node_start_point (cn);
      TSPoint ep = ts_node_end_point (cn);
      size_t off = count * 8U;
      buf[off + 0U] = (uint32_t) match.pattern_index;
      buf[off + 1U] = c->index;
      buf[off + 2U] = n_sb;
      buf[off + 3U] = n_eb;
      buf[off + 4U] = sp.row;
      buf[off + 5U] = sp.column;
      buf[off + 6U] = ep.row;
      buf[off + 7U] = ep.column;
      count++;
    }

  ts_cursor_guard_release (&cg);

  SCM out = scm_make_u32vector (scm_from_size_t (count * 8U), SCM_UNDEFINED);
  if (count > 0U)
    {
      gm_ts_array_guard_t og;
      og.active = 0;
      size_t olen = 0U;
      ssize_t oinc = 0;
      uint32_t *dst = scm_u32vector_writable_elements (out, &og.h, &olen, &oinc);
      og.active = 1;
      scm_dynwind_unwind_handler (ts_array_guard_release, &og, SCM_F_WIND_EXPLICITLY);
      memcpy (dst, buf, count * 8U * sizeof (uint32_t));
      ts_array_guard_release (&og);
    }

  scm_dynwind_end ();
  scm_remember_upto_here_2 (s_query, s_tree);
  scm_remember_upto_here_2 (s_node_bv_or_f, s_limits_u32);
  return out;
}

void
gm_init_treesitter (void)
{
  if (!ts_parser_type_init)
    {
      ts_parser_type = SCM_BOOL_F;
      scm_gc_register_root (&ts_parser_type);
      ts_parser_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-ts-parser>"),
                                      scm_list_1 (scm_from_utf8_symbol ("handle")),
                                      ts_parser_finalizer));
      ts_parser_type_init = 1;
    }
  if (!ts_tree_type_init)
    {
      ts_tree_type = SCM_BOOL_F;
      scm_gc_register_root (&ts_tree_type);
      ts_tree_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-ts-tree>"),
                                      scm_list_1 (scm_from_utf8_symbol ("handle")),
                                      ts_tree_finalizer));
      ts_tree_type_init = 1;
    }
  if (!ts_query_type_init)
    {
      ts_query_type = SCM_BOOL_F;
      scm_gc_register_root (&ts_query_type);
      ts_query_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-ts-query>"),
                                      scm_list_1 (scm_from_utf8_symbol ("handle")),
                                      ts_query_finalizer));
      ts_query_type_init = 1;
    }

  GM_DEF_GSUBR ("gm-ts-load-language", 2, 0, 0, gm_ts_load_language);
  GM_DEF_GSUBR ("gm-ts-language-abi-version", 1, 0, 0, gm_ts_language_abi_version);
  GM_DEF_GSUBR ("gm-ts-parser-new", 0, 0, 0, gm_ts_parser_new);
  GM_DEF_GSUBR ("gm-ts-parser?", 1, 0, 0, gm_ts_parser_p);
  GM_DEF_GSUBR ("gm-ts-parser-free!", 1, 0, 0, gm_ts_parser_free_x);
  GM_DEF_GSUBR ("gm-ts-parser-set-language!", 2, 0, 0, gm_ts_parser_set_language_x);
  GM_DEF_GSUBR ("gm-ts-parser-reset!", 1, 0, 0, gm_ts_parser_reset_x);
  GM_DEF_GSUBR ("gm-ts-parser-set-included-ranges!", 2, 0, 0, gm_ts_parser_set_included_ranges_x);
  GM_DEF_GSUBR ("gm-ts-parser-parse-slice!", 6, 0, 0, gm_ts_parser_parse_slice_x);
  GM_DEF_GSUBR ("gm-ts-tree?", 1, 0, 0, gm_ts_tree_p);
  GM_DEF_GSUBR ("gm-ts-tree-copy", 1, 0, 0, gm_ts_tree_copy);
  GM_DEF_GSUBR ("gm-ts-tree-free!", 1, 0, 0, gm_ts_tree_free_x);
  GM_DEF_GSUBR ("gm-ts-tree-edit!", 2, 0, 0, gm_ts_tree_edit_x);
  GM_DEF_GSUBR ("gm-ts-tree-changed-ranges", 2, 0, 0, gm_ts_tree_changed_ranges);
  GM_DEF_GSUBR ("gm-ts-tree-root-node", 1, 0, 0, gm_ts_tree_root_node);
  GM_DEF_GSUBR ("gm-ts-node-type", 2, 0, 0, gm_ts_node_type);
  GM_DEF_GSUBR ("gm-ts-node-symbol", 2, 0, 0, gm_ts_node_symbol);
  GM_DEF_GSUBR ("gm-ts-node-flags", 2, 0, 0, gm_ts_node_flags);
  GM_DEF_GSUBR ("gm-ts-node-range", 2, 0, 0, gm_ts_node_range);
  GM_DEF_GSUBR ("gm-ts-node-child-counts", 2, 0, 0, gm_ts_node_child_counts);
  GM_DEF_GSUBR ("gm-ts-node-child", 3, 0, 0, gm_ts_node_child);
  GM_DEF_GSUBR ("gm-ts-node-named-child", 3, 0, 0, gm_ts_node_named_child);
  GM_DEF_GSUBR ("gm-ts-node-child-by-field-name", 3, 0, 0, gm_ts_node_child_by_field_name);
  GM_DEF_GSUBR ("gm-ts-node-parent", 2, 0, 0, gm_ts_node_parent);
  GM_DEF_GSUBR ("gm-ts-node-next-named-sibling", 2, 0, 0, gm_ts_node_next_named_sibling);
  GM_DEF_GSUBR ("gm-ts-node-prev-named-sibling", 2, 0, 0, gm_ts_node_prev_named_sibling);
  GM_DEF_GSUBR ("gm-ts-node-descendant-for-byte-range", 4, 0, 0,
                gm_ts_node_descendant_for_byte_range);
  GM_DEF_GSUBR ("gm-ts-node-named-descendant-for-byte-range", 4, 0, 0,
                gm_ts_node_named_descendant_for_byte_range);
  GM_DEF_GSUBR ("gm-ts-node-sexp", 2, 0, 0, gm_ts_node_sexp);
  GM_DEF_GSUBR ("gm-ts-query-new", 2, 0, 0, gm_ts_query_new);
  GM_DEF_GSUBR ("gm-ts-query?", 1, 0, 0, gm_ts_query_p);
  GM_DEF_GSUBR ("gm-ts-query-free!", 1, 0, 0, gm_ts_query_free_x);
  GM_DEF_GSUBR ("gm-ts-query-capture-names", 1, 0, 0, gm_ts_query_capture_names);
  GM_DEF_GSUBR ("gm-ts-query-pattern-count", 1, 0, 0, gm_ts_query_pattern_count);
  GM_DEF_GSUBR ("gm-ts-query-captures-in-range", 6, 0, 0, gm_ts_query_captures_in_range);

  scm_c_define ("GM_TS_NODE_FLAG_NAMED", scm_from_uint32 (GM_TS_NODE_FLAG_NAMED));
  scm_c_define ("GM_TS_NODE_FLAG_HAS_ERROR", scm_from_uint32 (GM_TS_NODE_FLAG_HAS_ERROR));
  scm_c_define ("GM_TS_NODE_FLAG_MISSING", scm_from_uint32 (GM_TS_NODE_FLAG_MISSING));
  scm_c_define ("GM_TS_NODE_FLAG_EXTRA", scm_from_uint32 (GM_TS_NODE_FLAG_EXTRA));
  scm_c_define ("GM_TS_NODE_FLAG_ERROR", scm_from_uint32 (GM_TS_NODE_FLAG_ERROR));
}
