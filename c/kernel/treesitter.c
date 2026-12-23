/* guixmacs --- Non-reentrant C11 leaf for incremental Tree-sitter 0.25.3
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * Enforces:
 *   INV-C1  : Zero C-to-Scheme upcalls.
 *   INV-C3  : Zero SCM fields inside ANY C struct or union.
 *   INV-U1  : Zero scm_from_utf8_string* outside c/kernel/utf8.c.
 *   INV-TS1 : Process-lifetime pinned grammar DSOs (RTLD_NOW | RTLD_LOCAL, never dlclose).
 *   INV-TS2 : 32-byte POD TSNode bytevectors paired with live <gm-ts-tree> checks.
 *   INV-TS3 : Stack-scoped TSInput + CLOCK_MONOTONIC progress_callback (<= 1.5 ms slice).
 */

#include "kernel.h"

#include <dlfcn.h>
#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <tree_sitter/api.h>

#define GM_TS_NODE_POD_BYTES 32U
#define GM_TS_MAX_SLICE_US   1500U
#define GM_TS_MIN_SLICE_US   10U

#define GM_TS_NODE_FLAG_NAMED     1U
#define GM_TS_NODE_FLAG_HAS_ERROR 2U
#define GM_TS_NODE_FLAG_MISSING   4U
#define GM_TS_NODE_FLAG_EXTRA     8U
#define GM_TS_NODE_FLAG_ERROR     16U

typedef const TSLanguage *(*gm_ts_lang_fn_t) (void);

_Static_assert (sizeof (gm_ts_lang_fn_t) == sizeof (void *),
                "function pointer size must match void * for POSIX dlsym");
_Static_assert (sizeof (TSNode) <= GM_TS_NODE_POD_BYTES,
                "TSNode must fit inside 32-byte POD bytevector");

/* ============================================================================
 * 1. Pinned Process-Lifetime Grammar Registry (INV-TS1)
 * ============================================================================ */

typedef struct
{
  char *key;
  void *dl_handle;
  const TSLanguage *lang;
  uint32_t abi_version;
} gm_ts_lang_entry_t;

static pthread_mutex_t g_ts_lang_lock = PTHREAD_MUTEX_INITIALIZER;
static gm_ts_lang_entry_t *g_ts_langs = NULL;
static size_t g_ts_lang_count = 0U;
static size_t g_ts_lang_cap = 0U;

static void *
try_dlopen_in_dir (const char *dir, size_t dir_len, const char *soname)
{
  char path[4096];
  if (dir_len == 0U)
    return NULL;
  while (dir_len > 1U && dir[dir_len - 1U] == '/')
    dir_len--;
  int n = snprintf (path, sizeof (path), "%.*s/%s", (int) dir_len, dir, soname);
  if (n <= 0 || (size_t) n >= sizeof (path))
    return NULL;
  return dlopen (path, RTLD_NOW | RTLD_LOCAL);
}

static void *
open_grammar_dso (const char *so_path)
{
  if (strchr (so_path, '/') != NULL)
    return dlopen (so_path, RTLD_NOW | RTLD_LOCAL);

  void *handle = NULL;
  const char *paths = getenv ("TS_GRAMMAR_PATHS");
  const char *guix_env = getenv ("GUIX_ENVIRONMENT");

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

static SCM
gm_ts_load_language (SCM s_so_path, SCM s_sym_name)
{
  static const char fn[] = "gm-ts-load-language";
  char *so_path = gm_scm_string_to_c_nulfree (s_so_path, fn, 1);
  char *sym_name = gm_scm_string_to_c_nulfree (s_sym_name, fn, 2);

  size_t key_len = strlen (so_path) + 1U + strlen (sym_name) + 1U;
  char *key = (char *) malloc (key_len);
  if (!key)
    {
      free (so_path);
      free (sym_name);
      return scm_cons (scm_from_int (ENOMEM),
                       gm_utf8_to_scm_lossy ("out of memory", 13U));
    }
  snprintf (key, key_len, "%s:%s", so_path, sym_name);

  pthread_mutex_lock (&g_ts_lang_lock);
  for (size_t i = 0U; i < g_ts_lang_count; i++)
    {
      if (strcmp (g_ts_langs[i].key, key) == 0)
        {
          uint32_t found_id = (uint32_t) (i + 1U);
          pthread_mutex_unlock (&g_ts_lang_lock);
          free (key);
          free (so_path);
          free (sym_name);
          return scm_from_uint32 (found_id);
        }
    }

  void *handle = open_grammar_dso (so_path);
  if (!handle)
    {
      const char *derr = dlerror ();
      const char *msg = derr ? derr : "dlopen failed";
      char errbuf[512];
      int n = snprintf (errbuf, sizeof (errbuf), "cannot load %s: %s", so_path, msg);
      size_t mlen = (n > 0 && (size_t) n < sizeof (errbuf)) ? (size_t) n : strlen (errbuf);
      pthread_mutex_unlock (&g_ts_lang_lock);
      free (key);
      free (so_path);
      free (sym_name);
      return scm_cons (scm_from_int (ENOENT), gm_utf8_to_scm_lossy (errbuf, mlen));
    }

  (void) dlerror ();
  void *sym = dlsym (handle, sym_name);
  const char *sym_err = dlerror ();
  if (sym_err != NULL || sym == NULL)
    {
      const char *msg = sym_err ? sym_err : "NULL symbol";
      char errbuf[512];
      int n = snprintf (errbuf, sizeof (errbuf), "dlsym(%s, %s) failed: %s",
                        so_path, sym_name, msg);
      size_t mlen = (n > 0 && (size_t) n < sizeof (errbuf)) ? (size_t) n : strlen (errbuf);
      dlclose (handle);
      pthread_mutex_unlock (&g_ts_lang_lock);
      free (key);
      free (so_path);
      free (sym_name);
      return scm_cons (scm_from_int (ENOENT), gm_utf8_to_scm_lossy (errbuf, mlen));
    }

  gm_ts_lang_fn_t lang_fn = NULL;
  memcpy (&lang_fn, &sym, sizeof (lang_fn));
  const TSLanguage *lang = lang_fn ();
  if (!lang)
    {
      dlclose (handle);
      pthread_mutex_unlock (&g_ts_lang_lock);
      free (key);
      free (so_path);
      free (sym_name);
      return scm_cons (scm_from_int (EINVAL),
                       gm_utf8_to_scm_lossy ("grammar symbol returned NULL TSLanguage", 37U));
    }

  uint32_t abi = ts_language_abi_version (lang);
  if (abi < TREE_SITTER_MIN_COMPATIBLE_LANGUAGE_VERSION
      || abi > TREE_SITTER_LANGUAGE_VERSION)
    {
      char errbuf[256];
      int n = snprintf (errbuf, sizeof (errbuf),
                        "incompatible Tree-sitter ABI version %u (supported [%d, %d])",
                        (unsigned) abi,
                        TREE_SITTER_MIN_COMPATIBLE_LANGUAGE_VERSION,
                        TREE_SITTER_LANGUAGE_VERSION);
      size_t mlen = (n > 0 && (size_t) n < sizeof (errbuf)) ? (size_t) n : strlen (errbuf);
      dlclose (handle);
      pthread_mutex_unlock (&g_ts_lang_lock);
      free (key);
      free (so_path);
      free (sym_name);
      return scm_cons (scm_from_int (EINVAL), gm_utf8_to_scm_lossy (errbuf, mlen));
    }

  if (g_ts_lang_count == g_ts_lang_cap)
    {
      size_t new_cap = (g_ts_lang_cap == 0U) ? 8U : (g_ts_lang_cap * 2U);
      gm_ts_lang_entry_t *ne = (gm_ts_lang_entry_t *) realloc (
        g_ts_langs, new_cap * sizeof (gm_ts_lang_entry_t));
      if (!ne)
        {
          dlclose (handle);
          pthread_mutex_unlock (&g_ts_lang_lock);
          free (key);
          free (so_path);
          free (sym_name);
          return scm_cons (scm_from_int (ENOMEM),
                           gm_utf8_to_scm_lossy ("out of memory", 13U));
        }
      g_ts_langs = ne;
      g_ts_lang_cap = new_cap;
    }

  /* INV-TS1: DSO handle is now pinned for process lifetime; never dlclose(). */
  size_t idx = g_ts_lang_count++;
  g_ts_langs[idx].key = key;
  g_ts_langs[idx].dl_handle = handle;
  g_ts_langs[idx].lang = lang;
  g_ts_langs[idx].abi_version = abi;
  uint32_t new_id = (uint32_t) (idx + 1U);
  pthread_mutex_unlock (&g_ts_lang_lock);

  free (so_path);
  free (sym_name);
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
 * 2. Handle-Table Foreign Objects (<gm-ts-parser>, <gm-ts-tree>, <gm-ts-query>)
 * ============================================================================ */

typedef struct
{
  TSParser *parser;
  const TSLanguage *lang;
} gm_ts_parser_wrap_t;

typedef struct
{
  TSTree *tree;
  const TSLanguage *lang;
} gm_ts_tree_wrap_t;

typedef struct
{
  TSQuery *query;
  TSQueryCursor *cursor;
  pthread_mutex_t cursor_lock;
  const TSLanguage *lang;
  uint32_t capture_count;
  uint32_t pattern_count;
} gm_ts_query_wrap_t;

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
ts_parser_finalizer (SCM obj)
{
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  if (tok == 0U)
    return;
  scm_foreign_object_unsigned_set_x (obj, 0, 0U);
  pthread_mutex_lock (&g_ts_parser_lock);
  gm_ts_parser_wrap_t *w = (gm_ts_parser_wrap_t *) gm_handle_take_locked (&g_ts_parsers, tok);
  pthread_mutex_unlock (&g_ts_parser_lock);
  if (w)
    {
      if (w->parser)
        ts_parser_delete (w->parser);
      free (w);
    }
}

static void
ts_tree_finalizer (SCM obj)
{
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  if (tok == 0U)
    return;
  scm_foreign_object_unsigned_set_x (obj, 0, 0U);
  pthread_mutex_lock (&g_ts_tree_lock);
  gm_ts_tree_wrap_t *w = (gm_ts_tree_wrap_t *) gm_handle_take_locked (&g_ts_trees, tok);
  pthread_mutex_unlock (&g_ts_tree_lock);
  if (w)
    {
      if (w->tree)
        ts_tree_delete (w->tree);
      free (w);
    }
}

static void
ts_query_finalizer (SCM obj)
{
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  if (tok == 0U)
    return;
  scm_foreign_object_unsigned_set_x (obj, 0, 0U);
  pthread_mutex_lock (&g_ts_query_lock);
  gm_ts_query_wrap_t *w = (gm_ts_query_wrap_t *) gm_handle_take_locked (&g_ts_queries, tok);
  pthread_mutex_unlock (&g_ts_query_lock);
  if (w)
    {
      if (w->cursor)
        ts_query_cursor_delete (w->cursor);
      pthread_mutex_destroy (&w->cursor_lock);
      if (w->query)
        ts_query_delete (w->query);
      free (w);
    }
}

static gm_ts_parser_wrap_t *
ts_parser_lookup (SCM obj, int arg_pos, const char *fn)
{
  scm_assert_foreign_object_type (ts_parser_type, obj);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  pthread_mutex_lock (&g_ts_parser_lock);
  gm_ts_parser_wrap_t *w = (gm_ts_parser_wrap_t *) gm_handle_lookup_locked (&g_ts_parsers, tok);
  pthread_mutex_unlock (&g_ts_parser_lock);
  if (!w || !w->parser)
    scm_wrong_type_arg_msg (fn, arg_pos, obj, "live <gm-ts-parser>");
  return w;
}

static gm_ts_tree_wrap_t *
ts_tree_lookup (SCM obj, int arg_pos, const char *fn)
{
  scm_assert_foreign_object_type (ts_tree_type, obj);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  pthread_mutex_lock (&g_ts_tree_lock);
  gm_ts_tree_wrap_t *w = (gm_ts_tree_wrap_t *) gm_handle_lookup_locked (&g_ts_trees, tok);
  pthread_mutex_unlock (&g_ts_tree_lock);
  if (!w || !w->tree)
    scm_wrong_type_arg_msg (fn, arg_pos, obj, "live <gm-ts-tree>");
  return w;
}

static gm_ts_query_wrap_t *
ts_query_lookup (SCM obj, int arg_pos, const char *fn)
{
  scm_assert_foreign_object_type (ts_query_type, obj);
  uintptr_t tok = (uintptr_t) scm_foreign_object_unsigned_ref (obj, 0);
  pthread_mutex_lock (&g_ts_query_lock);
  gm_ts_query_wrap_t *w = (gm_ts_query_wrap_t *) gm_handle_lookup_locked (&g_ts_queries, tok);
  pthread_mutex_unlock (&g_ts_query_lock);
  if (!w || !w->query)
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

  pthread_mutex_lock (&g_ts_tree_lock);
  uintptr_t tok = gm_handle_register_locked (&g_ts_trees, w);
  pthread_mutex_unlock (&g_ts_tree_lock);
  if (tok == 0U)
    {
      ts_tree_delete (tree);
      free (w);
      scm_misc_error ("wrap_ts_tree", "out of memory", SCM_EOL);
    }
  return scm_make_foreign_object_1 (ts_tree_type, (void *) tok);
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

  pthread_mutex_lock (&g_ts_parser_lock);
  uintptr_t tok = gm_handle_register_locked (&g_ts_parsers, w);
  pthread_mutex_unlock (&g_ts_parser_lock);
  if (tok == 0U)
    {
      ts_parser_delete (p);
      free (w);
      scm_misc_error ("gm-ts-parser-new", "out of memory", SCM_EOL);
    }
  return scm_make_foreign_object_1 (ts_parser_type, (void *) tok);
}

static SCM
gm_ts_parser_p (SCM obj)
{
  return scm_from_bool (SCM_IS_A_P (obj, ts_parser_type));
}

static SCM
gm_ts_parser_free_x (SCM obj)
{
  scm_assert_foreign_object_type (ts_parser_type, obj);
  ts_parser_finalizer (obj);
  return SCM_BOOL_T;
}

static SCM
gm_ts_parser_set_language_x (SCM s_parser, SCM s_lang_id)
{
  static const char fn[] = "gm-ts-parser-set-language!";
  gm_ts_parser_wrap_t *w = ts_parser_lookup (s_parser, 1, fn);
  uint32_t id = scm_to_uint32 (s_lang_id);
  const TSLanguage *lang = lookup_lang_by_id (id, NULL);
  if (!lang)
    return SCM_BOOL_F;
  bool ok = ts_parser_set_language (w->parser, lang);
  if (ok)
    w->lang = lang;
  scm_remember_upto_here_1 (s_parser);
  return scm_from_bool (ok);
}

static SCM
gm_ts_parser_reset_x (SCM s_parser)
{
  static const char fn[] = "gm-ts-parser-reset!";
  gm_ts_parser_wrap_t *w = ts_parser_lookup (s_parser, 1, fn);
  ts_parser_reset (w->parser);
  scm_remember_upto_here_1 (s_parser);
  return SCM_BOOL_T;
}

static SCM
gm_ts_parser_set_included_ranges_x (SCM s_parser, SCM s_u32vec)
{
  static const char fn[] = "gm-ts-parser-set-included-ranges!";
  gm_ts_parser_wrap_t *w = ts_parser_lookup (s_parser, 1, fn);
  if (scm_is_false (s_u32vec))
    {
      bool ok = ts_parser_set_included_ranges (w->parser, NULL, 0U);
      scm_remember_upto_here_1 (s_parser);
      return scm_from_bool (ok);
    }
  if (!scm_is_true (scm_u32vector_p (s_u32vec)))
    scm_wrong_type_arg_msg (fn, 2, s_u32vec, "u32vector or #f");

  scm_t_array_handle h;
  size_t len = 0U;
  ssize_t inc = 0;
  const uint32_t *elts = scm_u32vector_elements (s_u32vec, &h, &len, &inc);
  if (inc != 1 || (len % 6U) != 0U)
    {
      scm_array_handle_release (&h);
      scm_misc_error (fn, "ranges u32vector length must be a multiple of 6", SCM_EOL);
    }

  uint32_t count = (uint32_t) (len / 6U);
  TSRange *ranges = NULL;
  if (count > 0U)
    {
      ranges = (TSRange *) malloc ((size_t) count * sizeof (TSRange));
      if (!ranges)
        {
          scm_array_handle_release (&h);
          scm_misc_error (fn, "out of memory", SCM_EOL);
        }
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
  scm_array_handle_release (&h);

  bool ok = ts_parser_set_included_ranges (w->parser, ranges, count);
  free (ranges);
  scm_remember_upto_here_2 (s_parser, s_u32vec);
  return scm_from_bool (ok);
}

/* ============================================================================
 * 3. Stack-Scoped Cooperative Resumable Parse (INV-R2, INV-C3, INV-TS3)
 * ============================================================================ */

/* INV-C3: ZERO SCM tokens inside this struct. vec_elts_raw points to the
 * stack-pinned const SCM * array returned by scm_vector_elements() for the
 * duration of one non-allocating ts_parser_parse_with_options() call. */
typedef struct
{
  const void *vec_elts_raw;
  ssize_t vec_inc;
  const uint32_t *ends;
  size_t n_chunks;
  uint32_t total_bytes;
  size_t last_idx;
  uint64_t deadline_ns;
  uint32_t poll_tick;
  int timed_out;
} gm_ts_input_ctx_t;

static inline uint64_t
gm_ts_now_ns (void)
{
  struct timespec ts;
  if (clock_gettime (CLOCK_MONOTONIC, &ts) != 0)
    return 0ULL;
  return ((uint64_t) ts.tv_sec * 1000000000ULL) + (uint64_t) ts.tv_nsec;
}

static const char *
ts_chunk_read (void *payload, uint32_t byte_index, TSPoint position, uint32_t *bytes_read)
{
  (void) position;
  gm_ts_input_ctx_t *ctx = (gm_ts_input_ctx_t *) payload;
  if (byte_index >= ctx->total_bytes || ctx->n_chunks == 0U)
    {
      *bytes_read = 0U;
      return "";
    }

  size_t idx = ctx->last_idx;
  size_t n = ctx->n_chunks;
  const uint32_t *ends = ctx->ends;

  if (idx < n
      && byte_index < ends[idx]
      && (idx == 0U || byte_index >= ends[idx - 1U]))
    {
      /* Same chunk fast path */
    }
  else if (idx + 1U < n
           && byte_index >= ends[idx]
           && byte_index < ends[idx + 1U])
    {
      /* Sequential next-chunk O(1) fast path */
      idx = idx + 1U;
    }
  else
    {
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
      idx = lo;
    }

  if (idx >= n)
    {
      *bytes_read = 0U;
      return "";
    }

  ctx->last_idx = idx;
  uint32_t chunk_start = (idx == 0U) ? 0U : ends[idx - 1U];
  uint32_t local_off = byte_index - chunk_start;
  uint32_t avail = ends[idx] - byte_index;

  const SCM *elts = (const SCM *) ctx->vec_elts_raw;
  SCM bv = elts[(ssize_t) idx * ctx->vec_inc];
  const uint8_t *base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (bv);
  *bytes_read = avail;
  return (const char *) (base + local_off);
}

static bool
ts_progress_cb (TSParseState *state)
{
  gm_ts_input_ctx_t *ctx = (gm_ts_input_ctx_t *) state->payload;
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
  gm_ts_parser_wrap_t *pw = ts_parser_lookup (s_parser, 1, fn);
  if (!pw->lang)
    scm_misc_error (fn, "parser has no language set", SCM_EOL);

  const TSTree *old_ts_tree = NULL;
  if (!scm_is_false (s_old_tree))
    {
      gm_ts_tree_wrap_t *ow = ts_tree_lookup (s_old_tree, 2, fn);
      old_ts_tree = ow->tree;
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

  scm_t_array_handle vec_h;
  scm_t_array_handle ends_h;
  size_t vec_len = 0U;
  size_t ends_len = 0U;
  ssize_t vec_inc = 0;
  ssize_t ends_inc = 0;

  const SCM *vec_elts = scm_vector_elements (s_chunks_vec, &vec_h, &vec_len, &vec_inc);
  const uint32_t *ends = scm_u32vector_elements (s_ends_u32, &ends_h, &ends_len, &ends_inc);

  if (ends_inc != 1 || vec_len != ends_len)
    {
      scm_array_handle_release (&ends_h);
      scm_array_handle_release (&vec_h);
      scm_misc_error (fn, "chunks vector and ends u32vector mismatch", SCM_EOL);
    }

  /* Validate all chunk elements and cumulative offsets before calling Tree-sitter. */
  uint32_t prev_end = 0U;
  for (size_t i = 0U; i < vec_len; i++)
    {
      SCM bv = vec_elts[(ssize_t) i * vec_inc];
      if (!scm_is_bytevector (bv))
        {
          scm_array_handle_release (&ends_h);
          scm_array_handle_release (&vec_h);
          scm_wrong_type_arg_msg (fn, 3, bv, "bytevector chunk");
        }
      size_t clen = SCM_BYTEVECTOR_LENGTH (bv);
      uint32_t end_i = ends[i];
      if (end_i < prev_end || (size_t) (end_i - prev_end) != clen)
        {
          scm_array_handle_release (&ends_h);
          scm_array_handle_release (&vec_h);
          scm_misc_error (fn, "ends u32vector does not match chunk bytevector lengths", SCM_EOL);
        }
      prev_end = end_i;
    }
  if (prev_end != total_bytes)
    {
      scm_array_handle_release (&ends_h);
      scm_array_handle_release (&vec_h);
      scm_misc_error (fn, "total-bytes does not match cumulative chunk length", SCM_EOL);
    }

  uint64_t now_ns = gm_ts_now_ns ();
  gm_ts_input_ctx_t ctx;
  ctx.vec_elts_raw = (const void *) vec_elts;
  ctx.vec_inc = vec_inc;
  ctx.ends = ends;
  ctx.n_chunks = vec_len;
  ctx.total_bytes = total_bytes;
  ctx.last_idx = 0U;
  ctx.deadline_ns = now_ns + (budget_us * 1000ULL);
  ctx.poll_tick = 0U;
  ctx.timed_out = 0;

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

  scm_array_handle_release (&ends_h);
  scm_array_handle_release (&vec_h);
  scm_remember_upto_here_2 (s_chunks_vec, s_ends_u32);
  scm_remember_upto_here_2 (s_parser, s_old_tree);

  if (new_tree == NULL)
    {
      if (ctx.timed_out)
        return scm_from_utf8_symbol ("paused");
      ts_parser_reset (pw->parser);
      return SCM_BOOL_F;
    }

  return wrap_ts_tree (new_tree, pw->lang);
}

/* ============================================================================
 * 4. Tree Edit, Changed Ranges & 32-Byte POD TSNode Primitives (INV-TS2)
 * ============================================================================ */

static SCM
gm_ts_tree_p (SCM obj)
{
  return scm_from_bool (SCM_IS_A_P (obj, ts_tree_type));
}

static SCM
gm_ts_tree_copy (SCM s_tree)
{
  static const char fn[] = "gm-ts-tree-copy";
  gm_ts_tree_wrap_t *tw = ts_tree_lookup (s_tree, 1, fn);
  TSTree *copied = ts_tree_copy (tw->tree);
  scm_remember_upto_here_1 (s_tree);
  if (!copied)
    scm_misc_error (fn, "out of memory", SCM_EOL);
  return wrap_ts_tree (copied, tw->lang);
}

static SCM
gm_ts_tree_free_x (SCM obj)
{
  scm_assert_foreign_object_type (ts_tree_type, obj);
  ts_tree_finalizer (obj);
  return SCM_BOOL_T;
}

static SCM
gm_ts_tree_edit_x (SCM s_tree, SCM s_u32vec_9)
{
  static const char fn[] = "gm-ts-tree-edit!";
  gm_ts_tree_wrap_t *tw = ts_tree_lookup (s_tree, 1, fn);
  if (!scm_is_true (scm_u32vector_p (s_u32vec_9)))
    scm_wrong_type_arg_msg (fn, 2, s_u32vec_9, "u32vector(9)");

  scm_t_array_handle h;
  size_t len = 0U;
  ssize_t inc = 0;
  const uint32_t *e = scm_u32vector_elements (s_u32vec_9, &h, &len, &inc);
  if (inc != 1 || len != 9U)
    {
      scm_array_handle_release (&h);
      scm_misc_error (fn, "edit u32vector must have exactly 9 elements", SCM_EOL);
    }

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
  scm_array_handle_release (&h);

  ts_tree_edit (tw->tree, &edit);
  scm_remember_upto_here_2 (s_tree, s_u32vec_9);
  return SCM_BOOL_T;
}

static SCM
gm_ts_tree_changed_ranges (SCM s_old_tree, SCM s_new_tree)
{
  static const char fn[] = "gm-ts-tree-changed-ranges";
  gm_ts_tree_wrap_t *ow = ts_tree_lookup (s_old_tree, 1, fn);
  gm_ts_tree_wrap_t *nw = ts_tree_lookup (s_new_tree, 2, fn);

  uint32_t n_ranges = 0U;
  TSRange *ranges = ts_tree_get_changed_ranges (ow->tree, nw->tree, &n_ranges);
  scm_remember_upto_here_2 (s_old_tree, s_new_tree);

  SCM out = scm_make_u32vector (scm_from_size_t ((size_t) n_ranges * 6U), SCM_UNDEFINED);
  if (n_ranges > 0U && ranges != NULL)
    {
      scm_t_array_handle h;
      size_t len = 0U;
      ssize_t inc = 0;
      uint32_t *dst = scm_u32vector_writable_elements (out, &h, &len, &inc);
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
      scm_array_handle_release (&h);
    }
  free (ranges);
  return out;
}

static SCM
encode_ts_node (TSNode node)
{
  if (ts_node_is_null (node))
    return SCM_BOOL_F;
  SCM bv = scm_c_make_bytevector (GM_TS_NODE_POD_BYTES);
  uint8_t *dst = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (bv);
  memset (dst, 0, GM_TS_NODE_POD_BYTES);
  memcpy (dst, &node, sizeof (TSNode));
  scm_remember_upto_here_1 (bv);
  return bv;
}

static TSNode
decode_ts_node_checked (SCM s_tree, SCM s_node_bv, const char *fn)
{
  gm_ts_tree_wrap_t *tw = ts_tree_lookup (s_tree, 1, fn);
  if (!scm_is_bytevector (s_node_bv)
      || SCM_BYTEVECTOR_LENGTH (s_node_bv) != GM_TS_NODE_POD_BYTES)
    scm_wrong_type_arg_msg (fn, 2, s_node_bv, "32-byte TSNode POD bytevector");
  TSNode node;
  memcpy (&node, SCM_BYTEVECTOR_CONTENTS (s_node_bv), sizeof (TSNode));
  scm_remember_upto_here_1 (s_node_bv);
  if (ts_node_is_null (node) || node.tree != tw->tree)
    scm_misc_error (fn, "TSNode does not belong to the supplied live <gm-ts-tree>", SCM_EOL);
  return node;
}

static SCM
gm_ts_tree_root_node (SCM s_tree)
{
  static const char fn[] = "gm-ts-tree-root-node";
  gm_ts_tree_wrap_t *tw = ts_tree_lookup (s_tree, 1, fn);
  TSNode root = ts_tree_root_node (tw->tree);
  scm_remember_upto_here_1 (s_tree);
  return encode_ts_node (root);
}

static SCM
gm_ts_node_type (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-type";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  const char *ty = ts_node_type (node);
  scm_remember_upto_here_1 (s_tree);
  if (!ty)
    return gm_utf8_to_scm_lossy ("", 0U);
  return gm_utf8_to_scm_lossy (ty, strlen (ty));
}

static SCM
gm_ts_node_symbol (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-symbol";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  TSSymbol sym = ts_node_symbol (node);
  scm_remember_upto_here_1 (s_tree);
  return scm_from_uint16 (sym);
}

static SCM
gm_ts_node_flags (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-flags";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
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
  scm_remember_upto_here_1 (s_tree);
  return scm_from_uint32 (flags);
}

static SCM
gm_ts_node_range (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-range";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  uint32_t sb = ts_node_start_byte (node);
  uint32_t eb = ts_node_end_byte (node);
  TSPoint sp = ts_node_start_point (node);
  TSPoint ep = ts_node_end_point (node);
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
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  uint32_t total = ts_node_child_count (node);
  uint32_t named = ts_node_named_child_count (node);
  scm_remember_upto_here_1 (s_tree);
  return scm_cons (scm_from_uint32 (total), scm_from_uint32 (named));
}

static SCM
gm_ts_node_child (SCM s_tree, SCM s_node_bv, SCM s_idx)
{
  static const char fn[] = "gm-ts-node-child";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  uint32_t idx = scm_to_uint32 (s_idx);
  TSNode child = ts_node_child (node, idx);
  scm_remember_upto_here_1 (s_tree);
  return encode_ts_node (child);
}

static SCM
gm_ts_node_named_child (SCM s_tree, SCM s_node_bv, SCM s_idx)
{
  static const char fn[] = "gm-ts-node-named-child";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  uint32_t idx = scm_to_uint32 (s_idx);
  TSNode child = ts_node_named_child (node, idx);
  scm_remember_upto_here_1 (s_tree);
  return encode_ts_node (child);
}

static SCM
gm_ts_node_child_by_field_name (SCM s_tree, SCM s_node_bv, SCM s_name_bv)
{
  static const char fn[] = "gm-ts-node-child-by-field-name";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  if (!scm_is_bytevector (s_name_bv))
    scm_wrong_type_arg_msg (fn, 3, s_name_bv, "bytevector");
  const char *name = (const char *) SCM_BYTEVECTOR_CONTENTS (s_name_bv);
  uint32_t nlen = (uint32_t) SCM_BYTEVECTOR_LENGTH (s_name_bv);
  TSNode child = ts_node_child_by_field_name (node, name, nlen);
  scm_remember_upto_here_2 (s_tree, s_name_bv);
  return encode_ts_node (child);
}

static SCM
gm_ts_node_parent (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-parent";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  TSNode p = ts_node_parent (node);
  scm_remember_upto_here_1 (s_tree);
  return encode_ts_node (p);
}

static SCM
gm_ts_node_next_named_sibling (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-next-named-sibling";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  TSNode sib = ts_node_next_named_sibling (node);
  scm_remember_upto_here_1 (s_tree);
  return encode_ts_node (sib);
}

static SCM
gm_ts_node_prev_named_sibling (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-prev-named-sibling";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  TSNode sib = ts_node_prev_named_sibling (node);
  scm_remember_upto_here_1 (s_tree);
  return encode_ts_node (sib);
}

static SCM
gm_ts_node_descendant_for_byte_range (SCM s_tree, SCM s_node_bv, SCM s_start, SCM s_end)
{
  static const char fn[] = "gm-ts-node-descendant-for-byte-range";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  uint32_t sb = scm_to_uint32 (s_start);
  uint32_t eb = scm_to_uint32 (s_end);
  TSNode desc = ts_node_descendant_for_byte_range (node, sb, eb);
  scm_remember_upto_here_1 (s_tree);
  return encode_ts_node (desc);
}

static SCM
gm_ts_node_named_descendant_for_byte_range (SCM s_tree, SCM s_node_bv, SCM s_start, SCM s_end)
{
  static const char fn[] = "gm-ts-node-named-descendant-for-byte-range";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  uint32_t sb = scm_to_uint32 (s_start);
  uint32_t eb = scm_to_uint32 (s_end);
  TSNode desc = ts_node_named_descendant_for_byte_range (node, sb, eb);
  scm_remember_upto_here_1 (s_tree);
  return encode_ts_node (desc);
}

static SCM
gm_ts_node_sexp (SCM s_tree, SCM s_node_bv)
{
  static const char fn[] = "gm-ts-node-sexp";
  TSNode node = decode_ts_node_checked (s_tree, s_node_bv, fn);
  char *sexp = ts_node_string (node);
  scm_remember_upto_here_1 (s_tree);
  if (!sexp)
    return gm_utf8_to_scm_lossy ("", 0U);
  SCM res = gm_utf8_to_scm_lossy (sexp, strlen (sexp));
  free (sexp);
  return res;
}

/* ============================================================================
 * 5. Query Compilation & Batched Packed u32vector Viewport Captures
 * ============================================================================ */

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

  const char *src = (const char *) SCM_BYTEVECTOR_CONTENTS (s_source_bv);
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
  return scm_make_foreign_object_1 (ts_query_type, (void *) tok);
}

static SCM
gm_ts_query_p (SCM obj)
{
  return scm_from_bool (SCM_IS_A_P (obj, ts_query_type));
}

static SCM
gm_ts_query_free_x (SCM obj)
{
  scm_assert_foreign_object_type (ts_query_type, obj);
  ts_query_finalizer (obj);
  return SCM_BOOL_T;
}

static SCM
gm_ts_query_capture_names (SCM s_query)
{
  static const char fn[] = "gm-ts-query-capture-names";
  gm_ts_query_wrap_t *qw = ts_query_lookup (s_query, 1, fn);
  uint32_t n = qw->capture_count;
  SCM vec = scm_c_make_vector ((size_t) n, SCM_BOOL_F);
  for (uint32_t i = 0U; i < n; i++)
    {
      uint32_t nlen = 0U;
      const char *name = ts_query_capture_name_for_id (qw->query, i, &nlen);
      SCM str = gm_utf8_to_scm_lossy (name ? name : "", (size_t) nlen);
      scm_c_vector_set_x (vec, (size_t) i, scm_string_to_symbol (str));
    }
  scm_remember_upto_here_1 (s_query);
  return vec;
}

static SCM
gm_ts_query_pattern_count (SCM s_query)
{
  static const char fn[] = "gm-ts-query-pattern-count";
  gm_ts_query_wrap_t *qw = ts_query_lookup (s_query, 1, fn);
  uint32_t n = qw->pattern_count;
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
  gm_ts_query_wrap_t *qw = ts_query_lookup (s_query, 1, fn);
  gm_ts_tree_wrap_t *tw = ts_tree_lookup (s_tree, 2, fn);

  TSNode target_node = scm_is_false (s_node_bv_or_f)
                         ? ts_tree_root_node (tw->tree)
                         : decode_ts_node_checked (s_tree, s_node_bv_or_f, fn);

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
      scm_t_array_handle lh;
      size_t llen = 0U;
      ssize_t linc = 0;
      const uint32_t *lim = scm_u32vector_elements (s_limits_u32, &lh, &llen, &linc);
      if (linc == 1 && llen >= 1U && lim[0] > 0U)
        max_captures = lim[0];
      if (linc == 1 && llen >= 2U)
        match_limit = lim[1];
      if (linc == 1 && llen >= 3U)
        max_start_depth = lim[2];
      scm_array_handle_release (&lh);
    }

  int own_cursor = 0;
  TSQueryCursor *cursor = NULL;
  if (pthread_mutex_trylock (&qw->cursor_lock) == 0)
    {
      cursor = qw->cursor;
    }
  else
    {
      cursor = ts_query_cursor_new ();
      if (!cursor)
        scm_misc_error (fn, "out of memory", SCM_EOL);
      own_cursor = 1;
    }

  ts_query_cursor_set_byte_range (cursor, start_byte, end_byte);
  ts_query_cursor_set_match_limit (cursor, (match_limit > 0U) ? match_limit : UINT32_MAX);
  ts_query_cursor_set_max_start_depth (cursor, (max_start_depth > 0U) ? max_start_depth : UINT32_MAX);

  ts_query_cursor_exec (cursor, qw->query, target_node);

  uint32_t stack_buf[256U * 8U];
  uint32_t *buf = stack_buf;
  size_t cap = 256U;
  size_t count = 0U;
  int heap_alloc = 0;

  TSQueryMatch match;
  uint32_t cap_idx_in_match = 0U;
  while (count < (size_t) max_captures
         && ts_query_cursor_next_capture (cursor, &match, &cap_idx_in_match))
    {
      const TSQueryCapture *c = &match.captures[cap_idx_in_match];
      TSNode cn = c->node;
      uint32_t n_sb = ts_node_start_byte (cn);
      uint32_t n_eb = ts_node_end_byte (cn);
      /* Keep captures overlapping [start_byte, end_byte] (including zero-width at boundary). */
      if (n_eb < start_byte || n_sb > end_byte)
        continue;
      if (n_eb == start_byte && n_sb < start_byte)
        continue;
      if (n_sb == end_byte && n_eb > end_byte)
        continue;

      if (count == cap)
        {
          size_t new_cap = cap * 2U;
          if (new_cap > (size_t) max_captures)
            new_cap = (size_t) max_captures;
          uint32_t *nb;
          if (!heap_alloc)
            {
              nb = (uint32_t *) malloc (new_cap * 8U * sizeof (uint32_t));
              if (!nb)
                {
                  if (own_cursor)
                    ts_query_cursor_delete (cursor);
                  else
                    pthread_mutex_unlock (&qw->cursor_lock);
                  scm_misc_error (fn, "out of memory", SCM_EOL);
                }
              memcpy (nb, stack_buf, count * 8U * sizeof (uint32_t));
              heap_alloc = 1;
            }
          else
            {
              nb = (uint32_t *) realloc (buf, new_cap * 8U * sizeof (uint32_t));
              if (!nb)
                {
                  free (buf);
                  if (own_cursor)
                    ts_query_cursor_delete (cursor);
                  else
                    pthread_mutex_unlock (&qw->cursor_lock);
                  scm_misc_error (fn, "out of memory", SCM_EOL);
                }
            }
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

  if (own_cursor)
    ts_query_cursor_delete (cursor);
  else
    pthread_mutex_unlock (&qw->cursor_lock);
  scm_remember_upto_here_2 (s_query, s_tree);
  scm_remember_upto_here_2 (s_node_bv_or_f, s_limits_u32);

  SCM out = scm_make_u32vector (scm_from_size_t (count * 8U), SCM_UNDEFINED);
  if (count > 0U)
    {
      scm_t_array_handle oh;
      size_t olen = 0U;
      ssize_t oinc = 0;
      uint32_t *dst = scm_u32vector_writable_elements (out, &oh, &olen, &oinc);
      memcpy (dst, buf, count * 8U * sizeof (uint32_t));
      scm_array_handle_release (&oh);
    }
  if (heap_alloc)
    free (buf);
  return out;
}

void
gm_init_treesitter (void)
{
  if (!ts_parser_type_init)
    {
      ts_parser_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-ts-parser>"),
                                      scm_list_1 (scm_from_utf8_symbol ("handle")),
                                      ts_parser_finalizer));
      scm_gc_register_root (&ts_parser_type);
      ts_parser_type_init = 1;
    }
  if (!ts_tree_type_init)
    {
      ts_tree_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-ts-tree>"),
                                      scm_list_1 (scm_from_utf8_symbol ("handle")),
                                      ts_tree_finalizer));
      scm_gc_register_root (&ts_tree_type);
      ts_tree_type_init = 1;
    }
  if (!ts_query_type_init)
    {
      ts_query_type = scm_permanent_object (
        scm_make_foreign_object_type (scm_from_utf8_symbol ("<gm-ts-query>"),
                                      scm_list_1 (scm_from_utf8_symbol ("handle")),
                                      ts_query_finalizer));
      scm_gc_register_root (&ts_query_type);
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
