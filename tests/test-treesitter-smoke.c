/* guixmacs --- Pure-C11 Tree-sitter runtime & grammar smoke test
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include <dlfcn.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <tree_sitter/api.h>

typedef const TSLanguage *(*ts_lang_fn_t) (void);

_Static_assert (sizeof (ts_lang_fn_t) == sizeof (void *),
                "function pointer size must match void * for POSIX dlsym");

static void *
try_dlopen_in_dir (const char *dir, size_t dir_len, const char *soname)
{
  char path[4096];
  if (dir_len == 0)
    return NULL;
  while (dir_len > 1 && dir[dir_len - 1] == '/')
    dir_len--;
  int n = snprintf (path, sizeof (path), "%.*s/%s", (int) dir_len, dir, soname);
  if (n <= 0 || (size_t) n >= sizeof (path))
    return NULL;
  return dlopen (path, RTLD_NOW | RTLD_LOCAL);
}

static const TSLanguage *
open_grammar (const char *soname, const char *sym_name, void **handle_out)
{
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
          if (seg_len > 0)
            handle = try_dlopen_in_dir (cur, seg_len, soname);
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
        handle = try_dlopen_in_dir (dir, (size_t) n, soname);
    }

  if (!handle)
    handle = dlopen (soname, RTLD_NOW | RTLD_LOCAL);

  if (!handle)
    {
      const char *err = dlerror ();
      fprintf (stderr,
               "[FAIL] could not load %s (TS_GRAMMAR_PATHS=%s, GUIX_ENVIRONMENT=%s): %s\n",
               soname,
               paths ? paths : "",
               guix_env ? guix_env : "",
               err ? err : "unknown error");
      return NULL;
    }

  (void) dlerror ();
  void *sym = dlsym (handle, sym_name);
  const char *sym_err = dlerror ();
  if (sym_err != NULL || sym == NULL)
    {
      fprintf (stderr, "[FAIL] dlsym(%s, %s) failed: %s\n",
               soname, sym_name, sym_err ? sym_err : "NULL symbol");
      dlclose (handle);
      return NULL;
    }

  ts_lang_fn_t lang_fn = NULL;
  memcpy (&lang_fn, &sym, sizeof (lang_fn));

  const TSLanguage *lang = lang_fn ();
  if (lang == NULL)
    {
      fprintf (stderr, "[FAIL] %s() returned NULL TSLanguage\n", sym_name);
      dlclose (handle);
      return NULL;
    }

  *handle_out = handle;
  return lang;
}

static bool
make_single_line_edit (const char *before,
                       const char *needle,
                       const char *replacement,
                       TSInputEdit *out)
{
  const char *pos = strstr (before, needle);
  if (!pos)
    return false;

  uint32_t row = 0;
  uint32_t col = 0;
  for (const char *p = before; p < pos; p++)
    {
      if (*p == '\n')
        {
          row++;
          col = 0;
        }
      else
        {
          col++;
        }
    }

  uint32_t start_byte = (uint32_t) (pos - before);
  uint32_t old_len = (uint32_t) strlen (needle);
  uint32_t new_len = (uint32_t) strlen (replacement);

  out->start_byte = start_byte;
  out->old_end_byte = start_byte + old_len;
  out->new_end_byte = start_byte + new_len;
  out->start_point.row = row;
  out->start_point.column = col;
  out->old_end_point.row = row;
  out->old_end_point.column = col + old_len;
  out->new_end_point.row = row;
  out->new_end_point.column = col + new_len;
  return true;
}

static bool
test_grammar (const char *label,
              const char *soname,
              const char *sym_name,
              const char *expected_root,
              const char *src_before,
              const char *src_after,
              const char *edit_needle,
              const char *edit_replacement,
              const char *malformed_src,
              const char *query_src,
              uint32_t min_matches)
{
  bool ok = false;
  void *handle = NULL;
  TSParser *parser = NULL;
  TSTree *tree = NULL;
  TSTree *new_tree = NULL;
  TSTree *bad_tree = NULL;
  TSQuery *query = NULL;
  TSQueryCursor *cursor = NULL;

  const TSLanguage *lang = open_grammar (soname, sym_name, &handle);
  if (!lang)
    goto cleanup;

  uint32_t abi = ts_language_abi_version (lang);
  if (abi < TREE_SITTER_MIN_COMPATIBLE_LANGUAGE_VERSION
      || abi > TREE_SITTER_LANGUAGE_VERSION)
    {
      fprintf (stderr,
               "[FAIL] %s: ABI version %u outside compatible range [%d, %d]\n",
               label, (unsigned) abi,
               TREE_SITTER_MIN_COMPATIBLE_LANGUAGE_VERSION,
               TREE_SITTER_LANGUAGE_VERSION);
      goto cleanup;
    }

  parser = ts_parser_new ();
  if (!parser)
    {
      fprintf (stderr, "[FAIL] %s: ts_parser_new returned NULL\n", label);
      goto cleanup;
    }

  if (!ts_parser_set_language (parser, lang))
    {
      fprintf (stderr, "[FAIL] %s: ts_parser_set_language failed\n", label);
      goto cleanup;
    }

  /* 1. Initial full parse */
  tree = ts_parser_parse_string (parser, NULL, src_before,
                                 (uint32_t) strlen (src_before));
  if (!tree)
    {
      fprintf (stderr, "[FAIL] %s: initial parse returned NULL\n", label);
      goto cleanup;
    }

  TSNode root = ts_tree_root_node (tree);
  const char *root_type = ts_node_type (root);
  if (ts_node_has_error (root))
    {
      char *sexp = ts_node_string (root);
      fprintf (stderr, "[FAIL] %s: initial parse has syntax error: %s\n",
               label, sexp ? sexp : "(null)");
      free (sexp);
      goto cleanup;
    }
  if (strcmp (root_type, expected_root) != 0)
    {
      fprintf (stderr, "[FAIL] %s: expected root '%s', got '%s'\n",
               label, expected_root, root_type);
      goto cleanup;
    }

  uint32_t named_children = ts_node_named_child_count (root);
  if (named_children == 0)
    {
      fprintf (stderr, "[FAIL] %s: root node has 0 named children\n", label);
      goto cleanup;
    }

  char *sexp = ts_node_string (root);
  if (!sexp || sexp[0] == '\0')
    {
      fprintf (stderr, "[FAIL] %s: ts_node_string returned empty string\n", label);
      free (sexp);
      goto cleanup;
    }
  free (sexp);

  /* 2. Incremental edit + re-parse */
  TSInputEdit edit;
  if (!make_single_line_edit (src_before, edit_needle, edit_replacement, &edit))
    {
      fprintf (stderr, "[FAIL] %s: internal edit needle not found\n", label);
      goto cleanup;
    }
  ts_tree_edit (tree, &edit);

  new_tree = ts_parser_parse_string (parser, tree, src_after,
                                     (uint32_t) strlen (src_after));
  if (!new_tree)
    {
      fprintf (stderr, "[FAIL] %s: incremental parse returned NULL\n", label);
      goto cleanup;
    }

  TSNode new_root = ts_tree_root_node (new_tree);
  if (ts_node_has_error (new_root))
    {
      char *bad_sexp = ts_node_string (new_root);
      fprintf (stderr, "[FAIL] %s: incremental parse has syntax error: %s\n",
               label, bad_sexp ? bad_sexp : "(null)");
      free (bad_sexp);
      goto cleanup;
    }
  if (strcmp (ts_node_type (new_root), expected_root) != 0)
    {
      fprintf (stderr, "[FAIL] %s: incremental root mismatch: got '%s'\n",
               label, ts_node_type (new_root));
      goto cleanup;
    }

  uint32_t n_ranges = 0;
  TSRange *ranges = ts_tree_get_changed_ranges (tree, new_tree, &n_ranges);
  free (ranges);

  /* 3. Query compilation and execution */
  uint32_t err_off = 0;
  TSQueryError err_type = TSQueryErrorNone;
  query = ts_query_new (lang, query_src, (uint32_t) strlen (query_src),
                        &err_off, &err_type);
  if (!query || err_type != TSQueryErrorNone)
    {
      fprintf (stderr, "[FAIL] %s: ts_query_new failed (err=%d at offset %u)\n",
               label, (int) err_type, (unsigned) err_off);
      goto cleanup;
    }

  cursor = ts_query_cursor_new ();
  if (!cursor)
    {
      fprintf (stderr, "[FAIL] %s: ts_query_cursor_new returned NULL\n", label);
      goto cleanup;
    }
  ts_query_cursor_exec (cursor, query, new_root);

  uint32_t matches = 0;
  TSQueryMatch match;
  while (ts_query_cursor_next_match (cursor, &match))
    matches++;

  if (matches < min_matches)
    {
      fprintf (stderr, "[FAIL] %s: expected >= %u query matches, got %u\n",
               label, (unsigned) min_matches, (unsigned) matches);
      goto cleanup;
    }

  /* 4. Malformed input error detection */
  bad_tree = ts_parser_parse_string (parser, NULL, malformed_src,
                                     (uint32_t) strlen (malformed_src));
  if (!bad_tree || !ts_node_has_error (ts_tree_root_node (bad_tree)))
    {
      fprintf (stderr, "[FAIL] %s: expected syntax error on malformed input\n", label);
      goto cleanup;
    }

  printf ("[PASS] tree-sitter %s: abi=%u, root=%s, children=%u, changed_ranges=%u, query_matches=%u\n",
          label,
          (unsigned) abi,
          root_type,
          (unsigned) named_children,
          (unsigned) n_ranges,
          (unsigned) matches);
  ok = true;

cleanup:
  if (bad_tree)
    ts_tree_delete (bad_tree);
  if (cursor)
    ts_query_cursor_delete (cursor);
  if (query)
    ts_query_delete (query);
  if (new_tree)
    ts_tree_delete (new_tree);
  if (tree)
    ts_tree_delete (tree);
  if (parser)
    ts_parser_delete (parser);
  if (handle)
    dlclose (handle);
  return ok;
}

int
main (void)
{
  const char *scheme_before =
      ";; UTF-8 comment \xCE\xBB\n"
      "(define (add-one x) (+ x 1))\n"
      "(let ((\xCE\xBB 42)) (add-one \xCE\xBB))\n";
  const char *scheme_after =
      ";; UTF-8 comment \xCE\xBB\n"
      "(define (add-one x) (+ x 200))\n"
      "(let ((\xCE\xBB 42)) (add-one \xCE\xBB))\n";
  const char *scheme_bad = "(define (broken x (+ x 1)";
  const char *scheme_query = "(list . (symbol) @head) (number) @num";

  const char *c_before =
      "/* C11 smoke */\n"
      "int add_one(int x) {\n"
      "  return x + 1;\n"
      "}\n";
  const char *c_after =
      "/* C11 smoke */\n"
      "int add_one(int x) {\n"
      "  return x + 200;\n"
      "}\n";
  const char *c_bad = "int broken(int x { return ; ;";
  const char *c_query =
      "(function_definition declarator: "
      "  (function_declarator declarator: (identifier) @fn)) "
      "(return_statement) @ret";

  bool scheme_ok = test_grammar ("scheme",
                                 "libtree-sitter-scheme.so",
                                 "tree_sitter_scheme",
                                 "program",
                                 scheme_before,
                                 scheme_after,
                                 "1))",
                                 "200))",
                                 scheme_bad,
                                 scheme_query,
                                 4);

  bool c_ok = test_grammar ("c",
                            "libtree-sitter-c.so",
                            "tree_sitter_c",
                            "translation_unit",
                            c_before,
                            c_after,
                            "1;",
                            "200;",
                            c_bad,
                            c_query,
                            2);

  if (!scheme_ok || !c_ok)
    return 1;

  printf ("Tree-sitter smoke summary: 2 passed, 0 failed\n");
  return 0;
}
