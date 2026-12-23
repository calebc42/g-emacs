/* guixmacs --- Audited RFC 3629 / Unicode §3.9 UTF-8 & raw-bytes C11 boundary
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * This is the SOLE file in c/kernel/ permitted to call scm_from_*string* or
 * scm_to_*string*. All untrusted OS/external byte sequences pass through here.
 */

#include "kernel.h"

#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern char **environ;

#define GM_UTF8_STACK_CAP 1024

static pthread_mutex_t g_env_lock = PTHREAD_MUTEX_INITIALIZER;

static int gm_raw_argv_initialized = 0;
static int gm_raw_argc = 0;
static char **gm_raw_argv_copy = NULL;

gm_utf8_status_t
gm_utf8_next_step (const uint8_t *s, size_t rem, size_t *out_len)
{
  if (rem == 0)
    {
      *out_len = 0;
      return GM_UTF8_OK;
    }

  uint8_t b0 = s[0];
  if (b0 <= 0x7F)
    {
      *out_len = 1;
      return GM_UTF8_OK;
    }

  if (b0 < 0xC2 || b0 > 0xF4)
    {
      *out_len = 1;
      return GM_UTF8_INVALID;
    }

  if (b0 <= 0xDF)
    {
      if (rem < 2)
        {
          *out_len = 1;
          return GM_UTF8_INCOMPLETE;
        }
      if ((s[1] & 0xC0) != 0x80)
        {
          *out_len = 1;
          return GM_UTF8_INVALID;
        }
      *out_len = 2;
      return GM_UTF8_OK;
    }

  if (b0 <= 0xEF)
    {
      if (rem < 2)
        {
          *out_len = 1;
          return GM_UTF8_INCOMPLETE;
        }
      uint8_t lo1 = (b0 == 0xE0) ? 0xA0 : 0x80;
      uint8_t hi1 = (b0 == 0xED) ? 0x9F : 0xBF;
      if (s[1] < lo1 || s[1] > hi1)
        {
          *out_len = 1;
          return GM_UTF8_INVALID;
        }
      if (rem < 3)
        {
          *out_len = 2;
          return GM_UTF8_INCOMPLETE;
        }
      if ((s[2] & 0xC0) != 0x80)
        {
          *out_len = 2;
          return GM_UTF8_INVALID;
        }
      *out_len = 3;
      return GM_UTF8_OK;
    }

  /* 0xF0 <= b0 <= 0xF4 */
  if (rem < 2)
    {
      *out_len = 1;
      return GM_UTF8_INCOMPLETE;
    }
  {
    uint8_t lo1 = (b0 == 0xF0) ? 0x90 : 0x80;
    uint8_t hi1 = (b0 == 0xF4) ? 0x8F : 0xBF;
    if (s[1] < lo1 || s[1] > hi1)
      {
        *out_len = 1;
        return GM_UTF8_INVALID;
      }
  }
  if (rem < 3)
    {
      *out_len = 2;
      return GM_UTF8_INCOMPLETE;
    }
  if ((s[2] & 0xC0) != 0x80)
    {
      *out_len = 2;
      return GM_UTF8_INVALID;
    }
  if (rem < 4)
    {
      *out_len = 3;
      return GM_UTF8_INCOMPLETE;
    }
  if ((s[3] & 0xC0) != 0x80)
    {
      *out_len = 3;
      return GM_UTF8_INVALID;
    }
  *out_len = 4;
  return GM_UTF8_OK;
}

size_t
gm_utf8_trailing_incomplete_len (const uint8_t *s, size_t len)
{
  if (len == 0)
    return 0;

  size_t max_back = len < 3 ? len : 3;
  for (size_t back = 1; back <= max_back; back++)
    {
      uint8_t b = s[len - back];
      if ((b & 0xC0) != 0x80)
        {
          size_t step_len = 0;
          gm_utf8_status_t st = gm_utf8_next_step (s + (len - back), back, &step_len);
          return (st == GM_UTF8_INCOMPLETE && step_len == back) ? back : 0;
        }
    }
  return 0;
}

static void
write_lossy_sanitized (const uint8_t *u, size_t len, uint8_t *dst)
{
  size_t pos = 0;
  size_t wpos = 0;
  while (pos < len)
    {
      if (u[pos] <= 0x7F)
        {
          dst[wpos++] = u[pos++];
          continue;
        }
      size_t step_len = 0;
      gm_utf8_status_t st = gm_utf8_next_step (u + pos, len - pos, &step_len);
      if (st == GM_UTF8_OK)
        {
          memcpy (dst + wpos, u + pos, step_len);
          wpos += step_len;
          pos += step_len;
        }
      else
        {
          dst[wpos++] = 0xEF;
          dst[wpos++] = 0xBF;
          dst[wpos++] = 0xBD;
          pos += step_len;
        }
    }
}

/* Convert an IMMUTABLE C buffer of exact length LEN to a Guile string using
 * Unicode §3.9 maximal-subpart U+FFFD replacement. Preserves embedded 0x00. */
SCM
gm_utf8_to_scm_lossy (const char *s, size_t len)
{
  if (len == 0 || !s)
    return scm_from_utf8_stringn ("", 0);

  const uint8_t *u = (const uint8_t *) s;
  size_t pos = 0;
  size_t out_len = 0;
  int all_valid = 1;

  while (pos < len)
    {
      if (u[pos] <= 0x7F)
        {
          if (out_len > SIZE_MAX - 1U)
            scm_misc_error ("gm_utf8_to_scm_lossy", "UTF-8 output size overflow", SCM_EOL);
          pos++;
          out_len++;
          continue;
        }
      size_t step_len = 0;
      gm_utf8_status_t st = gm_utf8_next_step (u + pos, len - pos, &step_len);
      if (st == GM_UTF8_OK)
        {
          if (out_len > SIZE_MAX - step_len)
            scm_misc_error ("gm_utf8_to_scm_lossy", "UTF-8 output size overflow", SCM_EOL);
          pos += step_len;
          out_len += step_len;
        }
      else
        {
          all_valid = 0;
          if (out_len > SIZE_MAX - 3U)
            scm_misc_error ("gm_utf8_to_scm_lossy", "UTF-8 output size overflow", SCM_EOL);
          pos += step_len;
          out_len += 3U;
        }
    }

  if (all_valid)
    return scm_from_utf8_stringn (s, len);

  if (out_len <= GM_UTF8_STACK_CAP)
    {
      uint8_t stack_out[GM_UTF8_STACK_CAP];
      write_lossy_sanitized (u, len, stack_out);
      return scm_from_utf8_stringn ((const char *) stack_out, out_len);
    }

  uint8_t *heap_out = (uint8_t *) malloc (out_len);
  if (!heap_out)
    scm_misc_error ("gm_utf8_to_scm_lossy", "out of memory", SCM_EOL);
  write_lossy_sanitized (u, len, heap_out);

  scm_dynwind_begin (0);
  scm_dynwind_free (heap_out);
  SCM res = scm_from_utf8_stringn ((const char *) heap_out, out_len);
  scm_dynwind_end ();
  return res;
}

char *
gm_scm_string_to_c_nulfree (SCM obj, const char *func_name, int arg_pos)
{
  if (!scm_is_string (obj))
    scm_wrong_type_arg_msg (func_name, arg_pos, obj, "string");

  size_t slen = 0;
  char *raw = scm_to_utf8_stringn (obj, &slen);
  if (slen > 0 && memchr (raw, '\0', slen) != NULL)
    {
      free (raw);
      scm_misc_error (func_name, "string contains NUL character", scm_list_1 (obj));
    }
  if (slen == SIZE_MAX)
    {
      free (raw);
      scm_misc_error (func_name, "out of memory", SCM_EOL);
    }

  char *out = (char *) malloc (slen + 1);
  if (!out)
    {
      free (raw);
      scm_misc_error (func_name, "out of memory", SCM_EOL);
    }
  if (slen > 0)
    memcpy (out, raw, slen);
  out[slen] = '\0';
  free (raw);
  return out;
}

char *
gm_scm_to_c_bytes (SCM obj, const char *func_name, int arg_pos)
{
  if (scm_is_string (obj))
    return gm_scm_string_to_c_nulfree (obj, func_name, arg_pos);

  if (scm_is_bytevector (obj))
    {
      size_t blen = SCM_BYTEVECTOR_LENGTH (obj);
      if (blen == SIZE_MAX)
        scm_misc_error (func_name, "out of memory", SCM_EOL);
      char *out = (char *) malloc (blen + 1U);
      if (!out)
        scm_misc_error (func_name, "out of memory", SCM_EOL);
      if (blen > 0)
        {
          const uint8_t *src = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (obj);
          memcpy (out, src, blen);
        }
      out[blen] = '\0';
      scm_remember_upto_here_1 (obj);
      if (blen > 0 && memchr (out, '\0', blen) != NULL)
        {
          free (out);
          scm_misc_error (func_name, "bytevector contains NUL byte", scm_list_1 (obj));
        }
      return out;
    }

  scm_wrong_type_arg_msg (func_name, arg_pos, obj, "string or bytevector");
  return NULL;
}

GM_API void
gm_kernel_set_raw_argv (int argc, char *const *argv)
{
  if (gm_raw_argv_copy)
    {
      for (int i = 0; i < gm_raw_argc; i++)
        free (gm_raw_argv_copy[i]);
      free (gm_raw_argv_copy);
      gm_raw_argv_copy = NULL;
      gm_raw_argc = 0;
    }

  if (argc <= 0 || !argv)
    {
      gm_raw_argv_initialized = 1;
      return;
    }

  char **copy = (char **) calloc ((size_t) argc, sizeof (char *));
  if (!copy)
    {
      gm_raw_argv_initialized = 0;
      return;
    }

  for (int i = 0; i < argc; i++)
    {
      const char *arg = argv[i] ? argv[i] : "";
      copy[i] = strdup (arg);
      if (!copy[i])
        {
          for (int j = 0; j < i; j++)
            free (copy[j]);
          free (copy);
          gm_raw_argv_initialized = 0;
          return;
        }
    }

  gm_raw_argv_copy = copy;
  gm_raw_argc = argc;
  gm_raw_argv_initialized = 1;
}

/* --- Scheme gsubrs --- */

static SCM
gm_utf8_valid_p (SCM s_bv, SCM s_start, SCM s_count)
{
  const uint8_t *ptr = NULL;
  size_t count = 0;
  gm_bytevector_slice (s_bv, 1, s_start, s_count, &ptr, &count, "gm-utf8-valid?");

  size_t pos = 0;
  int valid = 1;
  while (pos < count)
    {
      if (ptr[pos] <= 0x7F)
        {
          pos++;
          continue;
        }
      size_t step_len = 0;
      gm_utf8_status_t st = gm_utf8_next_step (ptr + pos, count - pos, &step_len);
      if (st != GM_UTF8_OK)
        {
          valid = 0;
          break;
        }
      pos += step_len;
    }

  scm_remember_upto_here_1 (s_bv);
  return scm_from_bool (valid);
}

static SCM
gm_utf8_scan_prefix (SCM s_bv, SCM s_start, SCM s_count)
{
  const uint8_t *ptr = NULL;
  size_t count = 0;
  gm_bytevector_slice (s_bv, 1, s_start, s_count, &ptr, &count, "gm-utf8-scan-prefix");

  size_t pos = 0;
  gm_utf8_status_t final_st = GM_UTF8_OK;
  size_t final_step = 0;

  while (pos < count)
    {
      if (ptr[pos] <= 0x7F)
        {
          pos++;
          continue;
        }
      size_t step_len = 0;
      gm_utf8_status_t st = gm_utf8_next_step (ptr + pos, count - pos, &step_len);
      if (st != GM_UTF8_OK)
        {
          final_st = st;
          final_step = step_len;
          break;
        }
      pos += step_len;
    }

  scm_remember_upto_here_1 (s_bv);

  const char *st_name = "complete";
  if (final_st == GM_UTF8_INCOMPLETE)
    st_name = "incomplete";
  else if (final_st == GM_UTF8_INVALID)
    st_name = "invalid";

  return scm_values (scm_list_3 (scm_from_size_t (pos),
                                 scm_from_utf8_symbol (st_name),
                                 scm_from_size_t (final_step)));
}

static SCM
gm_utf8_trailing_incomplete (SCM s_bv, SCM s_start, SCM s_count)
{
  const uint8_t *ptr = NULL;
  size_t count = 0;
  gm_bytevector_slice (s_bv, 1, s_start, s_count, &ptr, &count, "gm-utf8-trailing-incomplete");

  size_t tail = gm_utf8_trailing_incomplete_len (ptr, count);
  scm_remember_upto_here_1 (s_bv);
  return scm_from_size_t (tail);
}

static SCM
gm_utf8_decode_lossy (SCM s_bv, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-utf8-decode-lossy";
  const uint8_t *ptr = NULL;
  size_t count = 0;
  gm_bytevector_slice (s_bv, 1, s_start, s_count, &ptr, &count, fn);

  if (count == 0)
    {
      scm_remember_upto_here_1 (s_bv);
      return scm_from_utf8_stringn ("", 0);
    }

  if (count <= GM_UTF8_STACK_CAP)
    {
      uint8_t snap[GM_UTF8_STACK_CAP];
      memcpy (snap, ptr, count);
      scm_remember_upto_here_1 (s_bv);
      return gm_utf8_to_scm_lossy ((const char *) snap, count);
    }

  uint8_t *snap = (uint8_t *) malloc (count);
  if (!snap)
    {
      scm_remember_upto_here_1 (s_bv);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  memcpy (snap, ptr, count);
  scm_remember_upto_here_1 (s_bv);

  scm_dynwind_begin (0);
  scm_dynwind_free (snap);
  SCM res = gm_utf8_to_scm_lossy ((const char *) snap, count);
  scm_dynwind_end ();
  return res;
}

static SCM
decode_strict_from_snapshot (const uint8_t *buf, size_t count)
{
  size_t pos = 0;
  while (pos < count)
    {
      if (buf[pos] <= 0x7F)
        {
          pos++;
          continue;
        }
      size_t step_len = 0;
      gm_utf8_status_t st = gm_utf8_next_step (buf + pos, count - pos, &step_len);
      if (st != GM_UTF8_OK)
        return scm_values (scm_list_2 (SCM_BOOL_F, scm_from_size_t (pos)));
      pos += step_len;
    }

  SCM str = scm_from_utf8_stringn ((const char *) buf, count);
  return scm_values (scm_list_2 (str, SCM_BOOL_F));
}

static SCM
gm_utf8_decode_strict (SCM s_bv, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-utf8-decode-strict";
  const uint8_t *ptr = NULL;
  size_t count = 0;
  gm_bytevector_slice (s_bv, 1, s_start, s_count, &ptr, &count, fn);

  if (count == 0)
    {
      scm_remember_upto_here_1 (s_bv);
      return scm_values (scm_list_2 (scm_from_utf8_stringn ("", 0), SCM_BOOL_F));
    }

  if (count <= GM_UTF8_STACK_CAP)
    {
      uint8_t snap[GM_UTF8_STACK_CAP];
      memcpy (snap, ptr, count);
      scm_remember_upto_here_1 (s_bv);
      return decode_strict_from_snapshot (snap, count);
    }

  uint8_t *snap = (uint8_t *) malloc (count);
  if (!snap)
    {
      scm_remember_upto_here_1 (s_bv);
      scm_misc_error (fn, "out of memory", SCM_EOL);
    }
  memcpy (snap, ptr, count);
  scm_remember_upto_here_1 (s_bv);

  scm_dynwind_begin (0);
  scm_dynwind_free (snap);
  SCM res = decode_strict_from_snapshot (snap, count);
  scm_dynwind_end ();
  return res;
}

static SCM
gm_raw_argv (void)
{
  if (!gm_raw_argv_initialized)
    return SCM_BOOL_F;

  SCM acc = SCM_EOL;
  for (int i = gm_raw_argc - 1; i >= 0; i--)
    {
      const char *arg = gm_raw_argv_copy[i];
      size_t alen = strlen (arg);
      SCM bv = scm_c_make_bytevector (alen);
      if (alen > 0)
        memcpy (SCM_BYTEVECTOR_CONTENTS (bv), arg, alen);
      acc = scm_cons (bv, acc);
    }
  return acc;
}

char **
gm_copy_process_environ (void)
{
  pthread_mutex_lock (&g_env_lock);
  char **src = environ;
  size_t count = 0;
  if (src)
    {
      while (src[count] != NULL)
        count++;
    }
  if (count > (SIZE_MAX / sizeof (char *)) - 1U)
    {
      pthread_mutex_unlock (&g_env_lock);
      errno = ENOMEM;
      return NULL;
    }
  char **copy = (char **) calloc (count + 1U, sizeof (char *));
  if (!copy)
    {
      pthread_mutex_unlock (&g_env_lock);
      errno = ENOMEM;
      return NULL;
    }
  for (size_t i = 0; i < count; i++)
    {
      copy[i] = strdup (src[i]);
      if (!copy[i])
        {
          for (size_t j = 0; j < i; j++)
            free (copy[j]);
          free (copy);
          pthread_mutex_unlock (&g_env_lock);
          errno = ENOMEM;
          return NULL;
        }
    }
  copy[count] = NULL;
  pthread_mutex_unlock (&g_env_lock);
  return copy;
}

char *
gm_getenv_dup (const char *name)
{
  if (!name || name[0] == '\0' || strchr (name, '=') != NULL)
    return NULL;
  pthread_mutex_lock (&g_env_lock);
  const char *val = getenv (name);
  char *copy = val ? strdup (val) : NULL;
  pthread_mutex_unlock (&g_env_lock);
  return copy;
}

static SCM
gm_getenv_bytes (SCM s_name)
{
  static const char fn[] = "gm-getenv-bytes";
  char *cname = gm_scm_to_c_bytes (s_name, fn, 1);
  if (cname[0] == '\0' || strchr (cname, '=') != NULL)
    {
      free (cname);
      return SCM_BOOL_F;
    }

  char stack_copy[GM_UTF8_STACK_CAP];
  char *heap_copy = NULL;
  const char *snap = NULL;
  size_t vlen = 0;
  int oom = 0;

  pthread_mutex_lock (&g_env_lock);
  const char *val = getenv (cname);
  if (val)
    {
      vlen = strlen (val);
      if (vlen <= sizeof (stack_copy))
        {
          if (vlen > 0)
            memcpy (stack_copy, val, vlen);
          snap = stack_copy;
        }
      else
        {
          heap_copy = (char *) malloc (vlen);
          if (!heap_copy)
            oom = 1;
          else
            {
              memcpy (heap_copy, val, vlen);
              snap = heap_copy;
            }
        }
    }
  pthread_mutex_unlock (&g_env_lock);
  free (cname);

  if (oom)
    scm_misc_error (fn, "out of memory", SCM_EOL);
  if (!snap)
    return SCM_BOOL_F;

  if (heap_copy)
    {
      scm_dynwind_begin (0);
      scm_dynwind_free (heap_copy);
      SCM bv = scm_c_make_bytevector (vlen);
      if (vlen > 0)
        memcpy (SCM_BYTEVECTOR_CONTENTS (bv), heap_copy, vlen);
      scm_remember_upto_here_1 (bv);
      scm_dynwind_end ();
      return bv;
    }

  SCM bv = scm_c_make_bytevector (vlen);
  if (vlen > 0)
    memcpy (SCM_BYTEVECTOR_CONTENTS (bv), stack_copy, vlen);
  scm_remember_upto_here_1 (bv);
  return bv;
}

void
gm_init_utf8 (void)
{
  GM_DEF_GSUBR ("gm-utf8-valid?", 1, 2, 0, gm_utf8_valid_p);
  GM_DEF_GSUBR ("gm-utf8-scan-prefix", 1, 2, 0, gm_utf8_scan_prefix);
  GM_DEF_GSUBR ("gm-utf8-trailing-incomplete", 1, 2, 0, gm_utf8_trailing_incomplete);
  GM_DEF_GSUBR ("gm-utf8-decode-lossy", 1, 2, 0, gm_utf8_decode_lossy);
  GM_DEF_GSUBR ("gm-utf8-decode-strict", 1, 2, 0, gm_utf8_decode_strict);
  GM_DEF_GSUBR ("gm-raw-argv", 0, 0, 0, gm_raw_argv);
  GM_DEF_GSUBR ("gm-getenv-bytes", 1, 0, 0, gm_getenv_bytes);
}
