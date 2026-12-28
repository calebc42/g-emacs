/* guixmacs --- Pure-C11 UAX #29 extended grapheme clusters, widths & word wrapper
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * Uses build-time generated 2-stage .rodata tables from unicode_tables.h.
 * Zero runtime libunistring dependency, zero C-to-Scheme upcalls (INV-C1),
 * zero SCM fields in C structs/unions (INV-C3), zero scm_from_utf8_string* (INV-U1).
 */

#include "kernel.h"
#include "unicode_tables.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

#define GM_MAX_CONT_INDENT 256U
#define GM_CONT_INDENT_HEADROOM 8U

#define GM_SEG_BUFFER      0U
#define GM_SEG_TAB_SPACES  1U
#define GM_SEG_WRAP_PREFIX 2U

typedef struct
{
  uint8_t kind;
  uint32_t b0;
  uint32_t b1;
  uint32_t c0;
  uint32_t c1;
} gm_seg_t;

typedef struct
{
  int started;
  uint8_t prev_gbp;
  uint8_t ri_run;
  uint8_t ep_state;
  uint8_t incb_state;
} gm_gbreak_state_t;

static int
gbreak_step (gm_gbreak_state_t *st, uint16_t entry)
{
  uint8_t cur_gbp = GM_UNI_GBP (entry);
  uint8_t cur_incb = GM_UNI_INCB (entry);
  uint32_t cur_ep = GM_UNI_EXT_PICT (entry);

  if (!st->started)
    {
      st->started = 1;
      st->prev_gbp = cur_gbp;
      st->ri_run = (cur_gbp == GM_GBP_RI) ? 1U : 0U;
      st->ep_state = cur_ep ? 1U : 0U;
      st->incb_state = (cur_incb == GM_INCB_CONSONANT) ? 1U : 0U;
      return 1;
    }

  uint8_t pg = st->prev_gbp;
  uint8_t prev_ri = st->ri_run;
  uint8_t prev_ep = st->ep_state;
  uint8_t prev_incb = st->incb_state;

  int brk;
  if (pg == GM_GBP_CR && cur_gbp == GM_GBP_LF)
    brk = 0; /* GB3 */
  else if (pg == GM_GBP_CONTROL || pg == GM_GBP_CR || pg == GM_GBP_LF)
    brk = 1; /* GB4 */
  else if (cur_gbp == GM_GBP_CONTROL || cur_gbp == GM_GBP_CR || cur_gbp == GM_GBP_LF)
    brk = 1; /* GB5 */
  else if (pg == GM_GBP_L
           && (cur_gbp == GM_GBP_L || cur_gbp == GM_GBP_V
               || cur_gbp == GM_GBP_LV || cur_gbp == GM_GBP_LVT))
    brk = 0; /* GB6 */
  else if ((pg == GM_GBP_LV || pg == GM_GBP_V)
           && (cur_gbp == GM_GBP_V || cur_gbp == GM_GBP_T))
    brk = 0; /* GB7 */
  else if ((pg == GM_GBP_LVT || pg == GM_GBP_T) && cur_gbp == GM_GBP_T)
    brk = 0; /* GB8 */
  else if (cur_gbp == GM_GBP_EXTEND || cur_gbp == GM_GBP_ZWJ)
    brk = 0; /* GB9 */
  else if (cur_gbp == GM_GBP_SPACINGMARK)
    brk = 0; /* GB9a */
  else if (pg == GM_GBP_PREPEND)
    brk = 0; /* GB9b */
  else if (prev_incb == 2U && cur_incb == GM_INCB_CONSONANT)
    brk = 0; /* GB9c */
  else if (prev_ep == 2U && cur_ep)
    brk = 0; /* GB11 */
  else if (pg == GM_GBP_RI && cur_gbp == GM_GBP_RI && (prev_ri & 1U) == 1U)
    brk = 0; /* GB12/GB13 */
  else
    brk = 1; /* GB999 */

  st->prev_gbp = cur_gbp;
  st->ri_run = (cur_gbp == GM_GBP_RI)
                 ? ((pg == GM_GBP_RI) ? (uint8_t) (prev_ri + 1U) : 1U)
                 : 0U;

  if (cur_ep)
    st->ep_state = 1U;
  else if (prev_ep == 1U && cur_gbp == GM_GBP_EXTEND)
    st->ep_state = 1U;
  else if (prev_ep == 1U && cur_gbp == GM_GBP_ZWJ)
    st->ep_state = 2U;
  else
    st->ep_state = 0U;

  if (cur_incb == GM_INCB_CONSONANT)
    st->incb_state = 1U;
  else if (cur_incb == GM_INCB_LINKER)
    st->incb_state = (prev_incb == 1U || prev_incb == 2U) ? 2U : 0U;
  else if (cur_incb == GM_INCB_EXTEND)
    st->incb_state = prev_incb;
  else
    st->incb_state = 0U;

  return brk;
}

typedef struct
{
  uint32_t width;
  uint8_t is_ws;
  uint8_t is_brk;
} gm_cluster_metrics_t;

typedef struct
{
  uint32_t cp_count;
  uint32_t first_cp_width;
  uint32_t width_sum;
  uint8_t first_gbp;
  uint8_t second_gbp;
  uint8_t first_ep;
  uint8_t first_is_ws;
  uint8_t first_is_brk;
  uint8_t has_vs15;
  uint8_t has_vs16;
  uint8_t has_keycap;
  uint8_t has_zwj_ep;
  uint8_t has_hangul_lead;
} gm_cluster_acc_t;

static inline void
cluster_acc_start (gm_cluster_acc_t *acc, uint32_t cp, uint16_t entry)
{
  uint8_t gbp = GM_UNI_GBP (entry);
  uint32_t w = GM_UNI_WIDTH (entry);
  acc->cp_count = 1U;
  acc->first_cp_width = w;
  acc->width_sum = w;
  acc->first_gbp = gbp;
  acc->second_gbp = 0U;
  acc->first_ep = (uint8_t) GM_UNI_EXT_PICT (entry);
  acc->first_is_ws = (uint8_t) GM_UNI_IS_WS (entry);
  acc->first_is_brk = (uint8_t) GM_UNI_BRK_AFTER (entry);
  acc->has_vs15 = (cp == 0xFE0EU) ? 1U : 0U;
  acc->has_vs16 = (cp == 0xFE0FU) ? 1U : 0U;
  acc->has_keycap = (cp == 0x20E3U) ? 1U : 0U;
  acc->has_zwj_ep = 0U;
  acc->has_hangul_lead = (gbp == GM_GBP_L || gbp == GM_GBP_LV || gbp == GM_GBP_LVT) ? 1U : 0U;
}

static inline void
cluster_acc_add (gm_cluster_acc_t *acc, uint32_t cp, uint16_t entry, uint8_t prev_ep_state)
{
  uint8_t gbp = GM_UNI_GBP (entry);
  uint32_t w = GM_UNI_WIDTH (entry);
  if (acc->cp_count == 1U)
    acc->second_gbp = gbp;
  acc->cp_count++;
  acc->width_sum += w;
  if (cp == 0xFE0EU)
    acc->has_vs15 = 1U;
  else if (cp == 0xFE0FU)
    acc->has_vs16 = 1U;
  else if (cp == 0x20E3U)
    acc->has_keycap = 1U;
  if (prev_ep_state == 2U && GM_UNI_EXT_PICT (entry))
    acc->has_zwj_ep = 1U;
  if (gbp == GM_GBP_L || gbp == GM_GBP_LV || gbp == GM_GBP_LVT)
    acc->has_hangul_lead = 1U;
}

static inline gm_cluster_metrics_t
cluster_acc_finish (const gm_cluster_acc_t *acc)
{
  gm_cluster_metrics_t m;
  m.is_ws = acc->first_is_ws;
  m.is_brk = acc->first_is_brk;

  if (acc->cp_count == 1U)
    {
      m.width = acc->first_cp_width;
      return m;
    }

  if (acc->first_gbp == GM_GBP_RI && acc->second_gbp == GM_GBP_RI)
    {
      m.width = 2U;
      return m;
    }

  if (acc->has_keycap)
    {
      m.width = 2U;
      return m;
    }

  if (acc->first_ep || acc->has_zwj_ep)
    {
      if (acc->has_vs15 && !acc->has_vs16 && !acc->has_zwj_ep)
        m.width = 1U;
      else if (acc->first_cp_width == 2U || acc->has_vs16 || acc->has_zwj_ep)
        m.width = 2U;
      else
        m.width = acc->first_cp_width;
      return m;
    }

  if (acc->has_hangul_lead)
    {
      m.width = 2U;
      return m;
    }

  m.width = acc->width_sum;
  return m;
}

/* Decode one valid UTF-8 codepoint starting at s[0..rem). On invalid/incomplete
 * byte, returns U+FFFD with *out_len = 1. */
static inline uint32_t
utf8_decode_one (const uint8_t *s, size_t rem, size_t *out_len)
{
  uint8_t b0 = s[0];
  if (b0 < 0x80U)
    {
      *out_len = 1U;
      return (uint32_t) b0;
    }
  if (b0 >= 0xC2U && b0 <= 0xDFU && rem >= 2U && (s[1] & 0xC0U) == 0x80U)
    {
      *out_len = 2U;
      return (((uint32_t) (b0 & 0x1FU)) << 6U) | ((uint32_t) (s[1] & 0x3FU));
    }
  if (b0 >= 0xE0U && b0 <= 0xEFU && rem >= 3U
      && (s[1] & 0xC0U) == 0x80U && (s[2] & 0xC0U) == 0x80U)
    {
      uint32_t cp = (((uint32_t) (b0 & 0x0FU)) << 12U)
                    | (((uint32_t) (s[1] & 0x3FU)) << 6U)
                    | ((uint32_t) (s[2] & 0x3FU));
      if (cp >= 0x800U && (cp < 0xD800U || cp > 0xDFFFU))
        {
          *out_len = 3U;
          return cp;
        }
    }
  if (b0 >= 0xF0U && b0 <= 0xF4U && rem >= 4U
      && (s[1] & 0xC0U) == 0x80U && (s[2] & 0xC0U) == 0x80U && (s[3] & 0xC0U) == 0x80U)
    {
      uint32_t cp = (((uint32_t) (b0 & 0x07U)) << 18U)
                    | (((uint32_t) (s[1] & 0x3FU)) << 12U)
                    | (((uint32_t) (s[2] & 0x3FU)) << 6U)
                    | ((uint32_t) (s[3] & 0x3FU));
      if (cp >= 0x10000U && cp <= 0x10FFFFU)
        {
          *out_len = 4U;
          return cp;
        }
    }
  *out_len = 1U;
  return 0xFFFDU;
}

/* Read the next complete UAX #29 grapheme cluster starting at bv[pos..len).
 * Returns byte length consumed (> 0) and writes metrics to *out_m. */
static size_t
utf8_next_cluster (const uint8_t *bv, size_t pos, size_t len, gm_cluster_metrics_t *out_m)
{
  size_t c_len = 0U;
  uint32_t cp = utf8_decode_one (bv + pos, len - pos, &c_len);
  uint16_t entry = gm_unicode_lookup (cp);

  /* Fast path for plain ASCII followed by ASCII non-combining (99% of code). */
  size_t cur = pos + c_len;
  if (cp < 0x80U && cp != 0x0DU
      && (cur >= len || (bv[cur] < 0x80U && bv[cur] >= 0x20U && bv[cur] < 0x7FU)))
    {
      out_m->width = GM_UNI_WIDTH (entry);
      out_m->is_ws = (uint8_t) GM_UNI_IS_WS (entry);
      out_m->is_brk = (uint8_t) GM_UNI_BRK_AFTER (entry);
      return c_len;
    }

  gm_gbreak_state_t st;
  memset (&st, 0, sizeof (st));
  (void) gbreak_step (&st, entry);

  gm_cluster_acc_t acc;
  cluster_acc_start (&acc, cp, entry);

  while (cur < len)
    {
      size_t n_len = 0U;
      uint32_t next_cp = utf8_decode_one (bv + cur, len - cur, &n_len);
      uint16_t next_entry = gm_unicode_lookup (next_cp);
      uint8_t prev_ep_state = st.ep_state;
      if (gbreak_step (&st, next_entry))
        break;
      cluster_acc_add (&acc, next_cp, next_entry, prev_ep_state);
      cur += n_len;
    }

  *out_m = cluster_acc_finish (&acc);
  return cur - pos;
}

/* ============================================================================
 * Scheme Primitives
 * ============================================================================ */

static SCM
gm_unicode_char_width (SCM s_arg)
{
  uint32_t cp;
  if (SCM_CHARP (s_arg))
    cp = (uint32_t) SCM_CHAR (s_arg);
  else
    cp = scm_to_uint32 (s_arg);
  return scm_from_unsigned_integer (GM_UNI_WIDTH (gm_unicode_lookup (cp)));
}

static SCM
gm_string_measure_graphemes (SCM s_str, SCM s_start_col, SCM s_max_width)
{
  if (!scm_is_string (s_str))
    scm_wrong_type_arg ("gm-string-measure-graphemes", 1, s_str);
  size_t len = scm_c_string_length (s_str);
  size_t col = scm_to_size_t (s_start_col);
  int bounded = !scm_is_false (s_max_width);
  size_t max_w = bounded ? scm_to_size_t (s_max_width) : 0U;

  if (len == 0U)
    return scm_cons (scm_from_size_t (0U), scm_from_size_t (col));

  gm_gbreak_state_t st;
  memset (&st, 0, sizeof (st));
  gm_cluster_acc_t acc;
  memset (&acc, 0, sizeof (acc));

  size_t cluster_start = 0U;
  uint32_t cp0 = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, 0U));
  uint16_t e0 = gm_unicode_lookup (cp0);
  (void) gbreak_step (&st, e0);
  cluster_acc_start (&acc, cp0, e0);

  for (size_t i = 1U; i <= len; i++)
    {
      if (i == len)
        {
          gm_cluster_metrics_t m = cluster_acc_finish (&acc);
          if (bounded && col > max_w)
            return scm_cons (scm_from_size_t (cluster_start), scm_from_size_t (col));
          if (bounded && (m.width > max_w - col))
            return scm_cons (scm_from_size_t (cluster_start), scm_from_size_t (col));
          col += m.width;
          return scm_cons (scm_from_size_t (len), scm_from_size_t (col));
        }

      uint32_t cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, i));
      uint16_t entry = gm_unicode_lookup (cp);
      uint8_t prev_ep = st.ep_state;
      if (gbreak_step (&st, entry))
        {
          gm_cluster_metrics_t m = cluster_acc_finish (&acc);
          if (bounded && (col > max_w || m.width > max_w - col))
            return scm_cons (scm_from_size_t (cluster_start), scm_from_size_t (col));
          col += m.width;
          cluster_start = i;
          cluster_acc_start (&acc, cp, entry);
        }
      else
        {
          cluster_acc_add (&acc, cp, entry, prev_ep);
        }
    }

  return scm_cons (scm_from_size_t (len), scm_from_size_t (col));
}

/* Returns (cons snapped-idx first-grapheme-end-idx) for STR and TARGET-IDX. */
static SCM
gm_string_grapheme_info (SCM s_str, SCM s_target)
{
  if (!scm_is_string (s_str))
    scm_wrong_type_arg ("gm-string-grapheme-info", 1, s_str);
  size_t len = scm_c_string_length (s_str);
  size_t target = scm_to_size_t (s_target);
  if (target > len)
    target = len;

  if (len == 0U)
    return scm_cons (scm_from_size_t (0U), scm_from_size_t (0U));

  gm_gbreak_state_t st;
  memset (&st, 0, sizeof (st));
  uint32_t cp0 = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, 0U));
  (void) gbreak_step (&st, gm_unicode_lookup (cp0));

  size_t first_end = len;
  int found_first = 0;
  size_t snapped = 0U;

  for (size_t i = 1U; i < len; i++)
    {
      uint32_t cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, i));
      if (gbreak_step (&st, gm_unicode_lookup (cp)))
        {
          if (!found_first)
            {
              first_end = i;
              found_first = 1;
            }
          if (i <= target)
            snapped = i;
          else if (found_first)
            break;
        }
    }
  if (target == len)
    snapped = len;

  return scm_cons (scm_from_size_t (snapped), scm_from_size_t (first_end));
}

/* Returns ascending list of ALL UAX #29 grapheme boundaries (0 ... len). */
static SCM
gm_string_grapheme_boundaries (SCM s_str)
{
  if (!scm_is_string (s_str))
    scm_wrong_type_arg ("gm-string-grapheme-boundaries", 1, s_str);
  size_t len = scm_c_string_length (s_str);
  if (len == 0U)
    return scm_list_1 (scm_from_size_t (0U));

  SCM rev = scm_list_1 (scm_from_size_t (0U));
  gm_gbreak_state_t st;
  memset (&st, 0, sizeof (st));
  uint32_t cp0 = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, 0U));
  (void) gbreak_step (&st, gm_unicode_lookup (cp0));

  for (size_t i = 1U; i < len; i++)
    {
      uint32_t cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, i));
      if (gbreak_step (&st, gm_unicode_lookup (cp)))
        rev = scm_cons (scm_from_size_t (i), rev);
    }
  rev = scm_cons (scm_from_size_t (len), rev);
  return scm_reverse_x (rev, SCM_EOL);
}

/* Returns ascending list of char indices (0 < k <= len) after default break
 * grapheme clusters (whitespace, '-', U+2010, U+00AD, U+200B). */
static SCM
gm_string_default_breaks (SCM s_str)
{
  if (!scm_is_string (s_str))
    scm_wrong_type_arg ("gm-string-default-breaks", 1, s_str);
  size_t len = scm_c_string_length (s_str);
  if (len == 0U)
    return SCM_EOL;

  SCM rev = SCM_EOL;
  gm_gbreak_state_t st;
  memset (&st, 0, sizeof (st));
  uint32_t cp0 = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, 0U));
  uint16_t e0 = gm_unicode_lookup (cp0);
  (void) gbreak_step (&st, e0);
  uint8_t cur_brk = (uint8_t) GM_UNI_BRK_AFTER (e0);

  for (size_t i = 1U; i < len; i++)
    {
      uint32_t cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, i));
      uint16_t e = gm_unicode_lookup (cp);
      if (gbreak_step (&st, e))
        {
          if (cur_brk)
            rev = scm_cons (scm_from_size_t (i), rev);
          cur_brk = (uint8_t) GM_UNI_BRK_AFTER (e);
        }
    }
  if (cur_brk)
    rev = scm_cons (scm_from_size_t (len), rev);
  return scm_reverse_x (rev, SCM_EOL);
}

/* Returns end char index of first visible non-whitespace grapheme in STR, or #f. */
static SCM
gm_string_first_non_ws_end (SCM s_str)
{
  if (!scm_is_string (s_str))
    scm_wrong_type_arg ("gm-string-first-non-ws-end", 1, s_str);
  size_t len = scm_c_string_length (s_str);
  if (len == 0U)
    return SCM_BOOL_F;

  gm_gbreak_state_t st;
  memset (&st, 0, sizeof (st));
  gm_cluster_acc_t acc;
  memset (&acc, 0, sizeof (acc));

  uint32_t cp0 = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, 0U));
  uint16_t e0 = gm_unicode_lookup (cp0);
  (void) gbreak_step (&st, e0);
  cluster_acc_start (&acc, cp0, e0);

  for (size_t i = 1U; i <= len; i++)
    {
      if (i == len)
        {
          gm_cluster_metrics_t m = cluster_acc_finish (&acc);
          return (!m.is_ws && m.width > 0U) ? scm_from_size_t (len) : SCM_BOOL_F;
        }
      uint32_t cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, i));
      uint16_t e = gm_unicode_lookup (cp);
      uint8_t prev_ep = st.ep_state;
      if (gbreak_step (&st, e))
        {
          gm_cluster_metrics_t m = cluster_acc_finish (&acc);
          if (!m.is_ws && m.width > 0U)
            return scm_from_size_t (i);
          cluster_acc_start (&acc, cp, e);
        }
      else
        {
          cluster_acc_add (&acc, cp, e, prev_ep);
        }
    }
  return SCM_BOOL_F;
}

static int
cmp_size_t (const void *a, const void *b)
{
  size_t xa = *(const size_t *) a;
  size_t xb = *(const size_t *) b;
  return (xa < xb) ? -1 : ((xa > xb) ? 1 : 0);
}

/* Filter/sort/dedup candidate integer break offsets for STR to valid UAX #29
 * grapheme cluster boundaries in (0 .. len]. */
static SCM
gm_string_align_breaks (SCM s_str, SCM s_cands)
{
  if (!scm_is_string (s_str))
    scm_wrong_type_arg ("gm-string-align-breaks", 1, s_str);
  if (scm_is_null (s_cands))
    return SCM_EOL;
  size_t len = scm_c_string_length (s_str);
  if (len == 0U)
    return SCM_EOL;

  long n_raw = scm_ilength (s_cands);
  if (n_raw < 0)
    scm_wrong_type_arg ("gm-string-align-breaks", 2, s_cands);
  if (n_raw == 0)
    return SCM_EOL;

  size_t n = (size_t) n_raw;
  size_t stack_buf[64];
  size_t *cands = (n <= 64U) ? stack_buf : (size_t *) malloc (n * sizeof (size_t));
  if (!cands)
    scm_misc_error ("gm-string-align-breaks", "out of memory", SCM_EOL);

  size_t count = 0U;
  SCM lst = s_cands;
  int need_sort = 0;
  size_t prev = 0U;
  while (scm_is_pair (lst))
    {
      SCM item = SCM_CAR (lst);
      if (!scm_is_integer (item) || !scm_is_true (scm_exact_p (item)))
        {
          if (cands != stack_buf)
            free (cands);
          scm_wrong_type_arg ("gm-string-align-breaks", 2, s_cands);
        }
      ssize_t v = scm_to_ssize_t (item);
      if (v > 0 && (size_t) v <= len)
        {
          size_t sv = (size_t) v;
          if (count > 0U && sv < prev)
            need_sort = 1;
          cands[count++] = sv;
          prev = sv;
        }
      lst = SCM_CDR (lst);
    }

  if (count == 0U)
    {
      if (cands != stack_buf)
        free (cands);
      return SCM_EOL;
    }

  if (need_sort)
    qsort (cands, count, sizeof (size_t), cmp_size_t);

  /* Dedup in place */
  size_t ucount = 1U;
  for (size_t i = 1U; i < count; i++)
    {
      if (cands[i] != cands[ucount - 1U])
        cands[ucount++] = cands[i];
    }

  /* Walk UAX #29 boundaries in parallel with sorted cands. */
  SCM rev = SCM_EOL;
  gm_gbreak_state_t st;
  memset (&st, 0, sizeof (st));
  uint32_t cp0 = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, 0U));
  (void) gbreak_step (&st, gm_unicode_lookup (cp0));

  size_t ci = 0U;
  for (size_t i = 1U; i < len && ci < ucount; i++)
    {
      uint32_t cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, i));
      if (gbreak_step (&st, gm_unicode_lookup (cp)))
        {
          while (ci < ucount && cands[ci] < i)
            ci++;
          if (ci < ucount && cands[ci] == i)
            {
              rev = scm_cons (scm_from_size_t (i), rev);
              ci++;
            }
        }
    }
  while (ci < ucount && cands[ci] < len)
    ci++;
  if (ci < ucount && cands[ci] == len)
    rev = scm_cons (scm_from_size_t (len), rev);

  if (cands != stack_buf)
    free (cands);
  return scm_reverse_x (rev, SCM_EOL);
}

/* Fast memchr wrapper for newline scanning in project-undecorated-rope-fast. */
static SCM
gm_bv_find_byte (SCM s_bv, SCM s_start, SCM s_end, SCM s_byte)
{
  if (!scm_is_bytevector (s_bv))
    scm_wrong_type_arg ("gm-bv-find-byte", 1, s_bv);
  size_t bv_len = SCM_BYTEVECTOR_LENGTH (s_bv);
  size_t start = scm_to_size_t (s_start);
  size_t end = scm_to_size_t (s_end);
  unsigned int target = scm_to_uint (s_byte);
  if (start > bv_len || end > bv_len || start > end)
    scm_out_of_range ("gm-bv-find-byte", s_end);
  if (target > 255U)
    scm_out_of_range ("gm-bv-find-byte", s_byte);
  if (start == end)
    return SCM_BOOL_F;
  const uint8_t *base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv);
  const void *hit = memchr (base + start, (int) target, end - start);
  if (!hit)
    return SCM_BOOL_F;
  return scm_from_size_t ((size_t) ((const uint8_t *) hit - base));
}

/* ============================================================================
 * Fast Single-Pass C11 Undecorated Line Wrapper (gm-utf8-wrap-line!)
 * ============================================================================ */

typedef struct
{
  gm_seg_t *segs;
  size_t count;
  size_t cap;
  gm_seg_t inline_buf[16];
} gm_seg_vec_t;

static void
seg_vec_init (gm_seg_vec_t *v)
{
  v->segs = v->inline_buf;
  v->count = 0U;
  v->cap = 16U;
}

static void
seg_vec_free (gm_seg_vec_t *v)
{
  if (v->segs != v->inline_buf)
    free (v->segs);
}

static int
seg_vec_push (gm_seg_vec_t *v, gm_seg_t seg)
{
  if (v->count >= v->cap)
    {
      size_t new_cap = v->cap * 2U;
      if (new_cap < v->cap)
        return 0;
      gm_seg_t *nb;
      if (v->segs == v->inline_buf)
        {
          nb = (gm_seg_t *) malloc (new_cap * sizeof (gm_seg_t));
          if (!nb)
            return 0;
          memcpy (nb, v->inline_buf, v->count * sizeof (gm_seg_t));
        }
      else
        {
          nb = (gm_seg_t *) realloc (v->segs, new_cap * sizeof (gm_seg_t));
          if (!nb)
            return 0;
        }
      v->segs = nb;
      v->cap = new_cap;
    }
  v->segs[v->count++] = seg;
  return 1;
}

static inline void
emit_row (uint32_t *out, size_t out_cap, size_t *out_pos, int *overflow,
          size_t *nrows, uint32_t is_wrap, uint32_t rel_b_end, uint32_t cols,
          const gm_seg_vec_t *sv)
{
  uint32_t n_segs;
  if (sv->count == 0U)
    n_segs = 0U;
  else if (sv->count == 1U
           && sv->segs[0].kind == GM_SEG_BUFFER
           && sv->segs[0].b0 == 0U
           && sv->segs[0].b1 == rel_b_end
           && sv->segs[0].c0 == 0U
           && sv->segs[0].c1 == cols)
    n_segs = 0U;
  else
    n_segs = (uint32_t) sv->count;

  size_t need = 4U + (size_t) n_segs * 5U;
  size_t p = *out_pos;
  *out_pos = p + need;
  (*nrows)++;

  if (*overflow || p + need > out_cap)
    {
      *overflow = 1;
      return;
    }

  out[p + 0U] = is_wrap;
  out[p + 1U] = rel_b_end;
  out[p + 2U] = cols;
  out[p + 3U] = n_segs;
  size_t sp = p + 4U;
  for (uint32_t i = 0U; i < n_segs; i++)
    {
      out[sp + 0U] = (uint32_t) sv->segs[i].kind;
      out[sp + 1U] = sv->segs[i].b0;
      out[sp + 2U] = sv->segs[i].b1;
      out[sp + 3U] = sv->segs[i].c0;
      out[sp + 4U] = sv->segs[i].c1;
      sp += 5U;
    }
}

static uint32_t
compute_eff_cont_indent (const uint8_t *bv, size_t len, uint32_t tab_width,
                         uint32_t wrap_width, int cont_arg)
{
  if (wrap_width == 0U)
    return 0U;

  uint32_t raw = 0U;
  if (cont_arg < 0)
    {
      /* 'same: leading spaces and tabs up to GM_MAX_CONT_INDENT */
      uint32_t ws_col = 0U;
      for (size_t i = 0U; i < len && ws_col < GM_MAX_CONT_INDENT; i++)
        {
          uint8_t b = bv[i];
          if (b == ' ')
            ws_col += 1U;
          else if (b == '\t')
            ws_col += (tab_width - (ws_col % tab_width));
          else
            break;
        }
      raw = (ws_col > GM_MAX_CONT_INDENT) ? GM_MAX_CONT_INDENT : ws_col;
    }
  else
    {
      raw = ((uint32_t) cont_arg > GM_MAX_CONT_INDENT)
              ? GM_MAX_CONT_INDENT
              : (uint32_t) cont_arg;
    }

  if (raw == 0U)
    return 0U;
  if ((uint64_t) raw + (uint64_t) GM_CONT_INDENT_HEADROOM <= (uint64_t) wrap_width)
    return raw;
  return 0U;
}

static int
row_reset (gm_seg_vec_t *sv, uint32_t is_wrap, uint32_t eff_indent,
           uint32_t *cur_col, uint32_t *row_start_col,
           int *has_non_ws, int *pref_valid)
{
  sv->count = 0U;
  *has_non_ws = 0;
  *pref_valid = 0;
  if (is_wrap && eff_indent > 0U)
    {
      gm_seg_t pfx;
      pfx.kind = GM_SEG_WRAP_PREFIX;
      pfx.b0 = 0U;
      pfx.b1 = 0U;
      pfx.c0 = 0U;
      pfx.c1 = eff_indent;
      if (!seg_vec_push (sv, pfx))
        return 0;
      *cur_col = eff_indent;
      *row_start_col = eff_indent;
    }
  else
    {
      *cur_col = 0U;
      *row_start_col = 0U;
    }
  return 1;
}

static SCM
gm_utf8_wrap_line_x (SCM s_bv, SCM s_off, SCM s_len,
                     SCM s_tab_w, SCM s_wrap_w,
                     SCM s_cont_indent, SCM s_word_wrap,
                     SCM s_out_u32)
{
  size_t off = 0U;
  size_t len = 0U;
  gm_bytevector_slice_bounds (s_bv, 1, s_off, s_len, &off, &len, "gm-utf8-wrap-line!");
  gm_assert_mutable_bytevector (s_out_u32, 8, "gm-utf8-wrap-line!");

  uint32_t tab_width = scm_to_uint32 (s_tab_w);
  if (tab_width == 0U)
    scm_out_of_range ("gm-utf8-wrap-line!", s_tab_w);
  uint32_t wrap_width = scm_to_uint32 (s_wrap_w);
  int cont_arg = scm_to_int (s_cont_indent);
  int word_wrap = scm_is_true (s_word_wrap);

  if (len > (size_t) UINT32_MAX)
    scm_misc_error ("gm-utf8-wrap-line!", "line exceeds 32-bit offset range", SCM_EOL);

  size_t out_bytes = SCM_BYTEVECTOR_LENGTH (s_out_u32);
  size_t out_cap = out_bytes / sizeof (uint32_t);
  uint32_t *out = (uint32_t *) SCM_BYTEVECTOR_CONTENTS (s_out_u32);
  const uint8_t *bv = (len == 0U)
                        ? NULL
                        : ((const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv) + off);

  size_t out_pos = 0U;
  size_t nrows = 0U;
  int overflow = 0;

  if (len == 0U)
    {
      gm_seg_vec_t empty;
      seg_vec_init (&empty);
      emit_row (out, out_cap, &out_pos, &overflow, &nrows, 0U, 0U, 0U, &empty);
      if (overflow)
        return scm_from_int64 (-(int64_t) out_pos);
      return scm_from_size_t (nrows);
    }

  uint32_t eff_indent = compute_eff_cont_indent (bv, len, tab_width, wrap_width, cont_arg);

  gm_seg_vec_t sv;
  seg_vec_init (&sv);

  uint32_t is_wrap = 0U;
  size_t row_b_start = 0U;
  uint32_t cur_col = 0U;
  uint32_t row_start_col = 0U;
  int has_non_ws = 0;

  int pref_valid = 0;
  size_t pref_b_end = 0U;
  uint32_t pref_col = 0U;
  size_t pref_seg_count = 0U;
  gm_seg_t pref_last_seg;
  memset (&pref_last_seg, 0, sizeof (pref_last_seg));

  size_t b_pos = 0U;
  while (b_pos < len)
    {
      uint8_t b0 = bv[b_pos];
      if (b0 == '\t')
        {
          if (wrap_width > 0U && cur_col >= wrap_width)
            {
              if (word_wrap && pref_valid)
                {
                  sv.count = pref_seg_count;
                  if (sv.count > 0U)
                    sv.segs[sv.count - 1U] = pref_last_seg;
                  emit_row (out, out_cap, &out_pos, &overflow, &nrows,
                            is_wrap, (uint32_t) (pref_b_end - row_b_start), pref_col, &sv);
                  is_wrap = 1U;
                  row_b_start = pref_b_end;
                  b_pos = pref_b_end;
                }
              else if (cur_col > row_start_col)
                {
                  emit_row (out, out_cap, &out_pos, &overflow, &nrows,
                            is_wrap, (uint32_t) (b_pos - row_b_start), cur_col, &sv);
                  is_wrap = 1U;
                  row_b_start = b_pos;
                }
              if (!row_reset (&sv, is_wrap, eff_indent, &cur_col, &row_start_col,
                              &has_non_ws, &pref_valid))
                {
                  seg_vec_free (&sv);
                  scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
                }
              continue;
            }

          uint32_t nspaces = tab_width - (cur_col % tab_width);
          if (wrap_width == 0U || (uint64_t) cur_col + (uint64_t) nspaces <= (uint64_t) wrap_width)
            {
              gm_seg_t ts;
              ts.kind = GM_SEG_TAB_SPACES;
              ts.b0 = (uint32_t) (b_pos - row_b_start);
              ts.b1 = (uint32_t) (b_pos + 1U - row_b_start);
              ts.c0 = cur_col;
              ts.c1 = cur_col + nspaces;
              if (!seg_vec_push (&sv, ts))
                {
                  seg_vec_free (&sv);
                  scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
                }
              cur_col += nspaces;
              b_pos += 1U;
              if (word_wrap && has_non_ws)
                {
                  pref_valid = 1;
                  pref_b_end = b_pos;
                  pref_col = cur_col;
                  pref_seg_count = sv.count;
                  pref_last_seg = sv.segs[sv.count - 1U];
                }
            }
          else if (word_wrap && pref_valid)
            {
              sv.count = pref_seg_count;
              if (sv.count > 0U)
                sv.segs[sv.count - 1U] = pref_last_seg;
              emit_row (out, out_cap, &out_pos, &overflow, &nrows,
                        is_wrap, (uint32_t) (pref_b_end - row_b_start), pref_col, &sv);
              is_wrap = 1U;
              row_b_start = pref_b_end;
              b_pos = pref_b_end;
              if (!row_reset (&sv, is_wrap, eff_indent, &cur_col, &row_start_col,
                              &has_non_ws, &pref_valid))
                {
                  seg_vec_free (&sv);
                  scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
                }
            }
          else
            {
              /* Emergency mid-tab split (preserves P2 tab wrapping behavior). */
              uint32_t rem = nspaces;
              while (rem > (wrap_width - cur_col))
                {
                  uint32_t avail = wrap_width - cur_col;
                  gm_seg_t ts;
                  ts.kind = GM_SEG_TAB_SPACES;
                  ts.b0 = (uint32_t) (b_pos - row_b_start);
                  ts.b1 = (uint32_t) (b_pos - row_b_start);
                  ts.c0 = cur_col;
                  ts.c1 = wrap_width;
                  if (!seg_vec_push (&sv, ts))
                    {
                      seg_vec_free (&sv);
                      scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
                    }
                  emit_row (out, out_cap, &out_pos, &overflow, &nrows,
                            is_wrap, (uint32_t) (b_pos - row_b_start), wrap_width, &sv);
                  is_wrap = 1U;
                  row_b_start = b_pos;
                  if (!row_reset (&sv, is_wrap, eff_indent, &cur_col, &row_start_col,
                                  &has_non_ws, &pref_valid))
                    {
                      seg_vec_free (&sv);
                      scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
                    }
                  rem -= avail;
                }
              gm_seg_t ts;
              ts.kind = GM_SEG_TAB_SPACES;
              ts.b0 = (uint32_t) (b_pos - row_b_start);
              ts.b1 = (uint32_t) (b_pos + 1U - row_b_start);
              ts.c0 = cur_col;
              ts.c1 = cur_col + rem;
              if (!seg_vec_push (&sv, ts))
                {
                  seg_vec_free (&sv);
                  scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
                }
              cur_col += rem;
              b_pos += 1U;
            }
          continue;
        }

      gm_cluster_metrics_t cm;
      size_t g_blen = utf8_next_cluster (bv, b_pos, len, &cm);
      uint32_t w = cm.width;

      if (wrap_width == 0U || (uint64_t) cur_col + (uint64_t) w <= (uint64_t) wrap_width)
        {
          uint32_t rel0 = (uint32_t) (b_pos - row_b_start);
          uint32_t rel1 = (uint32_t) (b_pos + g_blen - row_b_start);
          if (sv.count > 0U && sv.segs[sv.count - 1U].kind == GM_SEG_BUFFER)
            {
              sv.segs[sv.count - 1U].b1 = rel1;
              sv.segs[sv.count - 1U].c1 = cur_col + w;
            }
          else
            {
              gm_seg_t bs;
              bs.kind = GM_SEG_BUFFER;
              bs.b0 = rel0;
              bs.b1 = rel1;
              bs.c0 = cur_col;
              bs.c1 = cur_col + w;
              if (!seg_vec_push (&sv, bs))
                {
                  seg_vec_free (&sv);
                  scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
                }
            }
          cur_col += w;
          b_pos += g_blen;
          if (!cm.is_ws && w > 0U)
            has_non_ws = 1;
          if (word_wrap && has_non_ws && cm.is_brk)
            {
              pref_valid = 1;
              pref_b_end = b_pos;
              pref_col = cur_col;
              pref_seg_count = sv.count;
              pref_last_seg = sv.segs[sv.count - 1U];
            }
        }
      else if (word_wrap && pref_valid)
        {
          /* Wrap at preferred break opportunity. */
          sv.count = pref_seg_count;
          if (sv.count > 0U)
            sv.segs[sv.count - 1U] = pref_last_seg;
          emit_row (out, out_cap, &out_pos, &overflow, &nrows,
                    is_wrap, (uint32_t) (pref_b_end - row_b_start), pref_col, &sv);
          is_wrap = 1U;
          row_b_start = pref_b_end;
          b_pos = pref_b_end;
          if (!row_reset (&sv, is_wrap, eff_indent, &cur_col, &row_start_col,
                          &has_non_ws, &pref_valid))
            {
              seg_vec_free (&sv);
              scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
            }
        }
      else if (b_pos > row_b_start)
        {
          /* Emergency grapheme break before current cluster. */
          emit_row (out, out_cap, &out_pos, &overflow, &nrows,
                    is_wrap, (uint32_t) (b_pos - row_b_start), cur_col, &sv);
          is_wrap = 1U;
          row_b_start = b_pos;
          if (!row_reset (&sv, is_wrap, eff_indent, &cur_col, &row_start_col,
                          &has_non_ws, &pref_valid))
            {
              seg_vec_free (&sv);
              scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
            }
        }
      else
        {
          /* Anti-stall: single cluster wider than remaining width at row start. */
          uint32_t rel0 = (uint32_t) (b_pos - row_b_start);
          uint32_t rel1 = (uint32_t) (b_pos + g_blen - row_b_start);
          gm_seg_t bs;
          bs.kind = GM_SEG_BUFFER;
          bs.b0 = rel0;
          bs.b1 = rel1;
          bs.c0 = cur_col;
          bs.c1 = cur_col + w;
          if (!seg_vec_push (&sv, bs))
            {
              seg_vec_free (&sv);
              scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
            }
          cur_col += w;
          b_pos += g_blen;
          if (b_pos < len)
            {
              emit_row (out, out_cap, &out_pos, &overflow, &nrows,
                        is_wrap, (uint32_t) (b_pos - row_b_start), cur_col, &sv);
              is_wrap = 1U;
              row_b_start = b_pos;
              if (!row_reset (&sv, is_wrap, eff_indent, &cur_col, &row_start_col,
                              &has_non_ws, &pref_valid))
                {
                  seg_vec_free (&sv);
                  scm_misc_error ("gm-utf8-wrap-line!", "out of memory", SCM_EOL);
                }
            }
        }
    }

  emit_row (out, out_cap, &out_pos, &overflow, &nrows,
            is_wrap, (uint32_t) (len - row_b_start), cur_col, &sv);
  seg_vec_free (&sv);

  if (overflow)
    return scm_from_int64 (-(int64_t) out_pos);
  return scm_from_size_t (nrows);
}

/* ============================================================================
 * Zero-Allocation UAX #29 Cluster Scanners for TextSurface (M2C-1)
 *   Output layout: 4 x uint32_t per cluster:
 *     [0] start offset (bytes for utf8, chars for string, relative to slice start)
 *     [1] length       (bytes for utf8, chars for string)
 *     [2] display width (0, 1, or 2)
 *     [3] single codepoint (0..0x10FFFF) or 0xFFFFFFFFU for multi-cp cluster
 *   Returns cluster count (>= 0), or -required_u32_words (< 0) on overflow.
 * ============================================================================ */

static SCM
gm_utf8_scan_clusters_x (SCM s_bv, SCM s_off, SCM s_len, SCM s_out_u32)
{
  size_t off = 0U;
  size_t len = 0U;
  gm_bytevector_slice_bounds (s_bv, 1, s_off, s_len, &off, &len, "gm-utf8-scan-clusters!");
  gm_assert_mutable_bytevector (s_out_u32, 4, "gm-utf8-scan-clusters!");
  size_t out_bytes = SCM_BYTEVECTOR_LENGTH (s_out_u32);
  if ((out_bytes & 3U) != 0U)
    scm_wrong_type_arg_msg ("gm-utf8-scan-clusters!", 4, s_out_u32, "u32vector");
  size_t out_cap = out_bytes / sizeof (uint32_t);
  if (len == 0U)
    return scm_from_size_t (0U);
  if (len > (size_t) UINT32_MAX)
    scm_misc_error ("gm-utf8-scan-clusters!", "slice exceeds 32-bit offset range", SCM_EOL);

  const uint8_t *bv = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv) + off;
  uint32_t *out = (uint32_t *) SCM_BYTEVECTOR_CONTENTS (s_out_u32);
  size_t pos = 0U;
  size_t out_pos = 0U;
  size_t n_clusters = 0U;
  int overflow = 0;

  while (pos < len)
    {
      size_t c_len = 0U;
      uint32_t cp = utf8_decode_one (bv + pos, len - pos, &c_len);
      uint16_t entry = gm_unicode_lookup (cp);
      size_t cur = pos + c_len;
      uint32_t width;
      uint32_t cp_field;

      if (cp < 0x80U && cp != 0x0DU
          && (cur >= len || (bv[cur] < 0x80U && bv[cur] >= 0x20U && bv[cur] < 0x7FU)))
        {
          width = GM_UNI_WIDTH (entry);
          cp_field = cp;
        }
      else
        {
          gm_gbreak_state_t st;
          memset (&st, 0, sizeof (st));
          (void) gbreak_step (&st, entry);
          gm_cluster_acc_t acc;
          cluster_acc_start (&acc, cp, entry);

          while (cur < len)
            {
              size_t n_len = 0U;
              uint32_t next_cp = utf8_decode_one (bv + cur, len - cur, &n_len);
              uint16_t next_entry = gm_unicode_lookup (next_cp);
              uint8_t prev_ep_state = st.ep_state;
              if (gbreak_step (&st, next_entry))
                break;
              cluster_acc_add (&acc, next_cp, next_entry, prev_ep_state);
              cur += n_len;
            }
          gm_cluster_metrics_t cm = cluster_acc_finish (&acc);
          width = cm.width;
          cp_field = (acc.cp_count == 1U) ? cp : 0xFFFFFFFFU;
        }

      if (!overflow && out_pos + 4U <= out_cap)
        {
          out[out_pos + 0U] = (uint32_t) pos;
          out[out_pos + 1U] = (uint32_t) (cur - pos);
          out[out_pos + 2U] = width;
          out[out_pos + 3U] = cp_field;
        }
      else
        {
          overflow = 1;
        }
      out_pos += 4U;
      n_clusters++;
      pos = cur;
    }

  scm_remember_upto_here_2 (s_bv, s_out_u32);
  if (overflow)
    return scm_from_int64 (-(int64_t) out_pos);
  return scm_from_size_t (n_clusters);
}

static SCM
gm_string_scan_clusters_x (SCM s_str, SCM s_start, SCM s_end, SCM s_out_u32)
{
  if (!scm_is_string (s_str))
    scm_wrong_type_arg ("gm-string-scan-clusters!", 1, s_str);
  size_t slen = scm_c_string_length (s_str);
  size_t start = scm_to_size_t (s_start);
  size_t end = scm_to_size_t (s_end);
  if (start > slen || end > slen || start > end)
    scm_out_of_range ("gm-string-scan-clusters!", s_end);
  gm_assert_mutable_bytevector (s_out_u32, 4, "gm-string-scan-clusters!");
  size_t out_bytes = SCM_BYTEVECTOR_LENGTH (s_out_u32);
  if ((out_bytes & 3U) != 0U)
    scm_wrong_type_arg_msg ("gm-string-scan-clusters!", 4, s_out_u32, "u32vector");
  size_t out_cap = out_bytes / sizeof (uint32_t);
  if (start == end)
    return scm_from_size_t (0U);
  if ((end - start) > (size_t) UINT32_MAX)
    scm_misc_error ("gm-string-scan-clusters!", "slice exceeds 32-bit offset range", SCM_EOL);

  uint32_t *out = (uint32_t *) SCM_BYTEVECTOR_CONTENTS (s_out_u32);
  size_t pos = start;
  size_t out_pos = 0U;
  size_t n_clusters = 0U;
  int overflow = 0;

  while (pos < end)
    {
      uint32_t cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, pos));
      uint16_t entry = gm_unicode_lookup (cp);
      size_t cur = pos + 1U;
      uint32_t width;
      uint32_t cp_field;

      if (cp < 0x80U && cp != 0x0DU && cur < end)
        {
          uint32_t next_cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, cur));
          if (next_cp < 0x80U && next_cp >= 0x20U && next_cp < 0x7FU)
            {
              width = GM_UNI_WIDTH (entry);
              cp_field = cp;
              goto emit_sc;
            }
        }
      if (cp < 0x80U && cp != 0x0DU && cur >= end)
        {
          width = GM_UNI_WIDTH (entry);
          cp_field = cp;
          goto emit_sc;
        }

      {
        gm_gbreak_state_t st;
        memset (&st, 0, sizeof (st));
        (void) gbreak_step (&st, entry);
        gm_cluster_acc_t acc;
        cluster_acc_start (&acc, cp, entry);

        while (cur < end)
          {
            uint32_t next_cp = (uint32_t) SCM_CHAR (scm_c_string_ref (s_str, cur));
            uint16_t next_entry = gm_unicode_lookup (next_cp);
            uint8_t prev_ep_state = st.ep_state;
            if (gbreak_step (&st, next_entry))
              break;
            cluster_acc_add (&acc, next_cp, next_entry, prev_ep_state);
            cur++;
          }
        gm_cluster_metrics_t cm = cluster_acc_finish (&acc);
        width = cm.width;
        cp_field = (acc.cp_count == 1U) ? cp : 0xFFFFFFFFU;
      }

    emit_sc:
      if (!overflow && out_pos + 4U <= out_cap)
        {
          out[out_pos + 0U] = (uint32_t) (pos - start);
          out[out_pos + 1U] = (uint32_t) (cur - pos);
          out[out_pos + 2U] = width;
          out[out_pos + 3U] = cp_field;
        }
      else
        {
          overflow = 1;
        }
      out_pos += 4U;
      n_clusters++;
      pos = cur;
    }

  scm_remember_upto_here_2 (s_str, s_out_u32);
  if (overflow)
    return scm_from_int64 (-(int64_t) out_pos);
  return scm_from_size_t (n_clusters);
}

void
gm_init_unicode (void)
{
  GM_DEF_GSUBR ("gm-unicode-char-width", 1, 0, 0, gm_unicode_char_width);
  GM_DEF_GSUBR ("gm-string-measure-graphemes", 3, 0, 0, gm_string_measure_graphemes);
  GM_DEF_GSUBR ("gm-string-grapheme-info", 2, 0, 0, gm_string_grapheme_info);
  GM_DEF_GSUBR ("gm-string-grapheme-boundaries", 1, 0, 0, gm_string_grapheme_boundaries);
  GM_DEF_GSUBR ("gm-string-default-breaks", 1, 0, 0, gm_string_default_breaks);
  GM_DEF_GSUBR ("gm-string-first-non-ws-end", 1, 0, 0, gm_string_first_non_ws_end);
  GM_DEF_GSUBR ("gm-string-align-breaks", 2, 0, 0, gm_string_align_breaks);
  GM_DEF_GSUBR ("gm-bv-find-byte", 4, 0, 0, gm_bv_find_byte);
  GM_DEF_GSUBR ("gm-utf8-scan-clusters!", 4, 0, 0, gm_utf8_scan_clusters_x);
  GM_DEF_GSUBR ("gm-string-scan-clusters!", 4, 0, 0, gm_string_scan_clusters_x);
  scm_c_define_gsubr ("gm-utf8-wrap-line!", 8, 0, 0,
                      gm_subr ((gm_fn_t) gm_utf8_wrap_line_x));
}
