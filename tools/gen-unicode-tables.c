/* guixmacs --- Build-time Unicode width & UAX #29 grapheme table generator
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * Linked ONLY at build time against GNU libunistring (already propagated by
 * GNU Guile). Emits pure C11 .rodata 2-stage lookup tables on stdout so
 * libguixmacs-kernel.so has zero runtime dependency on libunistring.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unictype.h>
#include <unigbrk.h>
#include <uniwidth.h>

#define UNICODE_COUNT 0x110000U
#define BLOCK_SHIFT   6U
#define BLOCK_SIZE    (1U << BLOCK_SHIFT)
#define NUM_BLOCKS    (UNICODE_COUNT / BLOCK_SIZE)

/* Stable enum values emitted into unicode_tables.h */
enum
{
  GM_GBP_OTHER = 0,
  GM_GBP_CR = 1,
  GM_GBP_LF = 2,
  GM_GBP_CONTROL = 3,
  GM_GBP_EXTEND = 4,
  GM_GBP_PREPEND = 5,
  GM_GBP_SPACINGMARK = 6,
  GM_GBP_L = 7,
  GM_GBP_V = 8,
  GM_GBP_T = 9,
  GM_GBP_LV = 10,
  GM_GBP_LVT = 11,
  GM_GBP_RI = 12,
  GM_GBP_ZWJ = 13
};

enum
{
  GM_INCB_NONE = 0,
  GM_INCB_CONSONANT = 1,
  GM_INCB_LINKER = 2,
  GM_INCB_EXTEND = 3
};

static uint8_t
map_gbp (uint32_t cp)
{
  switch (uc_graphemeclusterbreak_property (cp))
    {
    case GBP_OTHER:
      return GM_GBP_OTHER;
    case GBP_CR:
      return GM_GBP_CR;
    case GBP_LF:
      return GM_GBP_LF;
    case GBP_CONTROL:
      return GM_GBP_CONTROL;
    case GBP_EXTEND:
      return GM_GBP_EXTEND;
    case GBP_PREPEND:
      return GM_GBP_PREPEND;
    case GBP_SPACINGMARK:
      return GM_GBP_SPACINGMARK;
    case GBP_L:
      return GM_GBP_L;
    case GBP_V:
      return GM_GBP_V;
    case GBP_T:
      return GM_GBP_T;
    case GBP_LV:
      return GM_GBP_LV;
    case GBP_LVT:
      return GM_GBP_LVT;
    case GBP_RI:
      return GM_GBP_RI;
    case GBP_ZWJ:
      return GM_GBP_ZWJ;
    default:
      fprintf (stderr, "gen-unicode-tables: unknown GBP value %d for U+%04X\n",
               uc_graphemeclusterbreak_property (cp), (unsigned) cp);
      exit (1);
    }
}

static uint8_t
extract_incb (uint32_t cp, uint8_t gbp)
{
  char b3[3];
  char b4[4];
  uint32_t t_cons[3] = { cp, 0x094DU, 0x0915U };
  u32_grapheme_breaks (t_cons, 3, b3);
  int is_cons = (b3[2] == 0 && gbp != GM_GBP_PREPEND);
  if (is_cons)
    return GM_INCB_CONSONANT;

  uint32_t t_link[3] = { 0x0915U, cp, 0x0915U };
  u32_grapheme_breaks (t_link, 3, b3);
  int is_link = (b3[2] == 0 && gbp != GM_GBP_PREPEND);
  if (is_link)
    return GM_INCB_LINKER;

  if (gbp != GM_GBP_PREPEND)
    {
      uint32_t t_ext[4] = { 0x0915U, 0x094DU, cp, 0x0915U };
      u32_grapheme_breaks (t_ext, 4, b4);
      if (b4[3] == 0)
        return GM_INCB_EXTEND;
    }

  return GM_INCB_NONE;
}

static uint8_t
is_breaking_ws (uint32_t cp)
{
  if (cp == 0x0009U || cp == 0x0020U || cp == 0x1680U
      || (cp >= 0x2000U && cp <= 0x2006U)
      || (cp >= 0x2008U && cp <= 0x200AU)
      || cp == 0x205FU || cp == 0x3000U)
    return 1U;
  return 0U;
}

static uint8_t
is_default_break_after (uint32_t cp, uint8_t ws)
{
  if (ws || cp == 0x002DU || cp == 0x2010U || cp == 0x00ADU || cp == 0x200BU)
    return 1U;
  return 0U;
}

static uint16_t
compute_entry (uint32_t cp)
{
  if (cp >= 0xD800U && cp <= 0xDFFFU)
    return 1U; /* narrow OTHER */

  int w = uc_width (cp, "UTF-8");
  uint8_t width = (w <= 0) ? 0U : ((w >= 2) ? 2U : 1U);
  uint8_t gbp = map_gbp (cp);
  uint8_t incb = extract_incb (cp, gbp);
  uint8_t ext_pict = uc_is_property_extended_pictographic (cp) ? 1U : 0U;
  uint8_t ws = is_breaking_ws (cp);
  uint8_t brk = is_default_break_after (cp, ws);

  return (uint16_t) ((uint16_t) (width & 0x3U)
                     | (uint16_t) ((gbp & 0xFU) << 2U)
                     | (uint16_t) ((incb & 0x3U) << 6U)
                     | (uint16_t) ((ext_pict & 0x1U) << 8U)
                     | (uint16_t) ((ws & 0x1U) << 9U)
                     | (uint16_t) ((brk & 0x1U) << 10U));
}

/* Self-check stepper matching c/kernel/unicode.c GB1..GB13 logic. */
typedef struct
{
  int started;
  uint8_t prev_gbp;
  uint8_t ri_run;
  uint8_t ep_state;
  uint8_t incb_state;
} check_state_t;

static int
check_break (check_state_t *st, uint16_t entry)
{
  uint8_t cur_gbp = (uint8_t) ((entry >> 2U) & 0xFU);
  uint8_t cur_incb = (uint8_t) ((entry >> 6U) & 0x3U);
  uint8_t cur_ep = (uint8_t) ((entry >> 8U) & 0x1U);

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
  st->ri_run = (cur_gbp == GM_GBP_RI) ? ((pg == GM_GBP_RI) ? (uint8_t) (prev_ri + 1U) : 1U) : 0U;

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

static void
self_check_seq (const char *name, const uint32_t *seq, size_t n,
                const uint16_t *entries)
{
  char ref[32];
  if (n > sizeof (ref))
    exit (1);
  u32_grapheme_breaks (seq, n, ref);
  check_state_t st;
  memset (&st, 0, sizeof (st));
  for (size_t i = 0; i < n; i++)
    {
      int got = check_break (&st, entries[seq[i]]);
      int exp = (ref[i] != 0) ? 1 : 0;
      if (got != exp)
        {
          fprintf (stderr,
                   "gen-unicode-tables: self-check mismatch in %s at index %zu (U+%04X): got %d expected %d\n",
                   name, i, (unsigned) seq[i], got, exp);
          exit (1);
        }
    }
}

static void
run_self_checks (const uint16_t *entries)
{
  static const uint32_t s_crlf[] = { 0x000DU, 0x000AU, 0x0041U };
  static const uint32_t s_family[] = { 0x1F468U, 0x200DU, 0x1F469U, 0x200DU, 0x1F467U, 0x0061U };
  static const uint32_t s_flags[] = { 0x1F1FAU, 0x1F1F8U, 0x1F1EFU, 0x1F1F5U, 0x1F1FAU };
  static const uint32_t s_indic[] = { 0x0915U, 0x094DU, 0x0937U, 0x0915U };
  static const uint32_t s_indic_ext[] = { 0x0915U, 0x094DU, 0x200DU, 0x0937U };
  static const uint32_t s_indic3[] = { 0x0938U, 0x094DU, 0x0924U, 0x094DU, 0x0930U };
  static const uint32_t s_hangul[] = { 0x1100U, 0x1161U, 0x11A8U, 0x1100U };
  static const uint32_t s_skin[] = { 0x1F44BU, 0x1F3FBU, 0x200DU, 0x1F44BU, 0x1F3FCU };
  static const uint32_t s_heart[] = { 0x2764U, 0xFE0FU, 0x0078U };
  static const uint32_t s_prepend[] = { 0x0600U, 0x0041U, 0x0042U };
  static const uint32_t s_hebrew[] = { 0x05E9U, 0x05B8U, 0x05C1U, 0x05DCU };
  static const uint32_t s_zwj_non_ep[] = { 0x0061U, 0x200DU, 0x0062U };

  self_check_seq ("CR+LF", s_crlf, 3, entries);
  self_check_seq ("family-ZWJ", s_family, 6, entries);
  self_check_seq ("flags-RI", s_flags, 5, entries);
  self_check_seq ("indic-GB9c", s_indic, 4, entries);
  self_check_seq ("indic-ZWJ-GB9c", s_indic_ext, 4, entries);
  self_check_seq ("indic-3cons", s_indic3, 5, entries);
  self_check_seq ("hangul-LVT", s_hangul, 4, entries);
  self_check_seq ("skin-ZWJ", s_skin, 5, entries);
  self_check_seq ("heart-VS16", s_heart, 3, entries);
  self_check_seq ("arabic-prepend", s_prepend, 3, entries);
  self_check_seq ("hebrew-niqqud", s_hebrew, 4, entries);
  self_check_seq ("non-EP-ZWJ", s_zwj_non_ep, 3, entries);
}

int
main (void)
{
  uint16_t *entries = (uint16_t *) malloc (UNICODE_COUNT * sizeof (uint16_t));
  if (!entries)
    {
      fprintf (stderr, "gen-unicode-tables: out of memory\n");
      return 1;
    }

  for (uint32_t cp = 0; cp < UNICODE_COUNT; cp++)
    entries[cp] = compute_entry (cp);

  run_self_checks (entries);

  uint16_t *stage1 = (uint16_t *) malloc (NUM_BLOCKS * sizeof (uint16_t));
  uint16_t *stage2 = (uint16_t *) malloc (NUM_BLOCKS * BLOCK_SIZE * sizeof (uint16_t));
  if (!stage1 || !stage2)
    {
      fprintf (stderr, "gen-unicode-tables: out of memory\n");
      free (entries);
      free (stage1);
      free (stage2);
      return 1;
    }

  size_t n_unique = 0;
  for (size_t b = 0; b < NUM_BLOCKS; b++)
    {
      const uint16_t *blk = entries + (b * BLOCK_SIZE);
      size_t found = n_unique;
      for (size_t u = 0; u < n_unique; u++)
        {
          if (memcmp (stage2 + (u * BLOCK_SIZE), blk, BLOCK_SIZE * sizeof (uint16_t)) == 0)
            {
              found = u;
              break;
            }
        }
      if (found == n_unique)
        {
          if (n_unique >= 65535U)
            {
              fprintf (stderr, "gen-unicode-tables: stage2 overflow\n");
              return 1;
            }
          memcpy (stage2 + (n_unique * BLOCK_SIZE), blk, BLOCK_SIZE * sizeof (uint16_t));
          n_unique++;
        }
      stage1[b] = (uint16_t) found;
    }

  printf ("/* Generated by tools/gen-unicode-tables.c — do not edit by hand. */\n");
  printf ("/* Unique 64-cp blocks: %zu / %u */\n", n_unique, (unsigned) NUM_BLOCKS);
  printf ("#ifndef GUIXMACS_UNICODE_TABLES_H\n");
  printf ("#define GUIXMACS_UNICODE_TABLES_H\n\n");
  printf ("#include <stdint.h>\n\n");

  printf ("#define GM_GBP_OTHER       0U\n");
  printf ("#define GM_GBP_CR          1U\n");
  printf ("#define GM_GBP_LF          2U\n");
  printf ("#define GM_GBP_CONTROL     3U\n");
  printf ("#define GM_GBP_EXTEND      4U\n");
  printf ("#define GM_GBP_PREPEND     5U\n");
  printf ("#define GM_GBP_SPACINGMARK 6U\n");
  printf ("#define GM_GBP_L           7U\n");
  printf ("#define GM_GBP_V           8U\n");
  printf ("#define GM_GBP_T           9U\n");
  printf ("#define GM_GBP_LV          10U\n");
  printf ("#define GM_GBP_LVT         11U\n");
  printf ("#define GM_GBP_RI          12U\n");
  printf ("#define GM_GBP_ZWJ         13U\n\n");

  printf ("#define GM_INCB_NONE      0U\n");
  printf ("#define GM_INCB_CONSONANT 1U\n");
  printf ("#define GM_INCB_LINKER    2U\n");
  printf ("#define GM_INCB_EXTEND    3U\n\n");

  printf ("#define GM_UNI_WIDTH(e)    ((unsigned) ((e) & 0x3U))\n");
  printf ("#define GM_UNI_GBP(e)      ((uint8_t) (((e) >> 2U) & 0xFU))\n");
  printf ("#define GM_UNI_INCB(e)     ((uint8_t) (((e) >> 6U) & 0x3U))\n");
  printf ("#define GM_UNI_EXT_PICT(e) (((e) >> 8U) & 0x1U)\n");
  printf ("#define GM_UNI_IS_WS(e)    (((e) >> 9U) & 0x1U)\n");
  printf ("#define GM_UNI_BRK_AFTER(e) (((e) >> 10U) & 0x1U)\n\n");

  printf ("static const uint16_t gm_unicode_stage1[%u] = {\n", (unsigned) NUM_BLOCKS);
  for (size_t i = 0; i < NUM_BLOCKS; i++)
    {
      if ((i % 12U) == 0U)
        printf ("  ");
      printf ("%u,", (unsigned) stage1[i]);
      if ((i % 12U) == 11U || i + 1U == NUM_BLOCKS)
        printf ("\n");
      else
        printf (" ");
    }
  printf ("};\n\n");

  printf ("static const uint16_t gm_unicode_stage2[%zu][%u] = {\n",
          n_unique, (unsigned) BLOCK_SIZE);
  for (size_t u = 0; u < n_unique; u++)
    {
      printf ("  {\n");
      for (size_t k = 0; k < BLOCK_SIZE; k++)
        {
          if ((k % 8U) == 0U)
            printf ("    ");
          printf ("0x%04XU,", (unsigned) stage2[u * BLOCK_SIZE + k]);
          if ((k % 8U) == 7U)
            printf ("\n");
          else
            printf (" ");
        }
      printf ("  }%s\n", (u + 1U < n_unique) ? "," : "");
    }
  printf ("};\n\n");

  printf ("static inline uint16_t\n");
  printf ("gm_unicode_lookup (uint32_t cp)\n");
  printf ("{\n");
  printf ("  if (cp >= 0x110000U)\n");
  printf ("    return 1U;\n");
  printf ("  return gm_unicode_stage2[gm_unicode_stage1[cp >> 6U]][cp & 0x3FU];\n");
  printf ("}\n\n");

  printf ("#endif /* GUIXMACS_UNICODE_TABLES_H */\n");

  free (entries);
  free (stage1);
  free (stage2);
  return 0;
}
