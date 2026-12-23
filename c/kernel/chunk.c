/* guixmacs --- Non-reentrant C11 leaf primitives for multi-block 1 KiB Rope chunks
 * SPDX-License-Identifier: GPL-3.0-or-later
 *
 * Each Rope leaf chunk stores up to 1024 bytes (1..8 x 128-byte u128[5] bitmask
 * sub-blocks, codepoint-aligned at chunk boundaries per INV-R1).
 * Strictly adheres to INV-C1 (zero upcalls), INV-C3 (zero SCM fields in structs),
 * INV-U1 (zero scm_from_utf8_string* outside utf8.c), and ISO C11 -Wpedantic -Werror.
 */

#include "kernel.h"

#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define GM_CHUNK_BLOCK_BYTES     128U
#define GM_CHUNK_MAX_BLOCKS      8U
#define GM_CHUNK_MAX_BYTES       (GM_CHUNK_BLOCK_BYTES * GM_CHUNK_MAX_BLOCKS) /* 1024 */
#define GM_CHUNK_MIN_BYTES       508U /* 512 - 4 UTF-8 alignment slack */
#define GM_CHUNK_BLOCK_MASKS_LEN 80U
#define GM_CHUNK_SUMMARY_FIELDS  11U
#define GM_CHUNK_SUMMARY_BYTES   (GM_CHUNK_SUMMARY_FIELDS * sizeof (uint64_t))

#define GM_CHUNK_FLAG_NON_ASCII 1ULL
#define GM_CHUNK_FLAG_TABS      2ULL
#define GM_CHUNK_FLAG_RAW_BYTES 4ULL
#define GM_CHUNK_FLAG_CR        8ULL

typedef struct
{
  uint64_t lo;
  uint64_t hi;
} gm_u128_t;

typedef struct
{
  gm_u128_t m[5];
} gm_mask_block_t;

_Static_assert (sizeof (gm_u128_t) == 16U, "gm_u128_t must be 16 bytes");
_Static_assert (sizeof (gm_mask_block_t) == GM_CHUNK_BLOCK_MASKS_LEN,
                "5 x u128 block masks must be 80 bytes");

enum
{
  GM_MASK_CHARS = 0,
  GM_MASK_UTF16 = 1,
  GM_MASK_NEWLINES = 2,
  GM_MASK_TABS = 3,
  GM_MASK_RAW_BYTES = 4
};

static inline uint32_t
chunk_blocks_for_len (size_t len)
{
  return (uint32_t) ((len + (GM_CHUNK_BLOCK_BYTES - 1U)) >> 7U);
}

static inline void
u128_set_bit (gm_u128_t *m, uint32_t bit)
{
  if (bit < 64U)
    m->lo |= (1ULL << bit);
  else if (bit < 128U)
    m->hi |= (1ULL << (bit - 64U));
}

static inline int
u128_test_bit (gm_u128_t m, uint32_t bit)
{
  if (bit < 64U)
    return (int) ((m.lo >> bit) & 1ULL);
  if (bit < 128U)
    return (int) ((m.hi >> (bit - 64U)) & 1ULL);
  return 0;
}

static inline uint32_t
u128_popcount (gm_u128_t m)
{
  return (uint32_t) __builtin_popcountll (m.lo)
         + (uint32_t) __builtin_popcountll (m.hi);
}

static inline uint32_t
u128_popcount_before (gm_u128_t m, uint32_t byte_off)
{
  if (byte_off == 0U)
    return 0U;
  if (byte_off < 64U)
    return (uint32_t) __builtin_popcountll (m.lo & ((1ULL << byte_off) - 1ULL));
  if (byte_off == 64U)
    return (uint32_t) __builtin_popcountll (m.lo);
  if (byte_off < 128U)
    return (uint32_t) __builtin_popcountll (m.lo)
           + (uint32_t) __builtin_popcountll (
             m.hi & ((1ULL << (byte_off - 64U)) - 1ULL));
  return u128_popcount (m);
}

static inline uint32_t
nth_set_bit_u64 (uint64_t x, uint32_t k)
{
  uint32_t pos = 0U;
  uint32_t c32 = (uint32_t) __builtin_popcountll (x & 0xFFFFFFFFULL);
  if (k >= c32)
    {
      x >>= 32U;
      pos += 32U;
      k -= c32;
    }
  uint32_t c16 = (uint32_t) __builtin_popcountll (x & 0xFFFFULL);
  if (k >= c16)
    {
      x >>= 16U;
      pos += 16U;
      k -= c16;
    }
  uint32_t c8 = (uint32_t) __builtin_popcountll (x & 0xFFULL);
  if (k >= c8)
    {
      x >>= 8U;
      pos += 8U;
      k -= c8;
    }
  uint32_t c4 = (uint32_t) __builtin_popcountll (x & 0xFULL);
  if (k >= c4)
    {
      x >>= 4U;
      pos += 4U;
      k -= c4;
    }
  uint32_t c2 = (uint32_t) __builtin_popcountll (x & 0x3ULL);
  if (k >= c2)
    {
      x >>= 2U;
      pos += 2U;
      k -= c2;
    }
  uint32_t c1 = (uint32_t) (x & 0x1ULL);
  if (k >= c1)
    pos += 1U;
  return pos;
}

static inline uint32_t
nth_set_bit_u128 (gm_u128_t m, uint32_t k)
{
  uint32_t lo_cnt = (uint32_t) __builtin_popcountll (m.lo);
  if (k < lo_cnt)
    return nth_set_bit_u64 (m.lo, k);
  return 64U + nth_set_bit_u64 (m.hi, k - lo_cnt);
}

static inline void
masks_set_bit (gm_mask_block_t *blocks, int kind, uint32_t bit)
{
  u128_set_bit (&blocks[bit >> 7U].m[kind], bit & 127U);
}

static inline int
masks_test_bit (const gm_mask_block_t *blocks, uint32_t n_blocks, int kind, uint32_t bit)
{
  uint32_t b = bit >> 7U;
  if (b >= n_blocks)
    return 0;
  return u128_test_bit (blocks[b].m[kind], bit & 127U);
}

static inline uint32_t
masks_popcount (const gm_mask_block_t *blocks, uint32_t n_blocks, int kind)
{
  uint32_t total = 0U;
  for (uint32_t b = 0U; b < n_blocks; b++)
    total += u128_popcount (blocks[b].m[kind]);
  return total;
}

static inline uint32_t
masks_popcount_before (const gm_mask_block_t *blocks, uint32_t n_blocks,
                       int kind, uint32_t byte_off)
{
  uint32_t full = byte_off >> 7U;
  if (full >= n_blocks)
    return masks_popcount (blocks, n_blocks, kind);
  uint32_t total = 0U;
  for (uint32_t b = 0U; b < full; b++)
    total += u128_popcount (blocks[b].m[kind]);
  total += u128_popcount_before (blocks[full].m[kind], byte_off & 127U);
  return total;
}

static inline uint32_t
masks_nth_set_bit (const gm_mask_block_t *blocks, uint32_t n_blocks,
                   int kind, uint32_t k)
{
  for (uint32_t b = 0U; b < n_blocks; b++)
    {
      uint32_t cnt = u128_popcount (blocks[b].m[kind]);
      if (k < cnt)
        return (b << 7U) + nth_set_bit_u128 (blocks[b].m[kind], k);
      k -= cnt;
    }
  return n_blocks << 7U;
}

static void
chunk_analyze_raw (const uint8_t *bytes, size_t len,
                   uint8_t *masks_out, uint8_t *summary_out)
{
  uint32_t n_blocks = chunk_blocks_for_len (len);
  gm_mask_block_t blocks[GM_CHUNK_MAX_BLOCKS];
  int build_masks = (masks_out != NULL);
  if (build_masks)
    memset (blocks, 0, (size_t) n_blocks * sizeof (gm_mask_block_t));

  uint64_t chars = 0ULL;
  uint64_t utf16 = 0ULL;
  uint64_t cur_row = 0ULL;
  uint64_t cur_line_chars = 0ULL;
  uint64_t cur_line_utf16 = 0ULL;
  uint64_t cur_line_bytes = 0ULL;
  uint64_t first_line_chars = 0ULL;
  uint64_t longest_row = 0ULL;
  uint64_t longest_row_chars = 0ULL;
  uint64_t flags = 0ULL;
  int seen_nl = 0;

  size_t pos = 0U;
  while (pos < len)
    {
      uint8_t b = bytes[pos];
      if (b <= 0x7FU)
        {
          if (build_masks)
            {
              masks_set_bit (blocks, GM_MASK_CHARS, (uint32_t) pos);
              masks_set_bit (blocks, GM_MASK_UTF16, (uint32_t) pos);
            }
          chars++;
          utf16++;
          if (b == 0x0AU) /* '\n' */
            {
              if (build_masks)
                masks_set_bit (blocks, GM_MASK_NEWLINES, (uint32_t) pos);
              if (!seen_nl)
                {
                  first_line_chars = cur_line_chars;
                  seen_nl = 1;
                }
              if (cur_row == 0ULL || cur_line_chars > longest_row_chars)
                {
                  longest_row = cur_row;
                  longest_row_chars = cur_line_chars;
                }
              cur_row++;
              cur_line_chars = 0ULL;
              cur_line_utf16 = 0ULL;
              cur_line_bytes = 0ULL;
            }
          else
            {
              if (b == 0x09U) /* '\t' */
                {
                  if (build_masks)
                    masks_set_bit (blocks, GM_MASK_TABS, (uint32_t) pos);
                  flags |= GM_CHUNK_FLAG_TABS;
                }
              else if (b == 0x0DU) /* '\r' */
                {
                  flags |= GM_CHUNK_FLAG_CR;
                }
              cur_line_chars++;
              cur_line_utf16++;
              cur_line_bytes++;
            }
          pos++;
          continue;
        }

      size_t step_len = 0U;
      gm_utf8_status_t st = gm_utf8_next_step (bytes + pos, len - pos, &step_len);
      if (st == GM_UTF8_OK)
        {
          if (build_masks)
            {
              masks_set_bit (blocks, GM_MASK_CHARS, (uint32_t) pos);
              masks_set_bit (blocks, GM_MASK_UTF16, (uint32_t) pos);
            }
          uint64_t u16_inc = 1ULL;
          if (step_len == 4U)
            {
              if (build_masks)
                masks_set_bit (blocks, GM_MASK_UTF16, (uint32_t) (pos + 2U));
              u16_inc = 2ULL;
            }
          flags |= GM_CHUNK_FLAG_NON_ASCII;
          chars++;
          utf16 += u16_inc;
          cur_line_chars++;
          cur_line_utf16 += u16_inc;
          cur_line_bytes += (uint64_t) step_len;
          pos += step_len;
        }
      else
        {
          if (build_masks)
            {
              masks_set_bit (blocks, GM_MASK_CHARS, (uint32_t) pos);
              masks_set_bit (blocks, GM_MASK_UTF16, (uint32_t) pos);
              masks_set_bit (blocks, GM_MASK_RAW_BYTES, (uint32_t) pos);
            }
          flags |= (GM_CHUNK_FLAG_NON_ASCII | GM_CHUNK_FLAG_RAW_BYTES);
          chars++;
          utf16++;
          cur_line_chars++;
          cur_line_utf16++;
          cur_line_bytes++;
          pos++;
        }
    }

  if (build_masks)
    memcpy (masks_out, blocks, (size_t) n_blocks * GM_CHUNK_BLOCK_MASKS_LEN);

  if (summary_out)
    {
      if (!seen_nl)
        first_line_chars = cur_line_chars;
      if (cur_row == 0ULL || cur_line_chars > longest_row_chars)
        {
          longest_row = cur_row;
          longest_row_chars = cur_line_chars;
        }

      uint64_t summary[GM_CHUNK_SUMMARY_FIELDS];
      summary[0] = (uint64_t) len;
      summary[1] = chars;
      summary[2] = utf16;
      summary[3] = cur_row;
      summary[4] = cur_line_bytes;
      summary[5] = first_line_chars;
      summary[6] = cur_line_chars;
      summary[7] = cur_line_utf16;
      summary[8] = longest_row;
      summary[9] = longest_row_chars;
      summary[10] = flags;

      memcpy (summary_out, summary, GM_CHUNK_SUMMARY_BYTES);
    }
}

static inline size_t
chunk_next_cut_len (const uint8_t *p, size_t rem)
{
  if (rem <= GM_CHUNK_MAX_BYTES)
    return rem;
  size_t target = (rem > 1536U) ? GM_CHUNK_MAX_BYTES : (rem / 2U);
  size_t tail = gm_utf8_trailing_incomplete_len (p, target);
  return (tail < target) ? (target - tail) : target;
}

static uint32_t
load_masks_checked (SCM s_masks, int arg_pos, const char *fn,
                    gm_mask_block_t blocks_out[GM_CHUNK_MAX_BLOCKS])
{
  if (!scm_is_bytevector (s_masks))
    scm_wrong_type_arg_msg (fn, arg_pos, s_masks, "bytevector");
  size_t mlen = SCM_BYTEVECTOR_LENGTH (s_masks);
  if (mlen < GM_CHUNK_BLOCK_MASKS_LEN
      || mlen > (GM_CHUNK_MAX_BLOCKS * GM_CHUNK_BLOCK_MASKS_LEN)
      || (mlen % GM_CHUNK_BLOCK_MASKS_LEN) != 0U)
    scm_misc_error (fn, "masks bytevector length must be 80 * (1..8) bytes", SCM_EOL);
  uint32_t nb = (uint32_t) (mlen / GM_CHUNK_BLOCK_MASKS_LEN);
  memcpy (blocks_out, SCM_BYTEVECTOR_CONTENTS (s_masks), mlen);
  scm_remember_upto_here_1 (s_masks);
  return nb;
}

static SCM
gm_chunk_analyze_x (SCM s_bytes, SCM s_masks, SCM s_summary_out)
{
  static const char fn[] = "gm-chunk-analyze!";
  if (!scm_is_bytevector (s_bytes))
    scm_wrong_type_arg_msg (fn, 1, s_bytes, "bytevector");
  size_t len = SCM_BYTEVECTOR_LENGTH (s_bytes);
  if (len == 0U || len > GM_CHUNK_MAX_BYTES)
    scm_misc_error (fn, "chunk bytevector length must be in [1, 1024]", SCM_EOL);

  size_t expected_masks = (size_t) chunk_blocks_for_len (len) * GM_CHUNK_BLOCK_MASKS_LEN;
  gm_assert_mutable_bytevector (s_masks, 2, fn);
  if (SCM_BYTEVECTOR_LENGTH (s_masks) != expected_masks)
    scm_misc_error (fn, "masks bytevector length mismatch for chunk", SCM_EOL);

  gm_assert_mutable_bytevector (s_summary_out, 3, fn);
  if (SCM_BYTEVECTOR_LENGTH (s_summary_out) != GM_CHUNK_SUMMARY_BYTES)
    scm_misc_error (fn, "summary output bytevector must be 88 bytes", SCM_EOL);

  if (scm_is_eq (s_bytes, s_masks)
      || scm_is_eq (s_bytes, s_summary_out)
      || scm_is_eq (s_masks, s_summary_out))
    scm_misc_error (fn, "bytevector arguments must not alias", SCM_EOL);

  const uint8_t *bytes = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bytes);
  uint8_t *masks_ptr = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint8_t *summary_ptr = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_summary_out);

  chunk_analyze_raw (bytes, len, masks_ptr, summary_ptr);

  scm_remember_upto_here_2 (s_bytes, s_masks);
  scm_remember_upto_here_1 (s_summary_out);
  return SCM_UNSPECIFIED;
}

static SCM
gm_chunk_byte_to_point (SCM s_masks, SCM s_byte_off)
{
  static const char fn[] = "gm-chunk-byte->point";
  gm_mask_block_t blocks[GM_CHUNK_MAX_BLOCKS];
  uint32_t nb = load_masks_checked (s_masks, 1, fn, blocks);

  size_t off_sz = scm_to_size_t (s_byte_off);
  if (off_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_byte_off);
  uint32_t off = (uint32_t) off_sz;

  uint32_t row = masks_popcount_before (blocks, nb, GM_MASK_NEWLINES, off);
  uint32_t col = off;
  if (row > 0U)
    {
      uint32_t last_nl = masks_nth_set_bit (blocks, nb, GM_MASK_NEWLINES, row - 1U);
      col = off - (last_nl + 1U);
    }

  return scm_values (scm_list_2 (scm_from_uint32 (row), scm_from_uint32 (col)));
}

static SCM
gm_chunk_point_to_byte (SCM s_masks, SCM s_row, SCM s_col, SCM s_chunk_len)
{
  static const char fn[] = "gm-chunk-point->byte";
  gm_mask_block_t blocks[GM_CHUNK_MAX_BLOCKS];
  uint32_t nb = load_masks_checked (s_masks, 1, fn, blocks);

  uint64_t target_row = scm_to_uint64 (s_row);
  uint64_t target_col = scm_to_uint64 (s_col);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  uint32_t chunk_len = (uint32_t) len_sz;

  uint32_t total_nl = masks_popcount (blocks, nb, GM_MASK_NEWLINES);
  if (target_row > (uint64_t) total_nl)
    return scm_from_uint32 (chunk_len);

  uint32_t row = (uint32_t) target_row;
  uint32_t line_start = (row == 0U)
                          ? 0U
                          : (masks_nth_set_bit (blocks, nb, GM_MASK_NEWLINES, row - 1U) + 1U);
  if (line_start > chunk_len)
    line_start = chunk_len;
  uint32_t line_end = (row < total_nl)
                        ? masks_nth_set_bit (blocks, nb, GM_MASK_NEWLINES, row)
                        : chunk_len;
  if (line_end > chunk_len)
    line_end = chunk_len;

  uint32_t max_col = (line_end > line_start) ? (line_end - line_start) : 0U;
  uint32_t clamped_col = (target_col > (uint64_t) max_col)
                           ? max_col
                           : (uint32_t) target_col;
  uint32_t raw_byte = line_start + clamped_col;
  if (raw_byte > chunk_len)
    raw_byte = chunk_len;
  if (raw_byte < chunk_len)
    {
      while (raw_byte > line_start
             && !masks_test_bit (blocks, nb, GM_MASK_CHARS, raw_byte))
        raw_byte--;
    }

  return scm_from_uint32 (raw_byte);
}

static SCM
gm_chunk_byte_to_counts (SCM s_masks, SCM s_byte_off)
{
  static const char fn[] = "gm-chunk-byte->counts";
  gm_mask_block_t blocks[GM_CHUNK_MAX_BLOCKS];
  uint32_t nb = load_masks_checked (s_masks, 1, fn, blocks);

  size_t off_sz = scm_to_size_t (s_byte_off);
  if (off_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_byte_off);
  uint32_t off = (uint32_t) off_sz;

  uint32_t ch = masks_popcount_before (blocks, nb, GM_MASK_CHARS, off);
  uint32_t u16 = masks_popcount_before (blocks, nb, GM_MASK_UTF16, off);
  return scm_values (scm_list_2 (scm_from_uint32 (ch), scm_from_uint32 (u16)));
}

static SCM
gm_chunk_count_to_byte (SCM s_masks, SCM s_kind, SCM s_target, SCM s_chunk_len)
{
  static const char fn[] = "gm-chunk-count->byte";
  gm_mask_block_t blocks[GM_CHUNK_MAX_BLOCKS];
  uint32_t nb = load_masks_checked (s_masks, 1, fn, blocks);

  int kind = scm_to_int (s_kind);
  if (kind != 0 && kind != 1)
    scm_out_of_range (fn, s_kind);

  uint64_t target = scm_to_uint64 (s_target);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  uint32_t chunk_len = (uint32_t) len_sz;

  if (target == 0ULL)
    return scm_from_uint32 (0U);

  int mk = (kind == 0) ? GM_MASK_CHARS : GM_MASK_UTF16;
  uint32_t total = masks_popcount (blocks, nb, mk);
  if (target >= (uint64_t) total)
    return scm_from_uint32 (chunk_len);

  uint32_t b = masks_nth_set_bit (blocks, nb, mk, (uint32_t) target);
  if (kind == 1 && !masks_test_bit (blocks, nb, GM_MASK_CHARS, b))
    {
      if (b >= 2U)
        b -= 2U;
    }
  if (b > chunk_len)
    b = chunk_len;
  return scm_from_uint32 (b);
}

static SCM
gm_chunk_valid_split_offset (SCM s_masks, SCM s_target, SCM s_chunk_len)
{
  static const char fn[] = "gm-chunk-valid-split-offset";
  gm_mask_block_t blocks[GM_CHUNK_MAX_BLOCKS];
  uint32_t nb = load_masks_checked (s_masks, 1, fn, blocks);

  size_t target_sz = scm_to_size_t (s_target);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  uint32_t chunk_len = (uint32_t) len_sz;
  if (target_sz > len_sz)
    scm_out_of_range (fn, s_target);
  uint32_t target = (uint32_t) target_sz;

  if (target == 0U || target >= chunk_len)
    return scm_from_uint32 (target);
  if (masks_test_bit (blocks, nb, GM_MASK_CHARS, target))
    return scm_from_uint32 (target);

  uint32_t back = target - 1U;
  while (back > 0U && !masks_test_bit (blocks, nb, GM_MASK_CHARS, back))
    back--;
  if (back > 0U)
    return scm_from_uint32 (back);

  uint32_t fwd = target + 1U;
  while (fwd < chunk_len && !masks_test_bit (blocks, nb, GM_MASK_CHARS, fwd))
    fwd++;
  return scm_from_uint32 (fwd);
}

static SCM
gm_chunk_is_char_boundary_p (SCM s_masks, SCM s_byte_off, SCM s_chunk_len)
{
  static const char fn[] = "gm-chunk-char-boundary?";
  gm_mask_block_t blocks[GM_CHUNK_MAX_BLOCKS];
  uint32_t nb = load_masks_checked (s_masks, 1, fn, blocks);

  size_t off_sz = scm_to_size_t (s_byte_off);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  if (off_sz > len_sz)
    return SCM_BOOL_F;
  if (off_sz == 0U || off_sz == len_sz)
    return SCM_BOOL_T;
  return scm_from_bool (masks_test_bit (blocks, nb, GM_MASK_CHARS, (uint32_t) off_sz));
}

static SCM
gm_chunk_build_masks (SCM s_bytes)
{
  static const char fn[] = "gm-chunk-build-masks";
  if (!scm_is_bytevector (s_bytes))
    scm_wrong_type_arg_msg (fn, 1, s_bytes, "bytevector");
  size_t len = SCM_BYTEVECTOR_LENGTH (s_bytes);
  if (len == 0U || len > GM_CHUNK_MAX_BYTES)
    scm_misc_error (fn, "chunk bytevector length must be in [1, 1024]", SCM_EOL);

  size_t masks_len = (size_t) chunk_blocks_for_len (len) * GM_CHUNK_BLOCK_MASKS_LEN;
  SCM s_masks = scm_c_make_bytevector (masks_len);

  const uint8_t *bytes = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bytes);
  uint8_t *masks_ptr = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  chunk_analyze_raw (bytes, len, masks_ptr, NULL);

  scm_remember_upto_here_2 (s_bytes, s_masks);
  return s_masks;
}

typedef struct
{
  uint16_t *heap_ptr;
} gm_chunk_cuts_guard_t;

static void
chunk_cuts_guard_free (void *data)
{
  gm_chunk_cuts_guard_t *g = (gm_chunk_cuts_guard_t *) data;
  if (g->heap_ptr)
    {
      free (g->heap_ptr);
      g->heap_ptr = NULL;
    }
}

static SCM
gm_rope_chunk_bytevector (SCM s_src, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-rope-chunk-bytevector";
  size_t start = 0U;
  size_t count = 0U;
  gm_bytevector_slice_bounds (s_src, 1, s_start, s_count, &start, &count, fn);

  if (count == 0U)
    {
      SCM empty_vec = scm_c_make_vector (0U, SCM_BOOL_F);
      SCM empty_bv = scm_c_make_bytevector (0U);
      return scm_cons (empty_vec, empty_bv);
    }

  uint16_t stack_cuts[256];
  uint16_t *cuts = stack_cuts;
  size_t cuts_cap = 256U;
  size_t n_chunks = 0U;
  gm_chunk_cuts_guard_t cg = { NULL };

  scm_dynwind_begin (0);
  scm_dynwind_unwind_handler (chunk_cuts_guard_free, &cg, SCM_F_WIND_EXPLICITLY);

  {
    const uint8_t *base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_src) + start;
    size_t off = 0U;
    while (off < count)
      {
        size_t cut = chunk_next_cut_len (base + off, count - off);
        if (cut == 0U || cut > GM_CHUNK_MAX_BYTES)
          scm_misc_error (fn, "internal chunk cut error", SCM_EOL);
        if (n_chunks == cuts_cap)
          {
            if (cuts_cap > SIZE_MAX / (2U * sizeof (uint16_t)))
              scm_misc_error (fn, "chunk count overflow", SCM_EOL);
            size_t new_cap = cuts_cap * 2U;
            uint16_t *nc;
            if (!cg.heap_ptr)
              {
                nc = (uint16_t *) malloc (new_cap * sizeof (uint16_t));
                if (!nc)
                  scm_misc_error (fn, "out of memory", SCM_EOL);
                memcpy (nc, stack_cuts, n_chunks * sizeof (uint16_t));
              }
            else
              {
                nc = (uint16_t *) realloc (cg.heap_ptr, new_cap * sizeof (uint16_t));
                if (!nc)
                  scm_misc_error (fn, "out of memory", SCM_EOL);
              }
            cg.heap_ptr = nc;
            cuts = nc;
            cuts_cap = new_cap;
          }
        cuts[n_chunks++] = (uint16_t) cut;
        off += cut;
      }
    scm_remember_upto_here_1 (s_src);
  }

  if (n_chunks > SIZE_MAX / GM_CHUNK_SUMMARY_BYTES)
    scm_misc_error (fn, "summary buffer overflow", SCM_EOL);

  SCM chunks_vec = scm_c_make_vector (n_chunks, SCM_BOOL_F);
  SCM summaries_bv = scm_c_make_bytevector (n_chunks * GM_CHUNK_SUMMARY_BYTES);

  size_t off = 0U;
  for (size_t i = 0U; i < n_chunks; i++)
    {
      size_t cut = (size_t) cuts[i];
      SCM cbv = scm_c_make_bytevector (cut);

      {
        const uint8_t *src_ptr =
          (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_src) + start + off;
        uint8_t *dst_bytes = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (cbv);
        uint8_t *dst_sum =
          (uint8_t *) SCM_BYTEVECTOR_CONTENTS (summaries_bv)
          + (i * GM_CHUNK_SUMMARY_BYTES);

        memcpy (dst_bytes, src_ptr, cut);
        chunk_analyze_raw (dst_bytes, cut, NULL, dst_sum);

        scm_remember_upto_here_2 (s_src, summaries_bv);
        scm_remember_upto_here_1 (cbv);
      }

      scm_c_vector_set_x (chunks_vec, i, cbv);
      off += cut;
    }

  scm_dynwind_end ();
  scm_remember_upto_here_2 (chunks_vec, summaries_bv);
  scm_remember_upto_here_1 (s_src);
  return scm_cons (chunks_vec, summaries_bv);
}

void
gm_init_chunk (void)
{
  GM_DEF_GSUBR ("gm-chunk-analyze!", 3, 0, 0, gm_chunk_analyze_x);
  GM_DEF_GSUBR ("gm-chunk-build-masks", 1, 0, 0, gm_chunk_build_masks);
  GM_DEF_GSUBR ("gm-chunk-byte->point", 2, 0, 0, gm_chunk_byte_to_point);
  GM_DEF_GSUBR ("gm-chunk-point->byte", 4, 0, 0, gm_chunk_point_to_byte);
  GM_DEF_GSUBR ("gm-chunk-byte->counts", 2, 0, 0, gm_chunk_byte_to_counts);
  GM_DEF_GSUBR ("gm-chunk-count->byte", 4, 0, 0, gm_chunk_count_to_byte);
  GM_DEF_GSUBR ("gm-chunk-valid-split-offset", 3, 0, 0, gm_chunk_valid_split_offset);
  GM_DEF_GSUBR ("gm-chunk-char-boundary?", 3, 0, 0, gm_chunk_is_char_boundary_p);
  GM_DEF_GSUBR ("gm-rope-chunk-bytevector", 1, 2, 0, gm_rope_chunk_bytevector);

  scm_c_define ("GM_CHUNK_BLOCK_BYTES", scm_from_uint32 (GM_CHUNK_BLOCK_BYTES));
  scm_c_define ("GM_CHUNK_MAX_BYTES", scm_from_uint32 (GM_CHUNK_MAX_BYTES));
  scm_c_define ("GM_CHUNK_MIN_BYTES", scm_from_uint32 (GM_CHUNK_MIN_BYTES));
  scm_c_define ("GM_CHUNK_BLOCK_MASKS_LEN", scm_from_uint32 (GM_CHUNK_BLOCK_MASKS_LEN));
  scm_c_define ("GM_CHUNK_MASKS_LEN", scm_from_uint32 (GM_CHUNK_BLOCK_MASKS_LEN));
  scm_c_define ("GM_CHUNK_FLAG_NON_ASCII", scm_from_uint64 (GM_CHUNK_FLAG_NON_ASCII));
  scm_c_define ("GM_CHUNK_FLAG_TABS", scm_from_uint64 (GM_CHUNK_FLAG_TABS));
  scm_c_define ("GM_CHUNK_FLAG_RAW_BYTES", scm_from_uint64 (GM_CHUNK_FLAG_RAW_BYTES));
  scm_c_define ("GM_CHUNK_FLAG_CR", scm_from_uint64 (GM_CHUNK_FLAG_CR));
}
