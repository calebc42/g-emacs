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

static inline gm_u128_t
masks_load_u128 (const uint8_t *masks_base, uint32_t block_idx, int kind)
{
  gm_u128_t out;
  memcpy (&out,
          masks_base
            + ((size_t) block_idx * GM_CHUNK_BLOCK_MASKS_LEN)
            + ((size_t) kind * sizeof (gm_u128_t)),
          sizeof (out));
  return out;
}

static inline void
masks_set_bit (gm_mask_block_t *blocks, int kind, uint32_t bit)
{
  u128_set_bit (&blocks[bit >> 7U].m[kind], bit & 127U);
}

static inline int
masks_test_bit (const uint8_t *masks_base, uint32_t n_blocks, int kind, uint32_t bit)
{
  uint32_t b = bit >> 7U;
  if (b >= n_blocks)
    return 0;
  return u128_test_bit (masks_load_u128 (masks_base, b, kind), bit & 127U);
}

static inline uint32_t
masks_popcount (const uint8_t *masks_base, uint32_t n_blocks, int kind)
{
  uint32_t total = 0U;
  for (uint32_t b = 0U; b < n_blocks; b++)
    total += u128_popcount (masks_load_u128 (masks_base, b, kind));
  return total;
}

static inline uint32_t
masks_popcount_before (const uint8_t *masks_base, uint32_t n_blocks,
                       int kind, uint32_t byte_off)
{
  uint32_t full = byte_off >> 7U;
  if (full >= n_blocks)
    return masks_popcount (masks_base, n_blocks, kind);
  uint32_t total = 0U;
  for (uint32_t b = 0U; b < full; b++)
    total += u128_popcount (masks_load_u128 (masks_base, b, kind));
  total += u128_popcount_before (masks_load_u128 (masks_base, full, kind),
                                 byte_off & 127U);
  return total;
}

static inline uint32_t
masks_popcount_range (const uint8_t *masks_base, uint32_t n_blocks,
                      int kind, uint32_t start_off, uint32_t end_off)
{
  uint32_t limit = n_blocks << 7U;
  if (end_off > limit)
    end_off = limit;
  if (start_off >= end_off)
    return 0U;
  uint32_t b0 = start_off >> 7U;
  uint32_t b1 = end_off >> 7U;
  if (b0 == b1)
    {
      gm_u128_t w = masks_load_u128 (masks_base, b0, kind);
      return u128_popcount_before (w, end_off & 127U)
           - u128_popcount_before (w, start_off & 127U);
    }
  gm_u128_t w0 = masks_load_u128 (masks_base, b0, kind);
  uint32_t total = u128_popcount (w0)
                 - u128_popcount_before (w0, start_off & 127U);
  for (uint32_t b = b0 + 1U; b < b1; b++)
    total += u128_popcount (masks_load_u128 (masks_base, b, kind));
  uint32_t rem = end_off & 127U;
  if (rem > 0U)
    total += u128_popcount_before (masks_load_u128 (masks_base, b1, kind), rem);
  return total;
}

static inline uint32_t
masks_nth_set_bit (const uint8_t *masks_base, uint32_t n_blocks,
                   int kind, uint32_t k)
{
  for (uint32_t b = 0U; b < n_blocks; b++)
    {
      gm_u128_t w = masks_load_u128 (masks_base, b, kind);
      uint32_t cnt = u128_popcount (w);
      if (k < cnt)
        return (b << 7U) + nth_set_bit_u128 (w, k);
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
chunk_next_cut_len (const uint8_t *p, size_t rem, size_t max_bytes)
{
  if (rem <= max_bytes)
    return rem;
  size_t three_halves = max_bytes + (max_bytes / 2U);
  size_t target = (rem > three_halves) ? max_bytes : (rem / 2U);
  size_t tail = gm_utf8_trailing_incomplete_len (p, target);
  return (tail < target) ? (target - tail) : target;
}

static uint32_t
validate_masks_arg (SCM s_masks, int arg_pos, const char *fn)
{
  if (!scm_is_bytevector (s_masks))
    scm_wrong_type_arg_msg (fn, arg_pos, s_masks, "bytevector");
  size_t mlen = SCM_BYTEVECTOR_LENGTH (s_masks);
  if (mlen < GM_CHUNK_BLOCK_MASKS_LEN
      || mlen > (GM_CHUNK_MAX_BLOCKS * GM_CHUNK_BLOCK_MASKS_LEN)
      || (mlen % GM_CHUNK_BLOCK_MASKS_LEN) != 0U)
    scm_misc_error (fn, "masks bytevector length must be 80 * (1..8) bytes", SCM_EOL);
  return (uint32_t) (mlen / GM_CHUNK_BLOCK_MASKS_LEN);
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
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  size_t off_sz = scm_to_size_t (s_byte_off);
  if (off_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_byte_off);
  uint32_t off = (uint32_t) off_sz;

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t row = masks_popcount_before (masks_ptr, nb, GM_MASK_NEWLINES, off);
  uint32_t col = off;
  if (row > 0U)
    {
      uint32_t last_nl = masks_nth_set_bit (masks_ptr, nb, GM_MASK_NEWLINES, row - 1U);
      col = off - (last_nl + 1U);
    }
  scm_remember_upto_here_1 (s_masks);

  return scm_from_uint32 ((row << 11U) | col);
}

static SCM
gm_chunk_point_to_byte (SCM s_masks, SCM s_row, SCM s_col, SCM s_chunk_len, SCM s_dir)
{
  static const char fn[] = "gm-chunk-point->byte";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  uint64_t target_row = scm_to_uint64 (s_row);
  uint64_t target_col = scm_to_uint64 (s_col);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  uint32_t chunk_len = (uint32_t) len_sz;

  int dir = SCM_UNBNDP (s_dir) ? 0 : scm_to_int (s_dir);
  if (dir != 0 && dir != 1)
    scm_out_of_range (fn, s_dir);

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t total_nl = masks_popcount (masks_ptr, nb, GM_MASK_NEWLINES);
  uint32_t res = chunk_len;
  if (target_row <= (uint64_t) total_nl)
    {
      uint32_t row = (uint32_t) target_row;
      uint32_t line_start = (row == 0U)
                              ? 0U
                              : (masks_nth_set_bit (masks_ptr, nb, GM_MASK_NEWLINES, row - 1U) + 1U);
      if (line_start > chunk_len)
        line_start = chunk_len;
      uint32_t line_end = (row < total_nl)
                            ? masks_nth_set_bit (masks_ptr, nb, GM_MASK_NEWLINES, row)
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
          if (dir == 0)
            {
              while (raw_byte > line_start
                     && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, raw_byte))
                raw_byte--;
            }
          else
            {
              while (raw_byte < line_end
                     && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, raw_byte))
                raw_byte++;
            }
        }
      res = raw_byte;
    }
  scm_remember_upto_here_1 (s_masks);
  return scm_from_uint32 (res);
}

static SCM
gm_chunk_byte_to_point_utf16 (SCM s_masks, SCM s_byte_off)
{
  static const char fn[] = "gm-chunk-byte->point-utf16";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  size_t off_sz = scm_to_size_t (s_byte_off);
  if (off_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_byte_off);
  uint32_t off = (uint32_t) off_sz;

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t row = masks_popcount_before (masks_ptr, nb, GM_MASK_NEWLINES, off);
  uint32_t line_start = (row == 0U)
                          ? 0U
                          : (masks_nth_set_bit (masks_ptr, nb, GM_MASK_NEWLINES, row - 1U) + 1U);
  uint32_t col_u16 = masks_popcount_range (masks_ptr, nb, GM_MASK_UTF16, line_start, off);
  scm_remember_upto_here_1 (s_masks);

  return scm_from_uint32 ((row << 11U) | col_u16);
}

static uint32_t
chunk_point_utf16_resolve (const uint8_t *masks_ptr, uint32_t nb,
                           uint64_t target_row, uint64_t target_col,
                           uint32_t chunk_len, int dir,
                           uint32_t *out_row, uint32_t *out_line_start)
{
  uint32_t total_nl = masks_popcount (masks_ptr, nb, GM_MASK_NEWLINES);
  if (target_row > (uint64_t) total_nl)
    {
      uint32_t last_start = (total_nl == 0U)
                              ? 0U
                              : (masks_nth_set_bit (masks_ptr, nb, GM_MASK_NEWLINES, total_nl - 1U) + 1U);
      if (last_start > chunk_len)
        last_start = chunk_len;
      *out_row = total_nl;
      *out_line_start = last_start;
      return chunk_len;
    }

  uint32_t row = (uint32_t) target_row;
  uint32_t line_start = (row == 0U)
                          ? 0U
                          : (masks_nth_set_bit (masks_ptr, nb, GM_MASK_NEWLINES, row - 1U) + 1U);
  if (line_start > chunk_len)
    line_start = chunk_len;
  uint32_t line_end = (row < total_nl)
                        ? masks_nth_set_bit (masks_ptr, nb, GM_MASK_NEWLINES, row)
                        : chunk_len;
  if (line_end > chunk_len)
    line_end = chunk_len;

  *out_row = row;
  *out_line_start = line_start;

  if (target_col == 0ULL || line_end <= line_start)
    return line_start;

  uint32_t line_u16 = masks_popcount_range (masks_ptr, nb, GM_MASK_UTF16, line_start, line_end);
  if (target_col >= (uint64_t) line_u16)
    return line_end;

  uint32_t u16_before = masks_popcount_before (masks_ptr, nb, GM_MASK_UTF16, line_start);
  uint32_t b = masks_nth_set_bit (masks_ptr, nb, GM_MASK_UTF16,
                                  u16_before + (uint32_t) target_col);
  if (b < line_start)
    b = line_start;
  if (b > line_end)
    b = line_end;
  if (b < chunk_len && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, b))
    {
      if (dir == 0)
        {
          while (b > line_start && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, b))
            b--;
        }
      else
        {
          while (b < line_end && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, b))
            b++;
        }
    }
  return b;
}

static SCM
gm_chunk_point_utf16_to_byte (SCM s_masks, SCM s_row, SCM s_col, SCM s_chunk_len, SCM s_dir)
{
  static const char fn[] = "gm-chunk-point-utf16->byte";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  uint64_t target_row = scm_to_uint64 (s_row);
  uint64_t target_col = scm_to_uint64 (s_col);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  uint32_t chunk_len = (uint32_t) len_sz;

  int dir = SCM_UNBNDP (s_dir) ? 0 : scm_to_int (s_dir);
  if (dir != 0 && dir != 1)
    scm_out_of_range (fn, s_dir);

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t clipped_row = 0U;
  uint32_t line_start = 0U;
  uint32_t res = chunk_point_utf16_resolve (masks_ptr, nb, target_row, target_col,
                                            chunk_len, dir, &clipped_row, &line_start);
  scm_remember_upto_here_1 (s_masks);
  return scm_from_uint32 (res);
}

static SCM
gm_chunk_clip_point_utf16 (SCM s_masks, SCM s_row, SCM s_col, SCM s_chunk_len, SCM s_dir)
{
  static const char fn[] = "gm-chunk-clip-point-utf16";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  uint64_t target_row = scm_to_uint64 (s_row);
  uint64_t target_col = scm_to_uint64 (s_col);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  uint32_t chunk_len = (uint32_t) len_sz;

  int dir = SCM_UNBNDP (s_dir) ? 0 : scm_to_int (s_dir);
  if (dir != 0 && dir != 1)
    scm_out_of_range (fn, s_dir);

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t clipped_row = 0U;
  uint32_t line_start = 0U;
  uint32_t res = chunk_point_utf16_resolve (masks_ptr, nb, target_row, target_col,
                                            chunk_len, dir, &clipped_row, &line_start);
  uint32_t clipped_col = masks_popcount_range (masks_ptr, nb, GM_MASK_UTF16, line_start, res);
  scm_remember_upto_here_1 (s_masks);
  return scm_from_uint32 ((clipped_row << 11U) | clipped_col);
}

static SCM
gm_chunk_byte_to_counts (SCM s_masks, SCM s_byte_off)
{
  static const char fn[] = "gm-chunk-byte->counts";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  size_t off_sz = scm_to_size_t (s_byte_off);
  if (off_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_byte_off);
  uint32_t off = (uint32_t) off_sz;

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t ch = masks_popcount_before (masks_ptr, nb, GM_MASK_CHARS, off);
  uint32_t u16 = masks_popcount_before (masks_ptr, nb, GM_MASK_UTF16, off);
  scm_remember_upto_here_1 (s_masks);

  return scm_from_uint32 ((ch << 11U) | u16);
}

static SCM
gm_chunk_byte_to_count (SCM s_masks, SCM s_kind, SCM s_byte_off)
{
  static const char fn[] = "gm-chunk-byte->count";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  int kind = scm_to_int (s_kind);
  if (kind != 0 && kind != 1)
    scm_out_of_range (fn, s_kind);

  size_t off_sz = scm_to_size_t (s_byte_off);
  if (off_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_byte_off);
  uint32_t off = (uint32_t) off_sz;

  int mk = (kind == 0) ? GM_MASK_CHARS : GM_MASK_UTF16;
  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t cnt = masks_popcount_before (masks_ptr, nb, mk, off);
  scm_remember_upto_here_1 (s_masks);

  return scm_from_uint32 (cnt);
}

static SCM
gm_chunk_count_to_byte (SCM s_masks, SCM s_kind, SCM s_target, SCM s_chunk_len)
{
  static const char fn[] = "gm-chunk-count->byte";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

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
  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t total = masks_popcount (masks_ptr, nb, mk);
  uint32_t res = chunk_len;
  if (target < (uint64_t) total)
    {
      uint32_t b = masks_nth_set_bit (masks_ptr, nb, mk, (uint32_t) target);
      if (kind == 1 && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, b))
        {
          if (b >= 2U)
            b -= 2U;
        }
      res = (b > chunk_len) ? chunk_len : b;
    }
  scm_remember_upto_here_1 (s_masks);
  return scm_from_uint32 (res);
}

static SCM
gm_chunk_valid_split_offset (SCM s_masks, SCM s_target, SCM s_chunk_len)
{
  static const char fn[] = "gm-chunk-valid-split-offset";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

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

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t res = target;
  if (!masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, target))
    {
      uint32_t back = target - 1U;
      while (back > 0U && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, back))
        back--;
      if (back > 0U)
        {
          res = back;
        }
      else
        {
          uint32_t fwd = target + 1U;
          while (fwd < chunk_len && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, fwd))
            fwd++;
          res = fwd;
        }
    }
  scm_remember_upto_here_1 (s_masks);
  return scm_from_uint32 (res);
}

static SCM
gm_chunk_clip_offset (SCM s_masks, SCM s_target, SCM s_chunk_len, SCM s_dir)
{
  static const char fn[] = "gm-chunk-clip-offset";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  size_t target_sz = scm_to_size_t (s_target);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  uint32_t chunk_len = (uint32_t) len_sz;
  if (target_sz > len_sz)
    scm_out_of_range (fn, s_target);
  uint32_t target = (uint32_t) target_sz;

  int dir = scm_to_int (s_dir);
  if (dir != 0 && dir != 1)
    scm_out_of_range (fn, s_dir);

  if (target == 0U || target == chunk_len)
    return scm_from_uint32 (target);

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  uint32_t res = target;
  if (!masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, target))
    {
      if (dir == 0)
        {
          uint32_t back = target - 1U;
          while (back > 0U && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, back))
            back--;
          res = back;
        }
      else
        {
          uint32_t fwd = target + 1U;
          while (fwd < chunk_len && !masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, fwd))
            fwd++;
          res = fwd;
        }
    }
  scm_remember_upto_here_1 (s_masks);
  return scm_from_uint32 (res);
}

static SCM
gm_chunk_is_char_boundary_p (SCM s_masks, SCM s_byte_off, SCM s_chunk_len)
{
  static const char fn[] = "gm-chunk-char-boundary?";
  uint32_t nb = validate_masks_arg (s_masks, 1, fn);

  size_t off_sz = scm_to_size_t (s_byte_off);
  size_t len_sz = scm_to_size_t (s_chunk_len);
  if (len_sz > GM_CHUNK_MAX_BYTES)
    scm_out_of_range (fn, s_chunk_len);
  if (off_sz > len_sz)
    return SCM_BOOL_F;
  if (off_sz == 0U || off_sz == len_sz)
    return SCM_BOOL_T;

  const uint8_t *masks_ptr = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_masks);
  int hit = masks_test_bit (masks_ptr, nb, GM_MASK_CHARS, (uint32_t) off_sz);
  scm_remember_upto_here_1 (s_masks);
  return scm_from_bool (hit);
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
gm_rope_chunk_bytevector (SCM s_src, SCM s_start, SCM s_count, SCM s_max_bytes)
{
  static const char fn[] = "gm-rope-chunk-bytevector";
  size_t start = 0U;
  size_t count = 0U;
  gm_bytevector_slice_bounds (s_src, 1, s_start, s_count, &start, &count, fn);

  size_t max_bytes = GM_CHUNK_MAX_BYTES;
  if (!SCM_UNBNDP (s_max_bytes) && !scm_is_false (s_max_bytes))
    {
      if (!scm_is_exact_integer (s_max_bytes))
        scm_wrong_type_arg_msg (fn, 4, s_max_bytes, "exact integer or #f");
      size_t mb = scm_to_size_t (s_max_bytes);
      if (mb < 16U || mb > GM_CHUNK_MAX_BYTES || (mb & 1U) != 0U)
        scm_out_of_range (fn, s_max_bytes);
      max_bytes = mb;
    }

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
        size_t cut = chunk_next_cut_len (base + off, count - off, max_bytes);
        if (cut == 0U || cut > max_bytes)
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

typedef struct
{
  scm_t_array_handle h;
  int active;
} gm_chunk_u32_guard_t;

static void
chunk_u32_guard_release (void *data)
{
  gm_chunk_u32_guard_t *g = (gm_chunk_u32_guard_t *) data;
  if (g->active)
    {
      scm_array_handle_release (&g->h);
      g->active = 0;
    }
}

static SCM
gm_chunk_index_splice (SCM s_old_chunks, SCM s_old_ends,
                       SCM s_del_start, SCM s_del_end,
                       SCM s_mid_chunks)
{
  static const char fn[] = "gm-chunk-index-splice";

  if (!scm_is_vector (s_old_chunks))
    scm_wrong_type_arg_msg (fn, 1, s_old_chunks, "vector");
  if (!scm_is_true (scm_u32vector_p (s_old_ends)))
    scm_wrong_type_arg_msg (fn, 2, s_old_ends, "u32vector");
  if (!scm_is_vector (s_mid_chunks))
    scm_wrong_type_arg_msg (fn, 5, s_mid_chunks, "vector");

  size_t old_len = scm_c_vector_length (s_old_chunks);
  size_t del_start = scm_to_size_t (s_del_start);
  size_t del_end = scm_to_size_t (s_del_end);
  if (del_start > del_end || del_end > old_len)
    scm_out_of_range (fn, (del_start > del_end) ? s_del_start : s_del_end);

  size_t mid_len = scm_c_vector_length (s_mid_chunks);
  uint64_t mid_bytes = 0ULL;
  for (size_t k = 0U; k < mid_len; k++)
    {
      SCM bv = scm_c_vector_ref (s_mid_chunks, k);
      if (!scm_is_bytevector (bv))
        scm_wrong_type_arg_msg (fn, 5, bv, "bytevector chunk");
      size_t clen = SCM_BYTEVECTOR_LENGTH (bv);
      if ((uint64_t) clen > 0xFFFFFFFFULL - mid_bytes)
        return SCM_BOOL_F;
      mid_bytes += (uint64_t) clen;
    }

  scm_dynwind_begin (0);
  gm_chunk_u32_guard_t og;
  gm_chunk_u32_guard_t dg;
  og.active = 0;
  dg.active = 0;
  scm_dynwind_unwind_handler (chunk_u32_guard_release, &og, SCM_F_WIND_EXPLICITLY);
  scm_dynwind_unwind_handler (chunk_u32_guard_release, &dg, SCM_F_WIND_EXPLICITLY);

  size_t ends_len = 0U;
  ssize_t ends_inc = 0;
  const uint32_t *old_ends = scm_u32vector_elements (s_old_ends, &og.h, &ends_len, &ends_inc);
  og.active = 1;
  if (ends_inc != 1 || ends_len != old_len)
    scm_misc_error (fn, "old-chunks vector and old-ends u32vector mismatch", SCM_EOL);

  uint32_t prefix_end = (del_start == 0U) ? 0U : old_ends[del_start - 1U];
  uint32_t del_end_byte = (del_end == 0U) ? 0U : old_ends[del_end - 1U];
  uint32_t old_total = (old_len == 0U) ? 0U : old_ends[old_len - 1U];
  /* Release handle BEFORE Guile allocations (INV-R2 Whippet moving-GC discipline). */
  chunk_u32_guard_release (&og);

  if (del_end_byte < prefix_end || old_total < del_end_byte)
    scm_misc_error (fn, "old-ends u32vector is not monotonic", SCM_EOL);

  uint64_t del_bytes = (uint64_t) (del_end_byte - prefix_end);
  uint64_t new_total64 = ((uint64_t) old_total - del_bytes) + mid_bytes;
  if (new_total64 > 0xFFFFFFFFULL)
    {
      scm_dynwind_end ();
      return SCM_BOOL_F;
    }

  size_t kept = old_len - (del_end - del_start);
  if (mid_len > SIZE_MAX - kept)
    scm_misc_error (fn, "spliced chunk count overflow", SCM_EOL);
  size_t new_len = kept + mid_len;

  SCM s_new_chunks = scm_c_make_vector (new_len, SCM_BOOL_F);
  SCM s_new_ends = scm_make_u32vector (scm_from_size_t (new_len), SCM_UNDEFINED);

  /* Copy SCM chunk references via Guile's native scm_vector_copy_x to honor Whippet
   * generational write barriers without per-element PLT call overhead. */
  if (del_start > 0U)
    scm_vector_copy_x (s_new_chunks, scm_from_size_t (0U),
                       s_old_chunks, scm_from_size_t (0U), scm_from_size_t (del_start));
  if (mid_len > 0U)
    scm_vector_copy_x (s_new_chunks, scm_from_size_t (del_start),
                       s_mid_chunks, scm_from_size_t (0U), scm_from_size_t (mid_len));
  size_t dst_suf = del_start + mid_len;
  size_t suf_cnt = old_len - del_end;
  if (suf_cnt > 0U)
    scm_vector_copy_x (s_new_chunks, scm_from_size_t (dst_suf),
                       s_old_chunks, scm_from_size_t (del_end), scm_from_size_t (old_len));

  if (new_len > 0U)
    {
      size_t src_len = 0U;
      ssize_t src_inc = 0;
      const uint32_t *src_ends = NULL;
      if (old_len > 0U)
        {
          src_ends = scm_u32vector_elements (s_old_ends, &og.h, &src_len, &src_inc);
          og.active = 1;
          if (src_inc != 1 || src_len != old_len)
            scm_misc_error (fn, "old-ends u32vector changed unexpectedly", SCM_EOL);
        }

      size_t dst_len = 0U;
      ssize_t dst_inc = 0;
      uint32_t *dst_ends = scm_u32vector_writable_elements (s_new_ends, &dg.h, &dst_len, &dst_inc);
      dg.active = 1;
      if (dst_inc != 1 || dst_len != new_len)
        scm_misc_error (fn, "internal u32vector allocation mismatch", SCM_EOL);

      if (del_start > 0U)
        memcpy (dst_ends, src_ends, del_start * sizeof (uint32_t));

      uint32_t cur = prefix_end;
      for (size_t k = 0U; k < mid_len; k++)
        {
          SCM bv = scm_c_vector_ref (s_mid_chunks, k);
          cur += (uint32_t) SCM_BYTEVECTOR_LENGTH (bv);
          dst_ends[del_start + k] = cur;
        }

      if (suf_cnt > 0U)
        {
          int64_t delta = (int64_t) mid_bytes - (int64_t) del_bytes;
          if (delta == 0)
            {
              memcpy (dst_ends + dst_suf, src_ends + del_end, suf_cnt * sizeof (uint32_t));
            }
          else
            {
              const uint32_t *s_ptr = src_ends + del_end;
              uint32_t *d_ptr = dst_ends + dst_suf;
              uint32_t udelta = (uint32_t) (uint64_t) delta;
              uint32_t bad = 0U;
              for (size_t j = 0U; j < suf_cnt; j++)
                {
                  uint32_t v = s_ptr[j];
                  bad |= (uint32_t) (v < del_end_byte) | (uint32_t) (v > old_total);
                  d_ptr[j] = v + udelta;
                }
              if (bad)
                scm_misc_error (fn, "spliced ends u32vector not monotonic", SCM_EOL);
            }
        }

      chunk_u32_guard_release (&dg);
      chunk_u32_guard_release (&og);
    }

  scm_dynwind_end ();
  scm_remember_upto_here_2 (s_old_chunks, s_old_ends);
  scm_remember_upto_here_1 (s_mid_chunks);
  return scm_cons (s_new_chunks, s_new_ends);
}

static int
bytes_valid_utf8_p (const uint8_t *s, size_t len)
{
  size_t pos = 0U;
  while (pos < len)
    {
      if (pos + 8U <= len)
        {
          uint64_t w = 0ULL;
          memcpy (&w, s + pos, sizeof (w));
          if ((w & 0x8080808080808080ULL) == 0ULL)
            {
              pos += 8U;
              continue;
            }
        }
      if (s[pos] <= 0x7FU)
        {
          pos++;
          continue;
        }
      size_t step = 0U;
      if (gm_utf8_next_step (s + pos, len - pos, &step) != GM_UTF8_OK)
        return 0;
      pos += step;
    }
  return 1;
}

static size_t
count_crlf_slice (const uint8_t *base, size_t count)
{
  size_t n_crlf = 0U;
  size_t pos = 0U;
  while (pos < count)
    {
      const void *found = memchr (base + pos, '\r', count - pos);
      if (!found)
        break;
      size_t cr = (size_t) ((const uint8_t *) found - base);
      if (cr + 1U < count && base[cr + 1U] == '\n')
        {
          n_crlf++;
          pos = cr + 2U;
        }
      else
        {
          pos = cr + 1U;
        }
    }
  return n_crlf;
}

static SCM
gm_bytes_detect_eol (SCM s_bv, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-bytes-detect-eol";
  size_t start = 0U;
  size_t count = 0U;
  gm_bytevector_slice_bounds (s_bv, 1, s_start, s_count, &start, &count, fn);

  if (count == 0U)
    return scm_from_uint32 (0U);

  const uint8_t *base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv) + start;
  if (memchr (base, '\r', count) == NULL)
    {
      uint32_t res = bytes_valid_utf8_p (base, count) ? 0U : 3U;
      scm_remember_upto_here_1 (s_bv);
      return scm_from_uint32 (res);
    }

  int saw_crlf = 0;
  int saw_mixed = 0;
  size_t pos = 0U;
  while (pos < count)
    {
      uint8_t b = base[pos];
      if (b <= 0x7FU)
        {
          if (b == '\r')
            {
              if (pos + 1U < count && base[pos + 1U] == '\n')
                {
                  saw_crlf = 1;
                  pos += 2U;
                }
              else
                {
                  saw_mixed = 1;
                  pos += 1U;
                }
            }
          else if (b == '\n')
            {
              saw_mixed = 1;
              pos += 1U;
            }
          else
            {
              pos += 1U;
            }
        }
      else
        {
          size_t step = 0U;
          if (gm_utf8_next_step (base + pos, count - pos, &step) != GM_UTF8_OK)
            {
              scm_remember_upto_here_1 (s_bv);
              return scm_from_uint32 (3U);
            }
          pos += step;
        }
    }

  scm_remember_upto_here_1 (s_bv);
  uint32_t code = saw_mixed ? 2U : (saw_crlf ? 1U : 0U);
  return scm_from_uint32 (code);
}

static SCM
gm_bytes_strip_crlf (SCM s_bv, SCM s_start, SCM s_count)
{
  static const char fn[] = "gm-bytes-strip-crlf";
  size_t start = 0U;
  size_t count = 0U;
  gm_bytevector_slice_bounds (s_bv, 1, s_start, s_count, &start, &count, fn);

  const uint8_t *base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv) + start;
  size_t n_crlf = count_crlf_slice (base, count);
  if (n_crlf == 0U && start == 0U && count == SCM_BYTEVECTOR_LENGTH (s_bv))
    {
      scm_remember_upto_here_1 (s_bv);
      return s_bv;
    }

  size_t out_len = count - n_crlf;
  SCM s_out = scm_c_make_bytevector (out_len);
  base = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv) + start;
  uint8_t *dst = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_out);

  if (n_crlf == 0U)
    {
      if (count > 0U)
        memcpy (dst, base, count);
    }
  else
    {
      size_t pos = 0U;
      size_t out_pos = 0U;
      while (pos < count)
        {
          const void *found = memchr (base + pos, '\r', count - pos);
          if (!found)
            {
              size_t rem = count - pos;
              memcpy (dst + out_pos, base + pos, rem);
              out_pos += rem;
              break;
            }
          size_t cr = (size_t) ((const uint8_t *) found - base);
          if (cr > pos)
            {
              size_t run = cr - pos;
              memcpy (dst + out_pos, base + pos, run);
              out_pos += run;
            }
          if (cr + 1U < count && base[cr + 1U] == '\n')
            {
              dst[out_pos++] = '\n';
              pos = cr + 2U;
            }
          else
            {
              dst[out_pos++] = '\r';
              pos = cr + 1U;
            }
        }
      if (out_pos != out_len)
        {
          scm_remember_upto_here_2 (s_bv, s_out);
          scm_misc_error (fn, "internal CRLF strip length mismatch", SCM_EOL);
        }
    }

  scm_remember_upto_here_2 (s_bv, s_out);
  return s_out;
}

static SCM
gm_chunk_scan_eol (SCM s_bv, SCM s_prev_cr)
{
  static const char fn[] = "gm-chunk-scan-eol";
  if (!scm_is_bytevector (s_bv))
    scm_wrong_type_arg_msg (fn, 1, s_bv, "bytevector");

  int prev_cr = scm_is_true (s_prev_cr);
  size_t len = SCM_BYTEVECTOR_LENGTH (s_bv);
  if (len == 0U)
    return scm_from_uint32 (prev_cr ? 4U : 0U);

  const uint8_t *bytes = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_bv);
  uint32_t saw_crlf = 0U;
  uint32_t mixed = 0U;
  uint32_t ends_cr = 0U;
  size_t i = 0U;

  if (prev_cr)
    {
      if (bytes[0] == '\n')
        {
          saw_crlf = 1U;
          i = 1U;
        }
      else
        {
          mixed = 1U;
          i = 0U;
        }
    }

  while (i < len)
    {
      uint8_t b = bytes[i];
      if (b == '\r')
        {
          if (i + 1U == len)
            {
              ends_cr = 1U;
              i++;
            }
          else if (bytes[i + 1U] == '\n')
            {
              saw_crlf = 1U;
              i += 2U;
            }
          else
            {
              mixed = 1U;
              i += 1U;
            }
        }
      else if (b == '\n')
        {
          mixed = 1U;
          i += 1U;
        }
      else
        {
          i += 1U;
        }
    }

  scm_remember_upto_here_1 (s_bv);
  return scm_from_uint32 ((ends_cr << 2U) | (saw_crlf << 1U) | mixed);
}

static SCM
gm_chunks_strip_crlf (SCM s_chunks)
{
  static const char fn[] = "gm-chunks-strip-crlf";
  if (!scm_is_vector (s_chunks))
    scm_wrong_type_arg_msg (fn, 1, s_chunks, "vector");

  size_t n_vec = scm_c_vector_length (s_chunks);
  size_t total_bytes = 0U;
  size_t n_crlf = 0U;
  int prev_cr = 0;

  for (size_t k = 0U; k < n_vec; k++)
    {
      SCM cbv = scm_c_vector_ref (s_chunks, k);
      if (!scm_is_bytevector (cbv))
        scm_wrong_type_arg_msg (fn, 1, cbv, "bytevector chunk");
      size_t clen = SCM_BYTEVECTOR_LENGTH (cbv);
      if (clen == 0U)
        continue;
      if (clen > SIZE_MAX - total_bytes)
        scm_misc_error (fn, "total chunk byte length overflow", SCM_EOL);
      total_bytes += clen;

      const uint8_t *p = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (cbv);
      size_t i = 0U;
      if (prev_cr)
        {
          if (p[0] == '\n')
            {
              n_crlf++;
              i = 1U;
            }
          prev_cr = 0;
        }
      while (i < clen)
        {
          const void *found = memchr (p + i, '\r', clen - i);
          if (!found)
            break;
          size_t cr = (size_t) ((const uint8_t *) found - p);
          if (cr + 1U == clen)
            {
              prev_cr = 1;
              break;
            }
          else if (p[cr + 1U] == '\n')
            {
              n_crlf++;
              i = cr + 2U;
            }
          else
            {
              i = cr + 1U;
            }
        }
      scm_remember_upto_here_1 (cbv);
    }

  if (n_crlf == 0U)
    {
      scm_remember_upto_here_1 (s_chunks);
      return SCM_BOOL_F;
    }

  size_t out_len = total_bytes - n_crlf;
  SCM s_out = scm_c_make_bytevector (out_len);
  uint8_t *dst = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_out);
  size_t out_pos = 0U;
  int pending_cr = 0;

  for (size_t k = 0U; k < n_vec; k++)
    {
      SCM cbv = scm_c_vector_ref (s_chunks, k);
      size_t clen = SCM_BYTEVECTOR_LENGTH (cbv);
      if (clen == 0U)
        continue;
      const uint8_t *bytes = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (cbv);
      size_t i = 0U;
      if (pending_cr)
        {
          if (bytes[0] == '\n')
            {
              dst[out_pos++] = '\n';
              pending_cr = 0;
              i = 1U;
            }
          else
            {
              dst[out_pos++] = '\r';
              pending_cr = 0;
              i = 0U;
            }
        }
      while (i < clen)
        {
          const void *found = memchr (bytes + i, '\r', clen - i);
          if (!found)
            {
              size_t rem = clen - i;
              memcpy (dst + out_pos, bytes + i, rem);
              out_pos += rem;
              break;
            }
          size_t cr = (size_t) ((const uint8_t *) found - bytes);
          if (cr > i)
            {
              size_t run = cr - i;
              memcpy (dst + out_pos, bytes + i, run);
              out_pos += run;
            }
          if (cr + 1U == clen)
            {
              pending_cr = 1;
              break;
            }
          else if (bytes[cr + 1U] == '\n')
            {
              dst[out_pos++] = '\n';
              i = cr + 2U;
            }
          else
            {
              dst[out_pos++] = '\r';
              i = cr + 1U;
            }
        }
      scm_remember_upto_here_1 (cbv);
    }

  if (pending_cr)
    dst[out_pos++] = '\r';

  if (out_pos != out_len)
    {
      scm_remember_upto_here_2 (s_chunks, s_out);
      scm_misc_error (fn, "internal CRLF strip length mismatch", SCM_EOL);
    }

  scm_remember_upto_here_2 (s_chunks, s_out);
  return s_out;
}

static SCM
gm_bv_copy_lf_to_crlf_x (SCM s_src, SCM s_dst, SCM s_dst_off)
{
  static const char fn[] = "gm-bv-copy-lf->crlf!";
  if (!scm_is_bytevector (s_src))
    scm_wrong_type_arg_msg (fn, 1, s_src, "bytevector");
  gm_assert_mutable_bytevector (s_dst, 2, fn);
  if (scm_is_eq (s_src, s_dst))
    scm_misc_error (fn, "source and destination bytevectors must not alias", SCM_EOL);

  size_t dst_off = scm_to_size_t (s_dst_off);
  size_t dst_len = SCM_BYTEVECTOR_LENGTH (s_dst);
  if (dst_off > dst_len)
    scm_out_of_range (fn, s_dst_off);

  size_t src_len = SCM_BYTEVECTOR_LENGTH (s_src);
  if (src_len == 0U)
    return scm_from_size_t (dst_off);

  const uint8_t *src = (const uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_src);
  uint8_t *dst = (uint8_t *) SCM_BYTEVECTOR_CONTENTS (s_dst);
  size_t pos = 0U;
  size_t out_pos = dst_off;

  while (pos < src_len)
    {
      const void *nl_ptr = memchr (src + pos, '\n', src_len - pos);
      if (!nl_ptr)
        {
          size_t rem = src_len - pos;
          if (rem > dst_len - out_pos)
            {
              scm_remember_upto_here_2 (s_src, s_dst);
              scm_out_of_range (fn, s_dst_off);
            }
          memcpy (dst + out_pos, src + pos, rem);
          out_pos += rem;
          break;
        }
      size_t nl_idx = (size_t) ((const uint8_t *) nl_ptr - src);
      size_t run = nl_idx - pos;
      if (run > dst_len - out_pos || (dst_len - out_pos - run) < 2U)
        {
          scm_remember_upto_here_2 (s_src, s_dst);
          scm_out_of_range (fn, s_dst_off);
        }
      if (run > 0U)
        {
          memcpy (dst + out_pos, src + pos, run);
          out_pos += run;
        }
      dst[out_pos++] = '\r';
      dst[out_pos++] = '\n';
      pos = nl_idx + 1U;
    }

  scm_remember_upto_here_2 (s_src, s_dst);
  return scm_from_size_t (out_pos);
}

void
gm_init_chunk (void)
{
  GM_DEF_GSUBR ("gm-chunk-analyze!", 3, 0, 0, gm_chunk_analyze_x);
  GM_DEF_GSUBR ("gm-chunk-build-masks", 1, 0, 0, gm_chunk_build_masks);
  GM_DEF_GSUBR ("gm-chunk-byte->point", 2, 0, 0, gm_chunk_byte_to_point);
  GM_DEF_GSUBR ("gm-chunk-point->byte", 4, 1, 0, gm_chunk_point_to_byte);
  GM_DEF_GSUBR ("gm-chunk-byte->point-utf16", 2, 0, 0, gm_chunk_byte_to_point_utf16);
  GM_DEF_GSUBR ("gm-chunk-point-utf16->byte", 4, 1, 0, gm_chunk_point_utf16_to_byte);
  GM_DEF_GSUBR ("gm-chunk-clip-point-utf16", 4, 1, 0, gm_chunk_clip_point_utf16);
  GM_DEF_GSUBR ("gm-chunk-byte->counts", 2, 0, 0, gm_chunk_byte_to_counts);
  GM_DEF_GSUBR ("gm-chunk-byte->count", 3, 0, 0, gm_chunk_byte_to_count);
  GM_DEF_GSUBR ("gm-chunk-count->byte", 4, 0, 0, gm_chunk_count_to_byte);
  GM_DEF_GSUBR ("gm-chunk-valid-split-offset", 3, 0, 0, gm_chunk_valid_split_offset);
  GM_DEF_GSUBR ("gm-chunk-clip-offset", 4, 0, 0, gm_chunk_clip_offset);
  GM_DEF_GSUBR ("gm-chunk-char-boundary?", 3, 0, 0, gm_chunk_is_char_boundary_p);
  GM_DEF_GSUBR ("gm-rope-chunk-bytevector", 1, 3, 0, gm_rope_chunk_bytevector);
  GM_DEF_GSUBR ("gm-chunk-index-splice", 5, 0, 0, gm_chunk_index_splice);
  GM_DEF_GSUBR ("gm-bytes-detect-eol", 1, 2, 0, gm_bytes_detect_eol);
  GM_DEF_GSUBR ("gm-bytes-strip-crlf", 1, 2, 0, gm_bytes_strip_crlf);
  GM_DEF_GSUBR ("gm-chunk-scan-eol", 2, 0, 0, gm_chunk_scan_eol);
  GM_DEF_GSUBR ("gm-chunks-strip-crlf", 1, 0, 0, gm_chunks_strip_crlf);
  GM_DEF_GSUBR ("gm-bv-copy-lf->crlf!", 3, 0, 0, gm_bv_copy_lf_to_crlf_x);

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
