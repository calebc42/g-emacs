#!/usr/bin/env bash
# guixmacs --- Static source and ELF binary invariant checker
# SPDX-License-Identifier: GPL-3.0-or-later
#
# Enforces Milestone 0 static invariants (SPEC.md):
#   INV-C1: Zero C-to-Scheme upcalls in c/kernel/ (source + nm -u)
#   INV-C3: Zero SCM fields in C struct/union definitions in c/kernel/
#   INV-U1: Zero scm_from_utf8_string* outside c/kernel/utf8.c
#   INV-B5: Zero eager #:use-module (fibers ...) or (system repl ...) in scm/guixmacs/
#   INV-B2: Zero (gnu packages tree-sitter) references in guix/guixmacs/packages/
#   DT_NEEDED & RPATH/RUNPATH purity on libguixmacs-kernel.so and bin/guixmacs
#
# Usage:
#   bash tests/test-static-invariants.sh [KERNEL_LIB] [LAUNCHER_BIN]

set -euo pipefail

KERNEL_LIB="${1:-build/libguixmacs-kernel.so}"
EXPLICIT_LAUNCHER="${2:-}"
if [ -n "$EXPLICIT_LAUNCHER" ]; then
  LAUNCHER_BIN="$EXPLICIT_LAUNCHER"
else
  SIBLING_LAUNCHER="$(dirname "$KERNEL_LIB")/guixmacs"
  if [ -e "$SIBLING_LAUNCHER" ]; then
    LAUNCHER_BIN="$SIBLING_LAUNCHER"
  else
    LAUNCHER_BIN=""
  fi
fi

KERNEL_SRC_DIR="${GUIXMACS_KERNEL_SRC_DIR:-c/kernel}"
SCM_DIR="${GUIXMACS_SCM_DIR:-scm/guixmacs}"
GUIX_PKG_DIR="${GUIXMACS_GUIX_PKG_DIR:-guix/guixmacs/packages}"
SKIP_SOURCE_CHECKS="${GUIXMACS_SKIP_SOURCE_CHECKS:-0}"

PASS=0
FAIL=0

pass() {
  PASS=$((PASS + 1))
  printf '[PASS] %s\n' "$1"
}

fail() {
  FAIL=$((FAIL + 1))
  printf '[FAIL] %s\n' "$1" >&2
  if [ $# -ge 2 ] && [ -n "$2" ]; then
    printf '%s\n' "$2" | sed 's/^/       /' >&2
  fi
}

# Shared C comment & string/char literal stripper helper embedded into awk scripts.
C_STRIP_FUNC='
function strip_c_line(line,    i, n, out, c, c2) {
  out = ""
  i = 1
  n = length(line)
  while (i <= n) {
    if (in_comment) {
      if (substr(line, i, 2) == "*/") {
        in_comment = 0
        out = out " "
        i += 2
      } else {
        i++
      }
    } else {
      c2 = substr(line, i, 2)
      c = substr(line, i, 1)
      if (c2 == "/*") {
        in_comment = 1
        out = out " "
        i += 2
      } else if (c2 == "//") {
        break
      } else if (c == "\"") {
        out = out " "
        i++
        while (i <= n) {
          c = substr(line, i, 1)
          if (c == "\\") {
            i += 2
          } else if (c == "\"") {
            i++
            break
          } else {
            i++
          }
        }
      } else if (c == "\047") {
        out = out " "
        i++
        while (i <= n) {
          c = substr(line, i, 1)
          if (c == "\\") {
            i += 2
          } else if (c == "\047") {
            i++
            break
          } else {
            i++
          }
        }
      } else {
        out = out c
        i++
      }
    }
  }
  return out
}
'

# Shared Scheme comment & string/char-literal stripper helper embedded into awk scripts.
SCM_STRIP_FUNC='
function strip_scm_line(line,    i, n, out, c, c2) {
  out = ""
  i = 1
  n = length(line)
  while (i <= n) {
    if (block_depth > 0) {
      c2 = substr(line, i, 2)
      if (c2 == "#|") {
        block_depth++
        i += 2
      } else if (c2 == "|#") {
        block_depth--
        if (block_depth == 0) out = out " "
        i += 2
      } else {
        i++
      }
    } else if (in_str) {
      c = substr(line, i, 1)
      if (c == "\\") {
        i += 2
      } else if (c == "\"") {
        in_str = 0
        out = out " "
        i++
      } else {
        i++
      }
    } else {
      c2 = substr(line, i, 2)
      c = substr(line, i, 1)
      if (c2 == "#|") {
        block_depth = 1
        out = out " "
        i += 2
      } else if (c2 == "#\\") {
        out = out " "
        i += 3
      } else if (c == ";") {
        break
      } else if (c == "\"") {
        in_str = 1
        out = out " "
        i++
      } else {
        out = out c
        i++
      }
    }
  }
  return out
}
'

# --- Source Checks (1-5) ---
if [ "$SKIP_SOURCE_CHECKS" = "0" ]; then
  if [ ! -d "$KERNEL_SRC_DIR" ]; then
    fail "Source directory missing: $KERNEL_SRC_DIR"
  else
    mapfile -t KERNEL_FILES < <(find "$KERNEL_SRC_DIR" -maxdepth 1 -type f \( -name '*.c' -o -name '*.h' \) | sort)
    if [ "${#KERNEL_FILES[@]}" -eq 0 ]; then
      fail "No C source/header files found in $KERNEL_SRC_DIR"
    else
      # Check 1: INV-C1 (Source) — Zero C-to-Scheme upcalls in c/kernel/
      hits="$(awk "$C_STRIP_FUNC"'
        FNR == 1 { in_comment = 0 }
        {
          code = strip_c_line($0)
          if (code ~ /(^|[^A-Za-z0-9_])scm_(call|apply|eval|primitive_eval|c_eval_string|with_guile|i_with_guile)[A-Za-z0-9_]*/) {
            print FILENAME ":" FNR ":" code
          }
        }
      ' "${KERNEL_FILES[@]}")"
      if [ -z "$hits" ]; then
        pass "INV-C1 (source): 0 C-to-Scheme upcalls in $KERNEL_SRC_DIR"
      else
        fail "INV-C1 (source): forbidden C-to-Scheme upcalls in $KERNEL_SRC_DIR" "$hits"
      fi

      # Check 2: INV-C3 (Source) — Zero SCM fields inside C struct/union definitions
      hits="$(awk "$C_STRIP_FUNC"'
        FNR == 1 {
          in_comment = 0
          expect_brace = 0
          struct_depth = 0
        }
        {
          code = strip_c_line($0)
          j = 1
          len = length(code)
          while (j <= len) {
            ch = substr(code, j, 1)
            if (ch ~ /[ \t\r\n]/) {
              j++
              continue
            }
            if (ch ~ /[A-Za-z_]/) {
              start = j
              j++
              while (j <= len && substr(code, j, 1) ~ /[A-Za-z0-9_]/) {
                j++
              }
              tok = substr(code, start, j - start)
            } else {
              tok = ch
              j++
            }

            if (struct_depth == 0) {
              if (tok == "struct" || tok == "union") {
                expect_brace = 1
              } else if (expect_brace == 1) {
                if (tok == "{") {
                  struct_depth = 1
                  expect_brace = 0
                } else if (tok ~ /^[A-Za-z_][A-Za-z0-9_]*$/) {
                  expect_brace = 2
                } else {
                  expect_brace = 0
                }
              } else if (expect_brace == 2) {
                if (tok == "{") {
                  struct_depth = 1
                  expect_brace = 0
                } else {
                  expect_brace = 0
                }
              }
            } else {
              if (tok == "{") {
                struct_depth++
              } else if (tok == "}") {
                struct_depth--
              } else if (tok == "SCM") {
                print FILENAME ":" FNR ": SCM field inside struct/union"
              }
            }
          }
        }
      ' "${KERNEL_FILES[@]}")"
      if [ -z "$hits" ]; then
        pass "INV-C3 (source): 0 SCM fields in struct/union definitions in $KERNEL_SRC_DIR"
      else
        fail "INV-C3 (source): SCM field found inside struct/union in $KERNEL_SRC_DIR" "$hits"
      fi

      # Check 3: INV-U1 (Source) — Zero scm_from_utf8_string* outside utf8.c
      NON_UTF8_FILES=()
      for f in "${KERNEL_FILES[@]}"; do
        if [ "$(basename "$f")" != "utf8.c" ]; then
          NON_UTF8_FILES+=("$f")
        fi
      done
      if [ "${#NON_UTF8_FILES[@]}" -gt 0 ]; then
        hits="$(awk "$C_STRIP_FUNC"'
          FNR == 1 { in_comment = 0 }
          {
            code = strip_c_line($0)
            if (code ~ /(^|[^A-Za-z0-9_])scm_from_utf8_string[A-Za-z0-9_]*/) {
              print FILENAME ":" FNR ":" code
            }
          }
        ' "${NON_UTF8_FILES[@]}")"
      else
        hits=""
      fi
      if [ -z "$hits" ]; then
        pass "INV-U1 (source): 0 scm_from_utf8_string* calls outside utf8.c"
      else
        fail "INV-U1 (source): forbidden scm_from_utf8_string* outside utf8.c" "$hits"
      fi
    fi
  fi

  # Check 4: INV-B5 (Source) — Zero eager (fibers ...) or (system repl ...) imports
  if [ ! -d "$SCM_DIR" ]; then
    fail "Scheme source directory missing: $SCM_DIR"
  else
    mapfile -t SCM_FILES < <(find "$SCM_DIR" -not -path '*/.*' -type f -name '*.scm' | sort)
    if [ "${#SCM_FILES[@]}" -eq 0 ]; then
      fail "No Scheme files found in $SCM_DIR"
    else
      hits="$(awk "$SCM_STRIP_FUNC"'
        function check_file(fname, text) {
          if (fname == "") return
          if (text ~ /#:use-module[[:space:]]+\(+[[:space:]]*(fibers([[:space:]\)]|$)|system[[:space:]]+repl([[:space:]\)]|$))/) {
            print fname ": eager #:use-module of (fibers ...) or (system repl ...)"
          }
        }
        FNR == 1 {
          check_file(cur_file, buf)
          cur_file = FILENAME
          buf = ""
          block_depth = 0
          in_str = 0
        }
        {
          buf = buf " " strip_scm_line($0)
        }
        END {
          check_file(cur_file, buf)
        }
      ' "${SCM_FILES[@]}")"
      if [ -z "$hits" ]; then
        pass "INV-B5 (source): 0 eager (fibers ...) or (system repl ...) imports in $SCM_DIR"
      else
        fail "INV-B5 (source): forbidden eager import in $SCM_DIR" "$hits"
      fi
    fi
  fi

  # Check 5: INV-B2 (Source) — Zero (gnu packages tree-sitter) in guix/guixmacs/packages/
  if [ ! -d "$GUIX_PKG_DIR" ]; then
    fail "Guix package directory missing: $GUIX_PKG_DIR"
  else
    mapfile -t GUIX_FILES < <(find "$GUIX_PKG_DIR" -not -path '*/.*' -type f -name '*.scm' | sort)
    if [ "${#GUIX_FILES[@]}" -eq 0 ]; then
      fail "No Guix package files found in $GUIX_PKG_DIR"
    else
      hits="$(awk "$SCM_STRIP_FUNC"'
        function check_file(fname, text) {
          if (fname == "") return
          if (text ~ /\([[:space:]]*gnu[[:space:]]+packages[[:space:]]+tree-sitter[[:space:]]*\)/) {
            print fname ": forbidden (gnu packages tree-sitter) reference"
          }
        }
        FNR == 1 {
          check_file(cur_file, buf)
          cur_file = FILENAME
          buf = ""
          block_depth = 0
          in_str = 0
        }
        {
          buf = buf " " strip_scm_line($0)
        }
        END {
          check_file(cur_file, buf)
        }
      ' "${GUIX_FILES[@]}")"
      if [ -z "$hits" ]; then
        pass "INV-B2 (source): 0 (gnu packages tree-sitter) references in $GUIX_PKG_DIR"
      else
        fail "INV-B2 (source): forbidden (gnu packages tree-sitter) reference in $GUIX_PKG_DIR" "$hits"
      fi
    fi
  fi
fi

# --- Binary Checks (6-8) ---
KERNEL_NEEDED_WHITELIST='^(libtree-sitter\.so(\.[0-9]+)*|libguile-[0-9]+\.[0-9]+\.so(\.[0-9]+)*|libgc\.so(\.[0-9]+)*|libc\.so(\.[0-9]+)*|libpthread\.so(\.[0-9]+)*|libdl\.so(\.[0-9]+)*|libm\.so(\.[0-9]+)*|libgcc_s\.so(\.[0-9]+)*|ld-linux[^ ]*\.so(\.[0-9]+)*)$'
LAUNCHER_NEEDED_WHITELIST='^(libguixmacs-kernel\.so|libtree-sitter\.so(\.[0-9]+)*|libguile-[0-9]+\.[0-9]+\.so(\.[0-9]+)*|libgc\.so(\.[0-9]+)*|libc\.so(\.[0-9]+)*|libpthread\.so(\.[0-9]+)*|libdl\.so(\.[0-9]+)*|libm\.so(\.[0-9]+)*|libgcc_s\.so(\.[0-9]+)*|ld-linux[^ ]*\.so(\.[0-9]+)*)$'
FORBIDDEN_NEEDED_REGEX='libicu|libstdc\+\+|libpython|libwebkit|libgtk|libX11|libwayland|libnode|libv8|librust'

extract_needed() {
  readelf -d "$1" | awk '/\(NEEDED\)/ { if (match($0, /\[[^]]+\]/)) print substr($0, RSTART + 1, RLENGTH - 2) }'
}

extract_rpath_entries() {
  readelf -d "$1" | awk '
    /\((RPATH|RUNPATH)\)/ {
      if (match($0, /\[[^]]+\]/)) {
        raw = substr($0, RSTART + 1, RLENGTH - 2)
        n = split(raw, parts, ":")
        for (i = 1; i <= n; i++) {
          if (parts[i] != "") print parts[i]
        }
      }
    }
  '
}

check_rpath_clean() {
  local bin="$1"
  local bad=""
  local entry
  while IFS= read -r entry; do
    [ -z "$entry" ] && continue
    if printf '%s\n' "$entry" | grep -Eq '(^|/)build(/|$)' || [ "$entry" = "$PWD/build" ]; then
      bad+="${entry}"$'\n'
    fi
  done < <(extract_rpath_entries "$bin")
  printf '%s' "$bad"
}

if [ ! -f "$KERNEL_LIB" ]; then
  fail "INV-C1 (binary): kernel library not found: $KERNEL_LIB"
  fail "DT_NEEDED/RUNPATH ($KERNEL_LIB): kernel library not found"
else
  # Check 6: INV-C1 (Binary) — Zero undefined Guile upcall symbols in KERNEL_LIB
  upcalls="$(nm -u "$KERNEL_LIB" | grep -E '(^|[^A-Za-z0-9_])(scm_call_|scm_apply|scm_eval|scm_primitive_eval|scm_c_eval_string|scm_with_guile|scm_i_with_guile)' || true)"
  if [ -z "$upcalls" ]; then
    pass "INV-C1 (binary): 0 forbidden Guile upcall symbols in $KERNEL_LIB"
  else
    fail "INV-C1 (binary): forbidden Guile upcall symbols in $KERNEL_LIB" "$upcalls"
  fi

  # Check 7: DT_NEEDED & RPATH/RUNPATH purity on KERNEL_LIB
  kernel_needed="$(extract_needed "$KERNEL_LIB")"
  kernel_err=""
  if [ -z "$kernel_needed" ]; then
    kernel_err+="no DT_NEEDED entries found"$'\n'
  else
    while IFS= read -r lib; do
      [ -z "$lib" ] && continue
      if printf '%s\n' "$lib" | grep -Eiq "$FORBIDDEN_NEEDED_REGEX"; then
        kernel_err+="forbidden DT_NEEDED: $lib"$'\n'
      elif ! printf '%s\n' "$lib" | grep -Eq "$KERNEL_NEEDED_WHITELIST"; then
        kernel_err+="unexpected DT_NEEDED (not in whitelist): $lib"$'\n'
      fi
    done <<< "$kernel_needed"
  fi
  kernel_bad_rpath="$(check_rpath_clean "$KERNEL_LIB")"
  if [ -n "$kernel_bad_rpath" ]; then
    kernel_err+="build-dir leak in RPATH/RUNPATH:"$'\n'"$kernel_bad_rpath"
  fi
  if [ -z "$kernel_err" ]; then
    pass "DT_NEEDED & RUNPATH purity: $KERNEL_LIB ($(printf '%s' "$kernel_needed" | tr '\n' ' ' | sed 's/ $//'))"
  else
    fail "DT_NEEDED & RUNPATH purity failed for $KERNEL_LIB" "$kernel_err"
  fi

  # Check 8: ELF symbol visibility purity on KERNEL_LIB (-fvisibility=hidden)
  exported_syms="$(nm -D --defined-only --format=posix "$KERNEL_LIB" \
    | awk '$1 !~ /^(_init|_fini|_edata|_end|__bss_start)$/ { print $1 }' \
    | sort)"
  expected_syms="$(printf '%s\n' \
    gm_kernel_set_raw_argv \
    gm_signal_watchdog_start \
    scm_init_guixmacs_kernel | sort)"
  if [ "$exported_syms" = "$expected_syms" ]; then
    pass "ELF visibility purity: $KERNEL_LIB exports only the 3 GM_API symbols"
  else
    fail "ELF visibility purity failed for $KERNEL_LIB (expected only 3 GM_API symbols)" "$exported_syms"
  fi
fi

# Check 8: DT_NEEDED & RPATH/RUNPATH purity on LAUNCHER_BIN
if [ -n "$EXPLICIT_LAUNCHER" ] && [ ! -f "$LAUNCHER_BIN" ]; then
  fail "DT_NEEDED & RUNPATH ($LAUNCHER_BIN): launcher binary not found"
elif [ -n "$LAUNCHER_BIN" ] && [ -f "$LAUNCHER_BIN" ]; then
  launcher_needed="$(extract_needed "$LAUNCHER_BIN")"
  launcher_err=""
  if [ -z "$launcher_needed" ]; then
    launcher_err+="no DT_NEEDED entries found"$'\n'
  else
    if ! printf '%s\n' "$launcher_needed" | grep -Eq '^libguixmacs-kernel\.so$'; then
      launcher_err+="missing required DT_NEEDED: libguixmacs-kernel.so"$'\n'
    fi
    if ! printf '%s\n' "$launcher_needed" | grep -Eq '^libtree-sitter\.so(\.[0-9]+)*$'; then
      launcher_err+="missing required DT_NEEDED: libtree-sitter.so.*"$'\n'
    fi
    while IFS= read -r lib; do
      [ -z "$lib" ] && continue
      if printf '%s\n' "$lib" | grep -Eiq "$FORBIDDEN_NEEDED_REGEX"; then
        launcher_err+="forbidden DT_NEEDED: $lib"$'\n'
      elif ! printf '%s\n' "$lib" | grep -Eq "$LAUNCHER_NEEDED_WHITELIST"; then
        launcher_err+="unexpected DT_NEEDED (not in whitelist): $lib"$'\n'
      fi
    done <<< "$launcher_needed"
  fi
  launcher_bad_rpath="$(check_rpath_clean "$LAUNCHER_BIN")"
  if [ -n "$launcher_bad_rpath" ]; then
    launcher_err+="build-dir leak in RPATH/RUNPATH:"$'\n'"$launcher_bad_rpath"
  fi
  if [ -z "$launcher_err" ]; then
    pass "DT_NEEDED & RUNPATH purity: $LAUNCHER_BIN ($(printf '%s' "$launcher_needed" | tr '\n' ' ' | sed 's/ $//'))"
  else
    fail "DT_NEEDED & RUNPATH purity failed for $LAUNCHER_BIN" "$launcher_err"
  fi
fi

printf 'Static invariants summary: %d passed, %d failed\n' "$PASS" "$FAIL"
if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
