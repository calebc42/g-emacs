#!/usr/bin/env bash
# guixmacs --- End-to-end Milestone 0 exit-gate verification harness
# SPDX-License-Identifier: GPL-3.0-or-later
#
# Runs all Milestone 0 exit gates across both dual-Guile matrix cells:
#   Gate 1: Guix build-graph purity (INV-B1, INV-B2) + guix.scm check
#   Gate 2: In-tree clean build, make check (invariants, unit, tree-sitter,
#           100k Fibers stress), live INV-B4/INV-B5/INV-F5 probes, bench-boot
#   Gate 3: Full reproducible `guix build` + installed store artifact checks
#           (native ELF, etc/ld.so.cache, DT_NEEDED, clean env -i execution,
#           standalone Fibers resolution, installed cold-boot latency)
#
# Usage:
#   bash tools/verify-m0.sh [--cell 1|2|both] [--skip-guix-build]

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

CELL_MODE="both"
SKIP_GUIX_BUILD=0

usage() {
  cat <<'EOF'
Usage: tools/verify-m0.sh [OPTIONS]

Options:
  --cell 1|2|both     Matrix cell(s) to verify (default: both)
                        1 = guixmacs (Guile 3.0.11 / BDW-GC)
                        2 = guixmacs-whippet (Guile 4.0 / Whippet)
  --skip-guix-build   Skip Gate 3 (full `guix build` & store artifact checks)
  -h, --help          Show this help message
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --cell)
      [ $# -ge 2 ] || { echo "ERROR: --cell requires an argument" >&2; exit 2; }
      CELL_MODE="$2"
      shift 2
      ;;
    --cell=*)
      CELL_MODE="${1#--cell=}"
      shift
      ;;
    --skip-guix-build)
      SKIP_GUIX_BUILD=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

case "$CELL_MODE" in
  1|2|both) ;;
  *) echo "ERROR: --cell must be 1, 2, or both (got: $CELL_MODE)" >&2; exit 2 ;;
esac

PASS=0
FAIL=0

CELL1_INTREE_BOOT="skipped"
CELL2_INTREE_BOOT="skipped"
CELL1_STORE_BOOT="skipped"
CELL2_STORE_BOOT="skipped"
CELL1_OUT="skipped"
CELL2_OUT="skipped"

section() {
  printf '\n========================================================================\n'
  printf '  %s\n' "$1"
  printf '========================================================================\n'
}

pass() {
  PASS=$((PASS + 1))
  printf '[PASS] %s\n' "$1"
}

fail() {
  FAIL=$((FAIL + 1))
  printf '[FAIL] %s\n' "$1" >&2
}

extract_median_ms() {
  printf '%s\n' "$1" | sed -n 's/.*median=\([0-9.]*ms\).*/\1/p' | tail -n 1
}

# ==============================================================================
# Gate 1: Bootstrap & Build-Graph Purity (INV-B1, INV-B2)
# ==============================================================================
section "Gate 1: Bootstrap & Build-Graph Purity (INV-B1, INV-B2)"

CHANNEL_PKGS=(
  libtree-sitter-runtime
  c-tree-sitter-c
  c-tree-sitter-scheme
  guile-fibers-3.0.11
  guile-fibers-whippet
  guile-whippet
  guixmacs
  guixmacs-whippet
)

for pkg in "${CHANNEL_PKGS[@]}"; do
  hits="$(guix graph -L guix -t bag-emerged "$pkg" | grep -iE 'rust|cargo|node|kotlin|gradle|icu4c' || true)"
  if [ -z "$hits" ]; then
    pass "INV-B1 bag-emerged graph clean: $pkg"
  else
    fail "INV-B1 forbidden build-graph node in $pkg: $hits"
  fi
done

if guix build -f guix.scm --dry-run >/dev/null 2>&1; then
  pass "guix.scm resolves cleanly (--dry-run)"
else
  fail "guix.scm failed to resolve (--dry-run)"
fi

# ==============================================================================
# Gate 2: In-Tree Dual-Guile Build, make check, Live Probes, & bench-boot
# ==============================================================================
run_intree_cell() {
  local cell_id="$1"
  local pkg_name="$2"
  local exp_ver="$3"
  local exp_gc="$4"
  local label="Cell ${cell_id} (${pkg_name}, Guile ${exp_ver} / ${exp_gc})"

  section "Gate 2 [${label}]: In-Tree Clean Build, make check, & Live Probes"

  local bench_file
  bench_file="$(mktemp)"

  if guix shell -L guix -D "$pkg_name" -- bash -c '
    set -euo pipefail
    exp_ver="$1"
    exp_gc="$2"
    bench_out="$3"

    make clean
    make -j"$(nproc)" all CC=gcc
    make check CC=gcc

    export GUILE_AUTO_COMPILE=0
    export GUIXMACS_CORE_GO="$PWD/build/core.go"
    export LD_LIBRARY_PATH="$PWD/build${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
    export GUILE_EXTENSIONS_PATH="$PWD/build${GUILE_EXTENSIONS_PATH:+:$GUILE_EXTENSIONS_PATH}"

    # Live INV-B5: --boot-probe=verbose, --version, --info, and zero eager Fibers/REPL
    probe_out="$(./build/guixmacs --boot-probe=verbose 2>/dev/null)"
    printf "  boot-probe=verbose: %s\n" "$probe_out"
    printf "%s\n" "$probe_out" | grep -Eq "boot-probe ok:.*Guile ${exp_ver}.*${exp_gc}.*abi 1"

    ver_out="$(./build/guixmacs --version 2>/dev/null)"
    printf "  --version:          %s\n" "$ver_out"
    printf "%s\n" "$ver_out" | grep -Eq "Guile ${exp_ver}.*${exp_gc}"

    ./build/guixmacs --info >/dev/null 2>&1

    ./build/guixmacs --eval "
      (when (or (resolve-module (quote (fibers)) #f #:ensure #f)
                (resolve-module (quote (system repl repl)) #f #:ensure #f))
        (exit 1))
    " 2>/dev/null
    printf "  INV-B5 lazy-import check: OK\n"

    # Live INV-B4: backtrace reports guixmacs/result.scm, never core.go.combined.scm
    set +e
    bt_err="$(./build/guixmacs --eval "(begin (use-modules (guixmacs result)) (result-unwrap-or 42 #f))" 2>&1 >/dev/null)"
    bt_rc=$?
    set -e
    if [ "$bt_rc" -eq 0 ]; then
      echo "ERROR: expected non-zero exit for INV-B4 backtrace probe" >&2
      exit 1
    fi
    if ! printf "%s\n" "$bt_err" | grep -q "guixmacs/result.scm"; then
      echo "ERROR: INV-B4 backtrace missing guixmacs/result.scm:" >&2
      printf "%s\n" "$bt_err" >&2
      exit 1
    fi
    if printf "%s\n" "$bt_err" | grep -q "core.go.combined.scm"; then
      echo "ERROR: INV-B4 backtrace leaked core.go.combined.scm" >&2
      exit 1
    fi
    printf "  INV-B4 core.go backtrace source location: OK\n"

    # Live INV-F5: unwatched SIGTERM terminates --eval via default-signal watchdog (exit 143)
    sig_ready="$(mktemp)"
    rm -f "$sig_ready"
    trap "rm -f \"$sig_ready\"" EXIT
    ./build/guixmacs --eval "(begin (call-with-output-file \"$sig_ready\" (lambda (p) (display \"READY\" p))) (sleep 10))" >/dev/null 2>&1 &
    sig_pid=$!
    waited=0
    while [ ! -s "$sig_ready" ] && [ "$waited" -lt 60 ]; do
      sleep 0.05
      waited=$((waited + 1))
    done
    if [ ! -s "$sig_ready" ]; then
      kill -KILL "$sig_pid" 2>/dev/null || true
      echo "ERROR: INV-F5 watchdog probe timed out waiting for READY" >&2
      exit 1
    fi
    kill -TERM "$sig_pid"
    set +e
    wait "$sig_pid"
    sig_rc=$?
    set -e
    if [ "$sig_rc" -ne 143 ]; then
      echo "ERROR: INV-F5 expected SIGTERM exit 143, got $sig_rc" >&2
      exit 1
    fi
    printf "  INV-F5 default-signal SIGTERM watchdog: OK (exit 143)\n"

    # Cold-boot benchmark
    make bench-boot | tee "$bench_out"
  ' _ "$exp_ver" "$exp_gc" "$bench_file"; then
    local med
    med="$(extract_median_ms "$(cat "$bench_file")")"
    if [ "$cell_id" = "1" ]; then
      CELL1_INTREE_BOOT="${med:-ok}"
    else
      CELL2_INTREE_BOOT="${med:-ok}"
    fi
    pass "Gate 2 [${label}]: build, make check, live probes, bench-boot (median=${med:-ok})"
  else
    fail "Gate 2 [${label}]: failed"
  fi

  rm -f "$bench_file"
}

if [ "$CELL_MODE" = "1" ] || [ "$CELL_MODE" = "both" ]; then
  run_intree_cell 1 guixmacs 3.0 bdw-gc
fi
if [ "$CELL_MODE" = "2" ] || [ "$CELL_MODE" = "both" ]; then
  run_intree_cell 2 guixmacs-whippet 4.0 whippet
fi

# ==============================================================================
# Gate 3: Full Reproducible `guix build` & Installed Store Artifact Checks
# ==============================================================================
run_store_cell() {
  local cell_id="$1"
  local pkg_name="$2"
  local exp_ver="$3"
  local exp_gc="$4"
  local label="Cell ${cell_id} (${pkg_name}, Guile ${exp_ver} / ${exp_gc})"

  section "Gate 3 [${label}]: Reproducible guix build & Installed Artifact Verification"

  local build_out_file
  build_out_file="$(mktemp)"

  if ! guix build -L guix "$pkg_name" >"$build_out_file"; then
    rm -f "$build_out_file"
    fail "Gate 3 [${label}]: guix build -L guix ${pkg_name} failed"
    return
  fi

  local out
  out="$(grep -vE -- '-(debug|doc|static)$' "$build_out_file" | tail -n 1)"
  rm -f "$build_out_file"

  if [ -z "$out" ] || [ ! -d "$out" ] || [ ! -x "$out/bin/guixmacs" ]; then
    fail "Gate 3 [${label}]: invalid store output path: ${out:-<empty>}"
    return
  fi
  printf "  store output: %s\n" "$out"

  if [ "$cell_id" = "1" ]; then
    CELL1_OUT="$out"
  else
    CELL2_OUT="$out"
  fi

  local bench_file
  bench_file="$(mktemp)"

  if guix shell -L guix -D "$pkg_name" -- bash -c '
    set -euo pipefail
    out="$1"
    exp_ver="$2"
    exp_gc="$3"
    bench_out="$4"

    # 1. Native ELF binary (not a shell wrapper) & expected store artifacts (INV-B4)
    readelf -h "$out/bin/guixmacs" >/dev/null
    test -f "$out/etc/ld.so.cache"
    test -f "$out/lib/guixmacs/core.go"
    test -f "$out/lib/libguixmacs-kernel.so"
    printf "  installed layout (ELF, etc/ld.so.cache, core.go, kernel.so): OK\n"

    # 2. Installed binary ELF invariants (DT_NEEDED, RUNPATH, zero upcalls)
    GUIXMACS_SKIP_SOURCE_CHECKS=1 \
      bash tests/test-static-invariants.sh "$out/lib/libguixmacs-kernel.so" "$out/bin/guixmacs"

    # 3. Clean-environment standalone execution (env -i HOME=/tmp)
    probe_out="$(env -i HOME=/tmp "$out/bin/guixmacs" --boot-probe=verbose 2>/dev/null)"
    printf "  standalone boot-probe=verbose: %s\n" "$probe_out"
    printf "%s\n" "$probe_out" | grep -Eq "boot-probe ok:.*Guile ${exp_ver}.*${exp_gc}.*abi 1"

    env -i HOME=/tmp "$out/bin/guixmacs" --version >/dev/null 2>&1
    env -i HOME=/tmp "$out/bin/guixmacs" --info >/dev/null 2>&1

    # Clean-env INV-B5 + INV-B4 check (separate --eval so expand-time use-modules (fibers) does not trigger)
    env -i HOME=/tmp "$out/bin/guixmacs" --eval "
      (begin
        (when (or (resolve-module (quote (fibers)) #f #:ensure #f)
                  (resolve-module (quote (system repl repl)) #f #:ensure #f))
          (exit 1))
        (use-modules (system vm program) (guixmacs result))
        (let ((src (program-source result-unwrap-or 0)))
          (unless (and (pair? src) (pair? (cdr src)) (equal? (cadr src) \"guixmacs/result.scm\"))
            (exit 2))))
    " 2>/dev/null

    # Clean-env baked ABI-matched Fibers verification
    fibers_out="$(env -i HOME=/tmp "$out/bin/guixmacs" --eval "
      (begin
        (use-modules (fibers))
        (run-fibers (lambda () (display \"BAKED_FIBERS_OK\") (newline))
                    #:hz 100 #:parallelism 1 #:drain? #t))
    " 2>/dev/null)"
    printf "%s\n" "$fibers_out" | grep -qx "BAKED_FIBERS_OK"
    printf "  standalone env -i probes (INV-B4, INV-B5, baked Fibers): OK\n"

    # 4. Standalone installed cold-boot benchmark
    BENCH_CLEAN_ENV=1 guile --no-auto-compile tests/bench-boot.scm "$out/bin/guixmacs" | tee "$bench_out"
  ' _ "$out" "$exp_ver" "$exp_gc" "$bench_file"; then
    local med
    med="$(extract_median_ms "$(cat "$bench_file")")"
    if [ "$cell_id" = "1" ]; then
      CELL1_STORE_BOOT="${med:-ok}"
    else
      CELL2_STORE_BOOT="${med:-ok}"
    fi
    pass "Gate 3 [${label}]: guix build + installed artifact checks (median=${med:-ok})"
  else
    fail "Gate 3 [${label}]: installed artifact verification failed"
  fi

  rm -f "$bench_file"
}

if [ "$SKIP_GUIX_BUILD" -eq 0 ]; then
  if [ "$CELL_MODE" = "1" ] || [ "$CELL_MODE" = "both" ]; then
    run_store_cell 1 guixmacs 3.0 bdw-gc
  fi
  if [ "$CELL_MODE" = "2" ] || [ "$CELL_MODE" = "both" ]; then
    run_store_cell 2 guixmacs-whippet 4.0 whippet
  fi
else
  printf '\n[INFO] Gate 3 skipped (--skip-guix-build)\n'
fi

# ==============================================================================
# Final Summary
# ==============================================================================
section "Milestone 0 Exit-Gate Summary"
printf '  Cell 1 (guixmacs / Guile 3.0.11):         in-tree=%-10s  store=%-10s  out=%s\n' \
  "$CELL1_INTREE_BOOT" "$CELL1_STORE_BOOT" "$CELL1_OUT"
printf '  Cell 2 (guixmacs-whippet / Guile 4.0):    in-tree=%-10s  store=%-10s  out=%s\n' \
  "$CELL2_INTREE_BOOT" "$CELL2_STORE_BOOT" "$CELL2_OUT"
printf '  Total checks: %d passed, %d failed\n' "$PASS" "$FAIL"

if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
