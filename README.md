# guixmacs

A clean-slate, non-WebView, zero-Rust, zero-Elisp Scheme Emacs designed for Software Freedom, GNU Guix full-source bootstrappability, and 120 Hz (8.33 ms) interactive responsiveness.

## Architecture Overview

- **~87% Pure Guile 3 Scheme Core**: Snapshot MVCC reactive state, macro-compiled SlotTable Compose runtime, persistent SumTree ropes, Fibers actor concurrency, pure-Guile POSIX TTY Applier (`-nw`), and pure-Scheme AT-SPI2 D-Bus accessibility.
- **~13% Non-Reentrant C11 Leaf Microkernel**: Strictly unidirectional `scm_c_define_gsubr` leaf primitives (zero `scm_call_*` callbacks, zero `SCM` pointers held in C heap structs) for Linux `eventfd`/`epoll`/`signalfd`/`timerfd`/`PTY`/pthread-pool syscalls, split pure-C11 `libtree-sitter-runtime`, and Wayland `wl_shm` + Pixman + HarfBuzz/FreeType typography.
- **GNU Guix Full-Source Bootstrap**: Zero Rust, Node, Kotlin, or Gradle nodes anywhere in `guix graph -t bag-emerged`. Supports both stock Guile 3.0.11 (BDW-GC) and `guile-whippet` (`wip-whippet` parallel moving MMC, 2.5x heap multiplier).

## Research & Design Studies

- [`docs/research/Bootstrappable Guile Scheme Emacs Architecture.txt`](docs/research/Bootstrappable%20Guile%20Scheme%20Emacs%20Architecture.txt) — Final clean-slate architecture and Milestones M0–M6 blueprint.
- [`docs/research/Compose-Driven Guile Emacs Architecture.txt`](docs/research/Compose-Driven%20Guile%20Emacs%20Architecture.txt) — Compose SlotTable/Snapshot MVCC runtime and SumTree/DisplayMap design.
- [`docs/research/Scheme-First Emacs Architecture Feasibility.txt`](docs/research/Scheme-First%20Emacs%20Architecture%20Feasibility.txt) — Feasibility analysis of Scheme-based Emacs architectures.

## Repository Layout

- `guix/` — GNU Guix channel package definitions (`libtree-sitter-runtime`, `c-tree-sitter-*`, `guile-whippet`, `guixmacs`, `guixmacs-whippet`).
- `c/kernel/` — Non-reentrant C11 leaf microkernel (`libguixmacs-kernel.so`).
- `c/launcher/` — Native C11 ELF launcher (`bin/guixmacs`) supporting Guix per-app `etc/ld.so.cache` and single-`mmap` `core.go` boot.
- `scm/guixmacs/` — Pure Guile Scheme core modules.
- `tools/` — Build helpers (`bundle-go.scm`, `verify-m0.sh`).
- `tests/` — Static invariants, SRFI-64 unit tests, pure-C11 Tree-sitter smoke tests, and 100k-turn Fibers stress benchmarks.

## Building & Verification (Milestone 0)

```sh
# Enter development shell with toolchain & dependencies
guix shell -D -f guix.scm

# Build and test locally
make
make check

# Build reproducible Guix packages (default Guile 3.0.11 and Whippet matrix)
guix build -L guix guixmacs
guix build -L guix guixmacs-whippet

# Run full Milestone 0 exit-gate verification
bash tools/verify-m0.sh
```

## License

`guixmacs` is free software distributed under the GNU General Public License, version 3 or later. See [`COPYING`](COPYING).
