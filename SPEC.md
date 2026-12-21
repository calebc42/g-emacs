# guixmacs Milestone 0 Specification (Normative Invariants)

## 1. Scope & Evolution Policy

This document records the **normative Milestone 0 invariants** empirically established across Components 1–4 and pre-Component-5 hardening. Every invariant carries a stable `INV-*` identifier referenced by static checks, unit/stress tests, and future milestones.

- **Normative (`INV-*`)**: Hard runtime physics—Guix bootstrap purity, non-reentrant C11 leaf boundaries, Fibers/Whippet concurrency safety, UTF-8/raw-byte lossless boundaries, and error taxonomy. Violations are defects.
- **Provisional**: High-level Scheme API ergonomics (`<io-pool>`, `<pty>`, `<managed-fd>`, `(guixmacs contracts)`) remain open to refinement as Milestone 1 (SumTree + Tree-sitter) and Milestone 2 (Compose + `-nw` TTY) exercise them. Full API and wire-protocol crystallization happens after the Milestone 2 `-nw` MVP, prior to Milestone 3's Wayland C11 renderer.

---

## 2. Bootstrap & Packaging Purity (`INV-B*`)

- **`INV-B1` — Zero Rust/Node/Kotlin/Gradle Build Graph**: `guix graph -L guix -t bag-emerged <pkg>` MUST contain zero `rust`, `cargo`, `node`, `kotlin`, or `gradle` nodes across all channel packages (`libtree-sitter-runtime`, `c-tree-sitter-*`, `guile-fibers-*`, `guile-whippet`, `guixmacs`, `guixmacs-whippet`).
- **`INV-B2` — Pure-C11 Tree-Sitter Isolation**: `libtree-sitter-runtime` builds strictly from amalgamated ISO C11 (`AMALGAMATED=1`) with its bundled header-only `lib/src/unicode/`—zero `icu4c`, zero Python, zero C++. Channel modules MUST NOT import `(gnu packages tree-sitter)`.
- **`INV-B3` — Dual-Guile Matrix Parity**: All C11 and Scheme sources MUST compile with zero warnings (`-std=c11 -Wall -Wextra -Werror -Wpedantic -Wshadow` and `guild` strict warnings `-Warity-mismatch -Wunbound-variable -Wunused-variable -Wshadowed-toplevel`) and pass all gates identically on:
  - **Cell 1**: Stock Guile 3.0.11 (BDW-GC) + `guile-fibers-3.0.11`.
  - **Cell 2**: `guile-whippet` (Guile 4.0 parallel moving MMC) + `guile-fibers-whippet`.
- **`INV-B4` — Fast-Start ELF Launcher & Source-Preserving `core.go`**: `bin/guixmacs` MUST remain a native C11 ELF executable (no outer shell wrapper) so Guix generates `<out>/etc/ld.so.cache` (`$ORIGIN/../etc/ld.so.cache`). The launcher defaults `GUILE_AUTO_COMPILE=0`, prepends baked ABI-matched store paths ahead of user `GUILE_LOAD_PATH` / `GUILE_LOAD_COMPILED_PATH` (unless `GUIXMACS_DEV=1` is set), and, under `GUIXMACS_WHIPPET=1`, defaults `GUILE_GC_OPTIONS` to lowercase `heap-size-policy=growable,heap-size=32m,heap-expansiveness=2.5`. Production boot loads consolidated `core.go` in a single `mmap` (`scm_load_thunk_from_file`), and `tools/bundle-go.scm` MUST preserve authentic per-file `guixmacs/<path>.scm:line:col` source locations (for backtraces and M2 `syntax-source` keys) while ignoring dotfiles/Emacs lockfiles.
- **`INV-B5` — Zero Eager Cold-Boot Imports**: The `--boot-probe` cold-boot path MUST NOT eagerly import `(fibers ...)` or `(system repl ...)`; kernel and boot modules MUST use `#:autoload` for both.

---

## 3. Non-Reentrant C11 Leaf Microkernel (`INV-C*`)

- **`INV-C1` — Zero C-to-Scheme Upcalls**: `nm -u build/libguixmacs-kernel.so` MUST contain zero undefined references to `scm_call_*`, `scm_apply*`, `scm_eval*`, `scm_primitive_eval*`, `scm_c_eval_string*`, `scm_with_guile`, or `scm_i_with_guile`.
- **`INV-C2` — Zero Blocking Syscalls on Guile Mutator Threads**: Every C `gsubr` called on a Guile mutator thread MUST be non-blocking (`O_NONBLOCK | O_CLOEXEC` descriptors, `epoll_wait(..., timeout=0)`, `waitpid(..., WNOHANG)`). Any bounded C wait (e.g., `gm-pty-spawn` error-pipe `read`, `gm-pool-destroy!` `pthread_join`) MUST execute inside `scm_without_guile` so Whippet's cooperative stop-the-world GC can never deadlock.
- **`INV-C3` — Zero `SCM` Values on the C Heap & Moving-GC Discipline**: C `malloc` structs (`gm_pty_t`, `gm_pool_t`, `gm_job_t`) MUST store only C primitives. All Scheme inputs are copied into C-owned memory before returning or handing off to worker threads, and C leaves accessing Scheme bytevector/foreign-object internals MUST guard liveness with `scm_remember_upto_here_1` and never retain interior pointers across Guile allocations (Whippet moving MMC safety).
- **`INV-C4` — Pure-C11 Worker Pool Threads**: Worker threads created by `gm-pool-create` use raw `pthread_create` (invoked inside `scm_without_guile` with all asynchronous signals blocked via `pthread_sigmask`, leaving synchronous fault signals deliverable so workers never steal signals from `signalfd` or Guile), NEVER call `libguile` or Whippet, and notify Fibers strictly by writing to a non-blocking `eventfd`.
- **`INV-C5` — `EINTR` Retry Discipline**: Restartable POSIX syscalls MUST retry on `EINTR` via `GM_RETRY_EINTR`. `close(2)` MUST NEVER be retried on `EINTR` (Linux always releases the descriptor, so retrying causes FD-reuse races).
- **`INV-C6` — Kernel ABI Handshake**: `guixmacs-main` verifies `(gm-kernel-abi-version)` equals `%expected-kernel-abi` (`1`) at boot and exits with status `3` on mismatch.

---

## 4. Fibers & Cooperative-GC Concurrency (`INV-F*`)

- **`INV-F1` — Continuation Barrier Law**: Fibers code MUST NEVER suspend across intermediate C stack frames or `dynamic-wind` handlers. Fibers-safe scoped cleanup uses `with-exception-handler #:unwind? #t`.
- **`INV-F2` — FD Close & Waiter Hygiene**: Every Fibers-visible FD MUST be closed via `close-fd!` / Guile's `close-fdes` (so Guile's fdes-finalizers clear Fibers's `scheduler-fd-waiters` cache *before* the OS releases/recycles the FD). Descriptors are owned by `<managed-fd>` with atomic double-close protection, and C foreign-object wrappers MUST transfer FD ownership via explicit detach hooks (`gm-pty-detach-fd!`, `gm-pty-detach-pidfd!`, `gm-pool-destroy-detach-fd!`) to prevent GC/finalizer double-close.
- **`INV-F3` — After-GC Callback Purity**: Guardian pump callbacks registered on `after-gc-hook` (Guile 3.0) or `add-after-gc-callback!` (Guile 4.0) MUST be non-reentrant, non-suspending, and MUST NEVER invoke suspendable port I/O (raw `close-fdes` / core `(@ (guile) close-port)` only).
- **`INV-F4` — Parallel CML Non-Loss Semantics**: Composable FD operations (`make-managed-fd-operation`) implement `'W -> 'C -> 'S` with `'C -> 'W` rollback on spurious wakeups, `nack` waiter cancellation, and close-condition wakeup so unselected `choice-operation` branches never consume or lose unread kernel events.
- **`INV-F5` — Signal-Mask Discipline**: `signalfd`-managed signals (`SIGWINCH`, `SIGCHLD`, `SIGUSR1`, `SIGUSR2`, and—in all non-oneshot runtime modes including default, `--eval`, `--run-script`, and `--repl`—`SIGINT`, `SIGTERM`, `SIGHUP`) are blocked via `pthread_sigmask(SIG_BLOCK, ...)` before `scm_boot_guile` spawns GC/finalizer threads. A detached pure-C11 default-signal watchdog (`gm_signal_watchdog_start`) delivers unwatched `SIGINT`/`SIGTERM`/`SIGHUP` (preserving `SIG_DFL` termination, `SIG_IGN`/`nohup`, and Guile `sigaction` handlers) and atomically yields to active `signalfd` watchers via refcounted mask handoff (`gm-signalfd-release-fd!` on close) without ever unblocking signals on Fibers worker threads. `SIGPWR`, `SIGXCPU`, `SIGKILL`, `SIGSTOP`, synchronous hardware faults, and NPTL reserved signals are NEVER blocked and are rejected (`-EINVAL`) by `gm-signalfd-create` and `gm-signalfd-unblock!`; `gm-signalfd-create` restores the prior signal mask on failure. PTY children reset their signal mask to empty between `fork()` and `execve()` using strictly async-signal-safe calls.

---

## 5. UTF-8 & Lossless Raw-Byte Boundary (`INV-U*`)

- **`INV-U1` — Zero Raw `scm_from_utf8_string*` on External Bytes**: Outside `c/kernel/utf8.c`, C leaves MUST NOT call `scm_from_utf8_string*` on untrusted OS/libc bytes (`strerror_r`, `gai_strerror`, etc.). Lossy text conversion routes through `gm_utf8_to_scm_lossy` (RFC 3629 + Unicode §3.9 maximal-subpart `U+FFFD`), making C-layer `decoding-error` crashes impossible.
- **`INV-U2` — Immutable Lossless `<os-path>`**: `<os-path>` stores an immutable NUL-free bytevector alongside a cached valid UTF-8 string (or `#f`). All path-taking APIs accept either Scheme `string` or `<os-path>`, reject embedded NUL bytes (`0x00`), and `io-readdir` returns `(ok (list of <os-path>))` without destructive decoding.
- **`INV-U3` — Streaming Chunk-Boundary UTF-8 Decoder**: `<utf8-decoder>` buffers 1–3 trailing incomplete UTF-8 bytes across arbitrary read boundaries and applies Unicode §3.9 maximal-subpart replacement (`'lossy`) or reports exact stream byte-offset `<utf8-error>` (`'strict`).
- **`INV-U4` — Process Locale**: `c/launcher/main.c` initializes UTF-8 `LC_CTYPE` (falling back to `C.UTF-8` when the environment locale is non-UTF-8) and pins `LC_NUMERIC` to `C`.

---

## 6. Error Taxonomy (`INV-E*`)

- **`INV-E1` — Typed Result ADT for Expected Failures**: OS, I/O, and runtime failures return `(ok value)` or `(err <kernel-error>)` (or `(err <utf8-error>)` for strict UTF-8 decoding). High-level Scheme APIs never leak raw negative errnos.
- **`INV-E2` — Compound `&assertion` for Caller/Contract Violations**: Invalid argument types, out-of-range bytevector slices, embedded NUL bytes, missing Fibers scheduler, and invalid contract/implementation usage raise a compound exception via `raise-assertion-error` in `(guixmacs result)` (re-exported by `(guixmacs utf8)`), satisfying `(error? e)`, `(assertion-failure? e)`, and `(exception-with-message? e)` on both Guile 3.0.11 and 4.0 Whippet.
- **`INV-E3` — Unwrap Exception**: `result-unwrap!` raises a compound `&guixmacs-kernel-error` + `&message` exception (inheriting `&error`).

---

## 7. Local Dev Workflow & Open Pre-Component-5 Passes

- **Interactive dev REPL (loose `scm/` hot-reload, skips `core.go`)**:
  - `guix shell -L guix -D guixmacs -- make repl CC=gcc` (Cell 1, Guile 3.0.11)
  - `guix shell -L guix -D guixmacs-whippet -- make repl CC=gcc` (Cell 2, Guile 4.0 Whippet)
- **Full dual-matrix build (including `core.go`)**:
  - `guix shell -L guix -D guixmacs -- make clean all CC=gcc`
  - `guix shell -L guix -D guixmacs-whippet -- make clean all CC=gcc`
- **Tracked remediation passes before Component 5** (documented in `liturature.org`):
  - High-severity (individual passes): All resolved! *(Findings #7, #8, #9, #10, and #11 resolved.)*
  - Medium-severity pass: All resolved! *(Findings #12, #13, #14, and #15 resolved.)*
  - Low-severity pass: All resolved! *(Cold-boot eager-import trim & benchmark, `README.md` GC wording, exported `GM_E*` errno constants, `pty-resize!` `xpix`/`ypix` bounds, `pty-read-all #:max-bytes`, `result-match` validation, and `env.scm` `osrelease` / monotonic-clock / `continuation-barrier-error?`.)*
