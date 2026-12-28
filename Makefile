# SPDX-License-Identifier: GPL-3.0-or-later

VERSION ?= 0.1.0-m1
PREFIX  ?= /usr/local
DESTDIR ?=

CC         ?= gcc
PKG_CONFIG ?= pkg-config
INSTALL    ?= install

# --- Toolchain & Guile Matrix Auto-Detection (3.0 vs 4.0 wip-whippet) ---
# Deferred safely so `make clean` works even outside `guix shell`.
GUILE_PKG ?= $(shell $(PKG_CONFIG) --exists guile-4.0 2>/dev/null && echo guile-4.0 || \
                     ($(PKG_CONFIG) --exists guile-3.0 2>/dev/null && echo guile-3.0 || echo MISSING))
GUILE_EFF_VER := $(patsubst guile-%,%,$(GUILE_PKG))

ifeq ($(GUILE_PKG),guile-4.0)
  WHIPPET_FLAG := -DGUIXMACS_WHIPPET=1
  TOOL_GC_ENV  := GUILE_GC_OPTIONS="$${GUILE_GC_OPTIONS:-heap-size-policy=growable,heap-size=128m,heap-expansiveness=3.0}"
else
  WHIPPET_FLAG := -DGUIXMACS_WHIPPET=0
  TOOL_GC_ENV  :=
endif

GUILE        ?= $(shell $(PKG_CONFIG) --variable=guile $(GUILE_PKG) 2>/dev/null || echo guile)
GUILD        ?= $(shell $(PKG_CONFIG) --variable=guild $(GUILE_PKG) 2>/dev/null || echo guild)
GUILE_CFLAGS := $(subst -I,-isystem ,$(shell $(PKG_CONFIG) --cflags $(GUILE_PKG) 2>/dev/null))
GUILE_LIBS   := $(shell $(PKG_CONFIG) --libs $(GUILE_PKG) 2>/dev/null)

TS_CFLAGS := $(subst -I,-isystem ,$(shell $(PKG_CONFIG) --cflags tree-sitter 2>/dev/null))
TS_LIBS   := $(shell $(PKG_CONFIG) --libs tree-sitter 2>/dev/null)

# Optional store paths baked into bin/guixmacs by Guix (avoids outer shell wrapper)
BAKED_GUILE_LOAD_PATH     ?=
BAKED_GUILE_COMPILED_PATH ?=
TS_GRAMMAR_PATHS          ?= $(if $(GUIX_ENVIRONMENT),$(GUIX_ENVIRONMENT)/lib/tree-sitter)

# --- Install Layout (always under $(PREFIX), never Guile's store prefix) ---
BINDIR           := $(PREFIX)/bin
LIBDIR           := $(PREFIX)/lib
BUNDLE_DIR       := $(LIBDIR)/guixmacs
GUILE_SITE_DIR   := $(PREFIX)/share/guile/site/$(GUILE_EFF_VER)
GUILE_CCACHE_DIR := $(LIBDIR)/guile/$(GUILE_EFF_VER)/site-ccache
GUILE_EXT_DIR    := $(LIBDIR)/guile/$(GUILE_EFF_VER)/extensions

# --- Directories & Sources ---
BUILD_DIR    ?= build
OBJ_DIR      := $(BUILD_DIR)/obj
CCACHE_DIR   := $(BUILD_DIR)/ccache
SCM_DIR      := scm

KERNEL_SRCS  := $(sort $(wildcard c/kernel/*.c))
KERNEL_OBJS  := $(patsubst c/kernel/%.c,$(OBJ_DIR)/kernel/%.o,$(KERNEL_SRCS))
KERNEL_LIB   := $(BUILD_DIR)/libguixmacs-kernel.so

GEN_UNICODE_SRC  := tools/gen-unicode-tables.c
GEN_UNICODE_BIN  := $(BUILD_DIR)/gen-unicode-tables
UNICODE_TABLES_H := $(BUILD_DIR)/unicode_tables.h

LAUNCHER_SRC := c/launcher/main.c
LAUNCHER_OBJ := $(OBJ_DIR)/launcher/main.o
LAUNCHER_BIN := $(BUILD_DIR)/guixmacs

SCM_SRCS     := $(sort $(shell find $(SCM_DIR)/guixmacs -not -path '*/.*' -name '*.scm' 2>/dev/null))
SCM_GOS      := $(patsubst $(SCM_DIR)/%.scm,$(CCACHE_DIR)/%.go,$(SCM_SRCS))
SCM_DEPS_MK  := $(BUILD_DIR)/scm-deps.mk
CORE_GO      := $(BUILD_DIR)/core.go

TS_SMOKE_BIN := $(BUILD_DIR)/test-treesitter-smoke

# --- Strict C11 & Guile Compiler Flags ---
BASE_CFLAGS := -std=c11 -O2 -g -D_GNU_SOURCE \
               -Wall -Wextra -Werror -Wpedantic -Wshadow \
               -Wformat=2 -Wformat-security -Wstrict-prototypes -Wvla \
               -fstack-protector-strong -fstack-clash-protection \
               -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=2 \
               -MMD -MP
HARDEN_LDFLAGS := -Wl,-z,relro,-z,now -Wl,-z,noexecstack
KERNEL_CFLAGS   := $(BASE_CFLAGS) -fPIC -fvisibility=hidden $(GUILE_CFLAGS) $(TS_CFLAGS) -Ic/kernel -I$(BUILD_DIR) \
                   $(WHIPPET_FLAG) \
                   -DGUIXMACS_VERSION='"$(VERSION)"'
LAUNCHER_CFLAGS := $(BASE_CFLAGS) $(GUILE_CFLAGS) $(TS_CFLAGS) -Ic/kernel \
                   $(WHIPPET_FLAG) \
                   -DGUIXMACS_VERSION='"$(VERSION)"' \
                   -DGUIXMACS_GUILE_EFF_VER='"$(GUILE_EFF_VER)"' \
                   -DGUIXMACS_BAKED_LOAD_PATH='"$(BAKED_GUILE_LOAD_PATH)"' \
                   -DGUIXMACS_BAKED_COMPILED_PATH='"$(BAKED_GUILE_COMPILED_PATH)"' \
                   -DGUIXMACS_BAKED_TS_GRAMMAR_PATHS='"$(TS_GRAMMAR_PATHS)"'

GUILD_FLAGS := -O2 \
               -Warity-mismatch \
               -Wunbound-variable \
               -Wunused-variable \
               -Wshadowed-toplevel

# --- Primary Targets ---
.PHONY: all check check-invariants check-unit check-image check-inspect check-repl check-rope check-treesitter check-buffer check-display-map check-m1-adversarial check-snapshot check-compose check-tty check-modifier check-ui-layout check-foundation check-layout check-editor-surface check-nw check-stress \
        check-ubsan bench-boot bench-rope bench-compose bench-tty repl daemon nw nw-dev install clean print-config check-toolchain

all: check-toolchain $(KERNEL_LIB) $(LAUNCHER_BIN) $(SCM_GOS) $(CORE_GO)

check-toolchain:
	@if [ "$(GUILE_PKG)" = "MISSING" ]; then \
	  echo "ERROR: Neither guile-4.0 nor guile-3.0 found via pkg-config." >&2; \
	  echo "Hint: enter development shell with 'guix shell -D -f guix.scm'" >&2; \
	  exit 1; \
	fi
	@if [ -z "$(TS_LIBS)" ]; then \
	  echo "ERROR: tree-sitter.pc not found via pkg-config." >&2; \
	  exit 1; \
	fi

# Build-time Unicode width & UAX #29 table generator (links libunistring ONLY at build time)
$(GEN_UNICODE_BIN): $(GEN_UNICODE_SRC) | $(BUILD_DIR)
	@mkdir -p $(dir $@)
	$(CC) $(BASE_CFLAGS) $(CFLAGS) $(HARDEN_LDFLAGS) $(LDFLAGS) \
	      -o $@ $< -lunistring

$(UNICODE_TABLES_H): $(GEN_UNICODE_BIN) | $(BUILD_DIR)
	$< > $@.tmp && mv -f $@.tmp $@

$(OBJ_DIR)/kernel/unicode.o: $(UNICODE_TABLES_H)

# C11 Kernel Shared Library
$(OBJ_DIR)/kernel/%.o: c/kernel/%.c | $(OBJ_DIR)/kernel
	@mkdir -p $(dir $@)
	$(CC) $(KERNEL_CFLAGS) $(CFLAGS) -c $< -o $@

$(KERNEL_LIB): $(KERNEL_OBJS) | $(BUILD_DIR)
	@mkdir -p $(dir $@)
	$(CC) -shared -Wl,-soname,libguixmacs-kernel.so $(HARDEN_LDFLAGS) $(LDFLAGS) \
	      -o $@ $(KERNEL_OBJS) $(GUILE_LIBS) $(TS_LIBS) -ldl -lpthread

# C11 ELF Launcher (triggers Guix make-dynamic-linker-cache)
$(LAUNCHER_OBJ): $(LAUNCHER_SRC) | $(OBJ_DIR)/launcher
	@mkdir -p $(dir $@)
	$(CC) $(LAUNCHER_CFLAGS) $(CFLAGS) -c $< -o $@

$(LAUNCHER_BIN): $(LAUNCHER_OBJ) $(KERNEL_LIB) | $(BUILD_DIR)
	@mkdir -p $(dir $@)
	$(CC) $(HARDEN_LDFLAGS) $(LDFLAGS) -o $@ $(LAUNCHER_OBJ) \
	      -L$(BUILD_DIR) -Wl,-rpath,$(LIBDIR) \
	      -lguixmacs-kernel $(GUILE_LIBS) \
	      -Wl,--no-as-needed $(TS_LIBS) -Wl,--as-needed -lpthread

# Auto-generated topological per-module .go DAG (parallel make -j safe)
$(SCM_DEPS_MK): $(SCM_DIR)/manifest.scm $(SCM_SRCS) tools/gen-scm-deps.scm tools/manifest-lib.scm
	@mkdir -p $(dir $@)
	$(TOOL_GC_ENV) GUILE_AUTO_COMPILE=0 \
	$(GUILE) --no-auto-compile tools/gen-scm-deps.scm $(SCM_DIR)/manifest.scm $(SCM_DIR) $(CCACHE_DIR) $@

NO_SCM_DEPS_GOALS := clean print-config
EFFECTIVE_GOALS   := $(if $(MAKECMDGOALS),$(filter-out $(NO_SCM_DEPS_GOALS),$(MAKECMDGOALS)),all)
ifneq ($(EFFECTIVE_GOALS),)
ifneq ($(GUILE_PKG),MISSING)
-include $(SCM_DEPS_MK)
endif
endif

# Per-module Scheme .go compilation (strict warning-as-error + atomic rename)
$(CCACHE_DIR)/%.go: $(SCM_DIR)/%.scm tools/compile-go.scm $(KERNEL_LIB)
	@mkdir -p $(dir $@)
	$(TOOL_GC_ENV) GUILE_AUTO_COMPILE=0 \
	GUILE_LOAD_PATH="$(CURDIR)/$(SCM_DIR)$${GUILE_LOAD_PATH:+:$$GUILE_LOAD_PATH}" \
	GUILE_LOAD_COMPILED_PATH="$(CURDIR)/$(CCACHE_DIR)$${GUILE_LOAD_COMPILED_PATH:+:$$GUILE_LOAD_COMPILED_PATH}" \
	GUILE_EXTENSIONS_PATH="$(CURDIR)/$(BUILD_DIR)$${GUILE_EXTENSIONS_PATH:+:$$GUILE_EXTENSIONS_PATH}" \
	LD_LIBRARY_PATH="$(CURDIR)/$(BUILD_DIR)$${LD_LIBRARY_PATH:+:$$LD_LIBRARY_PATH}" \
	$(GUILE) --no-auto-compile tools/compile-go.scm $< $@

# Consolidated single-file core.go ELF bytecode archive
$(CORE_GO): $(SCM_DIR)/manifest.scm $(SCM_SRCS) tools/bundle-go.scm tools/manifest-lib.scm $(KERNEL_LIB) | $(BUILD_DIR)
	@mkdir -p $(dir $@)
	$(TOOL_GC_ENV) GUILE_AUTO_COMPILE=0 \
	GUILE_LOAD_PATH="$(CURDIR)/$(SCM_DIR)$${GUILE_LOAD_PATH:+:$$GUILE_LOAD_PATH}" \
	GUILE_EXTENSIONS_PATH="$(CURDIR)/$(BUILD_DIR)$${GUILE_EXTENSIONS_PATH:+:$$GUILE_EXTENSIONS_PATH}" \
	LD_LIBRARY_PATH="$(CURDIR)/$(BUILD_DIR)$${LD_LIBRARY_PATH:+:$$LD_LIBRARY_PATH}" \
	$(GUILE) --no-auto-compile tools/bundle-go.scm $(SCM_DIR)/manifest.scm $(SCM_DIR) $@

# Pure-C11 Tree-sitter Smoke Test Binary
$(TS_SMOKE_BIN): tests/test-treesitter-smoke.c | $(BUILD_DIR)
	$(CC) $(BASE_CFLAGS) $(TS_CFLAGS) $(CFLAGS) $(HARDEN_LDFLAGS) $(LDFLAGS) \
	      -o $@ $< $(TS_LIBS) -ldl

# Verification Targets (in-tree LD_LIBRARY_PATH; zero build-dir rpath leak)
RUN_ENV = GUILE_AUTO_COMPILE=0 \
          GUIXMACS_CORE_GO="$(CURDIR)/$(CORE_GO)" \
          LD_LIBRARY_PATH="$(CURDIR)/$(BUILD_DIR)$${LD_LIBRARY_PATH:+:$$LD_LIBRARY_PATH}" \
          GUILE_EXTENSIONS_PATH="$(CURDIR)/$(BUILD_DIR)$${GUILE_EXTENSIONS_PATH:+:$$GUILE_EXTENSIONS_PATH}"

# Dev REPL environment (loads loose scm/ sources directly; omits build/ccache)
DEV_ENV = GUILE_AUTO_COMPILE=0 \
          GUIXMACS_DEV=1 \
          GUILE_LOAD_PATH="$(CURDIR)/$(SCM_DIR)$${GUILE_LOAD_PATH:+:$$GUILE_LOAD_PATH}" \
          LD_LIBRARY_PATH="$(CURDIR)/$(BUILD_DIR)$${LD_LIBRARY_PATH:+:$$LD_LIBRARY_PATH}" \
          GUILE_EXTENSIONS_PATH="$(CURDIR)/$(BUILD_DIR)$${GUILE_EXTENSIONS_PATH:+:$$GUILE_EXTENSIONS_PATH}"

repl: check-toolchain $(LAUNCHER_BIN)
	$(DEV_ENV) $(LAUNCHER_BIN) --repl

daemon: check-toolchain $(LAUNCHER_BIN)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(DEV_ENV) $(LAUNCHER_BIN) --daemon $(if $(SOCKET),--socket=$(SOCKET),)

ARGS ?=

nw: check-toolchain $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) -nw $(ARGS)

nw-dev: check-toolchain $(LAUNCHER_BIN)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(DEV_ENV) $(LAUNCHER_BIN) -nw $(ARGS)

check: check-invariants check-unit check-image check-inspect check-repl check-rope check-treesitter check-buffer check-display-map check-m1-adversarial check-snapshot check-compose check-tty check-modifier check-ui-layout check-foundation check-layout check-editor-surface check-nw check-stress

check-invariants: $(KERNEL_LIB) $(LAUNCHER_BIN)
	bash tests/test-static-invariants.sh $(KERNEL_LIB) $(LAUNCHER_BIN)

check-unit: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-kernel.scm

check-image: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-image.scm

check-inspect: $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-inspect.scm

check-repl: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-repl.scm

check-rope: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-rope.scm

bench-rope: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/bench-rope.scm

check-treesitter: $(TS_SMOKE_BIN) $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(TS_SMOKE_BIN)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-treesitter.scm

check-buffer: $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-buffer-fuzz.scm

check-display-map: $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-display-map.scm

check-m1-adversarial: $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-m1-adversarial.scm

check-snapshot: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-snapshot-mvcc.scm

check-compose: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-compose-runtime.scm

bench-compose: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/bench-compose.scm

check-tty: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-tty-protocol.scm

check-modifier: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-ui-modifier.scm

check-ui-layout: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-ui-layout.scm

check-foundation: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-ui-foundation.scm

check-layout: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-layout-golden.scm

check-editor-surface: $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-editor-surface.scm

check-nw: $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-m2e-nw.scm

bench-tty: $(LAUNCHER_BIN) $(CORE_GO)
	TS_GRAMMAR_PATHS="$(TS_GRAMMAR_PATHS)" $(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/bench-tty-frame.scm

check-stress: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(LAUNCHER_BIN) --run-script tests/test-fibers-stress.scm

check-ubsan:
	$(MAKE) BUILD_DIR=build-ubsan \
	  CFLAGS="-fsanitize=undefined -fno-sanitize-recover=all" \
	  LDFLAGS="-fsanitize=undefined" \
	  clean all check-unit check-image check-inspect check-repl check-rope check-treesitter check-buffer check-display-map check-m1-adversarial check-snapshot check-compose check-tty check-modifier check-ui-layout check-foundation check-layout check-editor-surface check-nw check-stress
	rm -rf build-ubsan

bench-boot: $(LAUNCHER_BIN) $(CORE_GO)
	$(RUN_ENV) $(GUILE) --no-auto-compile tests/bench-boot.scm $(LAUNCHER_BIN)

# Install Target (Guix-compatible DESTDIR + PREFIX)
install: all
	$(INSTALL) -d "$(DESTDIR)$(BINDIR)" \
	              "$(DESTDIR)$(LIBDIR)" \
	              "$(DESTDIR)$(BUNDLE_DIR)" \
	              "$(DESTDIR)$(GUILE_EXT_DIR)" \
	              "$(DESTDIR)$(GUILE_SITE_DIR)" \
	              "$(DESTDIR)$(GUILE_CCACHE_DIR)"
	$(INSTALL) -m 0755 $(LAUNCHER_BIN) "$(DESTDIR)$(BINDIR)/guixmacs"
	$(INSTALL) -m 0755 $(KERNEL_LIB) "$(DESTDIR)$(LIBDIR)/libguixmacs-kernel.so"
	$(INSTALL) -m 0644 $(CORE_GO) "$(DESTDIR)$(BUNDLE_DIR)/core.go"
	ln -sf ../../../libguixmacs-kernel.so "$(DESTDIR)$(GUILE_EXT_DIR)/libguixmacs-kernel.so"
	@for f in $(SCM_SRCS); do \
	  rel=$${f#$(SCM_DIR)/}; \
	  $(INSTALL) -D -m 0644 "$$f" "$(DESTDIR)$(GUILE_SITE_DIR)/$$rel"; \
	done
	@for f in $(SCM_GOS); do \
	  rel=$${f#$(CCACHE_DIR)/}; \
	  $(INSTALL) -D -m 0644 "$$f" "$(DESTDIR)$(GUILE_CCACHE_DIR)/$$rel"; \
	done

# Directories & Utilities
$(BUILD_DIR) $(OBJ_DIR)/kernel $(OBJ_DIR)/launcher:
	@mkdir -p $@

print-config:
	@echo "VERSION          = $(VERSION)"
	@echo "PREFIX           = $(PREFIX)"
	@echo "CC               = $(CC)"
	@echo "GUILE_PKG        = $(GUILE_PKG)"
	@echo "GUILE_EFF_VER    = $(GUILE_EFF_VER)"
	@echo "WHIPPET_FLAG     = $(WHIPPET_FLAG)"
	@echo "GUILE            = $(GUILE)"
	@echo "GUILD            = $(GUILD)"
	@echo "GUILE_SITE_DIR   = $(GUILE_SITE_DIR)"
	@echo "GUILE_CCACHE_DIR = $(GUILE_CCACHE_DIR)"
	@echo "GUILE_EXT_DIR    = $(GUILE_EXT_DIR)"

clean:
	rm -rf $(BUILD_DIR)

-include $(wildcard $(OBJ_DIR)/kernel/*.d $(OBJ_DIR)/launcher/*.d)
