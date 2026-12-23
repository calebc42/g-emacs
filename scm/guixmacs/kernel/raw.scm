;;; guixmacs --- Raw FFI bindings to non-reentrant C11 leaf microkernel
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs kernel raw)
  #:export (;; Core kernel primitives
            gm-kernel-abi-version
            gm-kernel-version
            gm-kernel-whippet?
            gm-monotonic-ns
            gm-fd-close!
            gm-fd-set-nonblock!
            gm-errno->string
            ;; POSIX errno constants
            GM_EBADF
            GM_EINVAL
            GM_ECANCELED
            GM_EFBIG
            GM_ENOENT
            GM_EACCES
            GM_ESRCH
            GM_ECHILD
            GM_EMFILE
            GM_ENAMETOOLONG
            ;; UTF-8 & raw-bytes boundary primitives
            gm-utf8-valid?
            gm-utf8-scan-prefix
            gm-utf8-trailing-incomplete
            gm-utf8-decode-lossy
            gm-utf8-decode-strict
            gm-raw-argv
            gm-getenv-bytes
            ;; eventfd / epoll / signalfd / timerfd primitives
            gm-eventfd-create
            gm-eventfd-signal!
            gm-eventfd-drain!
            gm-epoll-create
            gm-epoll-ctl!
            gm-epoll-poll!
            gm-signalfd-create
            gm-signalfd-read!
            gm-signalfd-release-fd!
            gm-timerfd-create
            gm-timerfd-arm!
            gm-timerfd-read!
            gm-read-regular-file-bounded
            ;; epoll & signal constants
            GM_EPOLL_MAX_BATCH
            GM_EPOLL_CTL_ADD
            GM_EPOLL_CTL_MOD
            GM_EPOLL_CTL_DEL
            GM_EPOLLIN
            GM_EPOLLOUT
            GM_EPOLLERR
            GM_EPOLLHUP
            GM_EPOLLRDHUP
            GM_EPOLLET
            GM_EPOLLONESHOT
            GM_SIGINT
            GM_SIGTERM
            GM_SIGHUP
            GM_SIGCHLD
            GM_SIGWINCH
            GM_SIGUSR1
            GM_SIGUSR2
            ;; PTY primitives
            gm-pty-spawn
            gm-pty?
            gm-pty-fd
            gm-pty-pid
            gm-pty-resize!
            gm-pty-read!
            gm-pty-write!
            gm-pty-kill!
            gm-pty-waitpid
            gm-pty-reap-terminate!
            gm-pty-pidfd
            gm-pty-detach-pidfd!
            gm-pty-detach-fd!
            gm-pty-close!
            ;; Pure-C11 worker pool primitives
            gm-pool-create
            gm-pool?
            gm-pool-notify-fd
            gm-pool-dup-notify-fd
            gm-pool-submit-read-file!
            gm-pool-submit-write-file!
            gm-pool-submit-stat!
            gm-pool-submit-readdir!
            gm-pool-submit-getaddrinfo!
            gm-pool-submit-fsync!
            gm-pool-submit-sleep-us!
            gm-pool-poll!
            gm-pool-begin-shutdown!
            gm-pool-destroy!
            gm-pool-destroy-detach-fd!
            ;; M1A 1 KiB multi-block Rope chunk C11 bitmask primitives
            gm-chunk-analyze!
            gm-chunk-build-masks
            gm-chunk-byte->point
            gm-chunk-point->byte
            gm-chunk-byte->counts
            gm-chunk-count->byte
            gm-chunk-valid-split-offset
            gm-chunk-char-boundary?
            gm-rope-chunk-bytevector
            GM_CHUNK_BLOCK_BYTES
            GM_CHUNK_MAX_BYTES
            GM_CHUNK_MIN_BYTES
            GM_CHUNK_BLOCK_MASKS_LEN
            GM_CHUNK_MASKS_LEN
            GM_CHUNK_FLAG_NON_ASCII
            GM_CHUNK_FLAG_TABS
            GM_CHUNK_FLAG_RAW_BYTES
            GM_CHUNK_FLAG_CR
            ;; M1B Incremental Tree-sitter C11 leaf primitives
            gm-ts-load-language
            gm-ts-language-abi-version
            gm-ts-parser-new
            gm-ts-parser?
            gm-ts-parser-free!
            gm-ts-parser-set-language!
            gm-ts-parser-reset!
            gm-ts-parser-set-included-ranges!
            gm-ts-parser-parse-slice!
            gm-ts-tree?
            gm-ts-tree-copy
            gm-ts-tree-free!
            gm-ts-tree-edit!
            gm-ts-tree-changed-ranges
            gm-ts-tree-root-node
            gm-ts-node-type
            gm-ts-node-symbol
            gm-ts-node-flags
            gm-ts-node-range
            gm-ts-node-child-counts
            gm-ts-node-child
            gm-ts-node-named-child
            gm-ts-node-child-by-field-name
            gm-ts-node-parent
            gm-ts-node-next-named-sibling
            gm-ts-node-prev-named-sibling
            gm-ts-node-descendant-for-byte-range
            gm-ts-node-named-descendant-for-byte-range
            gm-ts-node-sexp
            gm-ts-query-new
            gm-ts-query?
            gm-ts-query-free!
            gm-ts-query-capture-names
            gm-ts-query-pattern-count
            gm-ts-query-captures-in-range
            GM_TS_NODE_FLAG_NAMED
            GM_TS_NODE_FLAG_HAS_ERROR
            GM_TS_NODE_FLAG_MISSING
            GM_TS_NODE_FLAG_EXTRA
            GM_TS_NODE_FLAG_ERROR))

(eval-when (expand load eval)
  (load-extension "libguixmacs-kernel" "scm_init_guixmacs_kernel"))
