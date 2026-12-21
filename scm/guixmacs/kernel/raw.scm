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
            GM_EMFILE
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
            gm-signalfd-unblock!
            gm-signalfd-release-fd!
            gm-timerfd-create
            gm-timerfd-arm!
            gm-timerfd-read!
            ;; epoll & signal constants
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
            <gm-pty>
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
            <gm-pool>
            gm-pool-create
            gm-pool?
            gm-pool-notify-fd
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
            gm-pool-destroy-detach-fd!))

(eval-when (expand load eval)
  (load-extension "libguixmacs-kernel" "scm_init_guixmacs_kernel"))
