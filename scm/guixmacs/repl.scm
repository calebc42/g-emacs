;;; guixmacs --- Public facade for Fibers-safe Unix-socket RPC server, client & REPL
;;; SPDX-License-Identifier: GPL-3.0-or-later

(define-module (guixmacs repl)
  #:use-module (guixmacs rpc)
  #:use-module (guixmacs repl transport)
  #:use-module (guixmacs repl server)
  #:use-module (guixmacs repl client)
  #:use-module (guixmacs repl cli)
  #:re-export (;; Re-exported RPC registry & error API
               <rpc-error>
               make-rpc-error
               rpc-error?
               rpc-error-code
               rpc-error-message
               rpc-error-data
               format-rpc-error
               <rpc-context>
               make-rpc-context
               rpc-context?
               rpc-context-server
               rpc-context-image
               rpc-context-id
               rpc-context-method
               rpc-context-module
               rpc-context-set-module!
               rpc-context-closed?
               rpc-context-closed-operation
               rpc-context-cancelled?
               rpc-context-cancel-operation
               rpc-context-notify!
               <rpc-method-entry>
               rpc-method-entry?
               rpc-method-entry-name
               rpc-method-entry-handler
               rpc-method-entry-mode
               rpc-method-entry-doc
               rpc-method-entry-params
               rpc-method-entry-enabled?
               <rpc-notification-entry>
               rpc-notification-entry?
               rpc-notification-entry-name
               rpc-notification-entry-handler
               rpc-notification-entry-mode
               rpc-notification-entry-doc
               rpc-notification-entry-params
               rpc-notification-entry-enabled?
               <rpc-registry>
               make-rpc-registry
               rpc-registry?
               default-rpc-registry
               copy-rpc-registry
               register-rpc-method!
               unregister-rpc-method!
               lookup-rpc-method
               registered-rpc-methods
               register-rpc-notification!
               unregister-rpc-notification!
               lookup-rpc-notification
               registered-rpc-notifications
               rpc-registry-capabilities
               rpc-registry-describe
               ;; Default socket path resolution
               default-repl-socket-path
               ;; Built-in RPC registry seeders
               register-core-rpc-handlers!
               register-builtin-rpc-handlers!
               make-builtin-rpc-registry
               ;; Server lifecycle
               <repl-server>
               repl-server?
               repl-server-image
               repl-server-socket-path
               repl-server-registry
               repl-server-running?
               repl-server-stopped-operation
               start-repl-server
               stop-repl-server!
               call-with-repl-server
               ;; Client lifecycle & RPC
               <repl-client>
               repl-client?
               repl-client-socket-path
               repl-client-open?
               repl-client-server-info
               repl-client-last-error
               repl-client-closed-operation
               repl-connect
               repl-client-close!
               call-with-repl-client
               repl-client-request
               repl-client-notify!
               repl-client-cancel!
               repl-client-ping
               repl-client-rpc-describe
               repl-client-eval-region
               repl-client-eval-file-region
               repl-client-eval-list
               repl-client-set-module!
               repl-client-reload-module!
               repl-client-load-file!
               repl-client-describe
               repl-client-inspect-slot
               repl-client-apropos
               repl-client-find-source
               repl-client-shutdown!
               ;; Interactive & one-shot CLI entry points
               run-interactive-repl
               run-repl-daemon
               run-repl-client
               run-repl-oneshot))
