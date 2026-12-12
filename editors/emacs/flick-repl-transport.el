;;; flick-repl-transport.el --- Comint buffer and JSON-RPC transport for Flick REPL  -*- lexical-binding: t; -*-

;; Author: Flick contributors
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages, processes, tools
;; URL: https://github.com/bondiano/flick-lang

;;; Commentary:

;; Per-project Flick REPL session lifecycle, `*Flick: <project>*' comint mode,
;; Unix/TCP/stdio Content-Length JSON-RPC transport, and notification dispatch.

;;; Code:

(require 'cl-lib)
(require 'comint)
(require 'json)
(require 'subr-x)
(require 'flick-repl-protocol)
(require 'flick-repl-overlays)

(declare-function flick-repl-interrupt "flick-repl" (&optional callback))
(declare-function flick-repl-restart "flick-repl" (&optional callback))

(defcustom flick-repl-program "flick"
  "Executable used when spawning `flick repl --listen stdio'."
  :type 'string
  :group 'flick-repl)

(defcustom flick-repl-extra-args nil
  "Extra arguments passed after `repl --listen stdio' when spawning a REPL."
  :type '(repeat string)
  :group 'flick-repl)

(cl-defstruct (flick-repl-session
               (:constructor flick-repl--make-session))
  "State for one per-project Flick REPL JSON-RPC session."
  root
  buffer
  process
  transport
  (backend "vm")
  (busy nil)
  (next-id 1)
  (rx-buf (encode-coding-string "" 'binary))
  (pending (make-hash-table :test 'eql))
  (ready nil))

(defvar flick-repl--sessions (make-hash-table :test 'equal)
  "Map from canonical project root string to `flick-repl-session'.")

(defvar-local flick-repl--buffer-session nil
  "REPL session owned by the current `*Flick: <project>*' comint buffer.")

(defvar flick-repl-comint-mode-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "C-c C-c") #'flick-repl-interrupt)
    (define-key map (kbd "C-c C-k") #'flick-repl-restart)
    map)
  "Keymap for `flick-repl-comint-mode'.")

(define-derived-mode flick-repl-comint-mode comint-mode "Flick-REPL"
  "Major mode for interacting with a project Flick REPL over JSON-RPC."
  (setq-local comint-prompt-regexp "^flick\\(?:\\[[^]]+\\]\\)?> ")
  (setq-local comint-input-sender #'flick-repl--comint-sender)
  (setq-local comint-process-echoes nil)
  (setq-local comint-use-prompt-regexp t))

(defun flick-repl--comint-insert (session text)
  "Append TEXT cleanly to SESSION's comint buffer."
  (let ((buf (flick-repl-session-buffer session)))
    (when (buffer-live-p buf)
      (with-current-buffer buf
        (let ((inhibit-read-only t)
              (proc (flick-repl-session-process session)))
          (save-excursion
            (goto-char (if (and proc (marker-position (process-mark proc)))
                           (process-mark proc)
                         (point-max)))
            (insert text)
            (when (and proc (marker-position (process-mark proc)))
              (set-marker (process-mark proc) (point)))))))))

(defun flick-repl--send-request (session method params &optional callback)
  "Send JSON-RPC request METHOD with PARAMS on SESSION.
Invoke CALLBACK with `(RESULT ERROR)' when the reply arrives."
  (let ((proc (flick-repl-session-process session)))
    (unless (and proc (process-live-p proc))
      (error "Flick REPL session is not connected"))
    (let* ((id (flick-repl-session-next-id session))
           (req (flick-repl--json-object
                 "jsonrpc" "2.0"
                 "id" id
                 "method" method
                 "params" (or params (flick-repl--json-object)))))
      (setf (flick-repl-session-next-id session) (1+ id))
      (when callback
        (puthash id callback (flick-repl-session-pending session)))
      (process-send-string proc (flick-repl--encode-frame req))
      id)))

(defun flick-repl--handle-notification (session method params)
  "Dispatch incoming JSON-RPC notification METHOD with PARAMS on SESSION."
  (let ((p (if (hash-table-p params) params (flick-repl--json-object))))
    (pcase method
      ("output"
       (let ((text (gethash "text" p)))
         (when (and (stringp text) (not (string-empty-p text)))
           (flick-repl--comint-insert session text))))
      ("result"
       (let ((display (gethash "display" p)))
         (when (and (stringp display) (not (string-empty-p display)))
           (flick-repl--comint-insert session (format "=> %s\n" display)))))
      ("diagnostics"
       (let* ((file (gethash "file" p))
              (diags (gethash "diagnostics" p))
              (items (if (vectorp diags) (append diags nil) diags)))
         (dolist (d items)
           (let ((dfile (or (gethash "file" d) file))
                 (line (or (gethash "line" d) 1))
                 (col (or (gethash "column" d) 1))
                 (msg (or (gethash "message" d) "error")))
             (flick-repl--comint-insert
              session
              (if dfile
                  (format "%s:%d:%d: %s\n" dfile line col msg)
                (format "%d:%d: %s\n" line col msg)))))
         (when-let* ((buf (flick-repl--find-buffer-for-file file)))
           (flick-repl--apply-diagnostics buf items))))
      ("state"
       (let ((backend (gethash "backend" p))
             (status (gethash "status" p)))
         (when (and (stringp backend) (not (string-empty-p backend)))
           (setf (flick-repl-session-backend session) backend))
         (pcase status
           ("busy"
            (setf (flick-repl-session-busy session) t))
           ("idle"
            (setf (flick-repl-session-busy session) nil)
            (when (eq (gethash "interrupted" p) t)
              (flick-repl--comint-insert
               session
               (format "[%s] interrupted\n" (flick-repl-session-backend session)))))
           ("restarted"
            (setf (flick-repl-session-busy session) nil)
            (flick-repl--clear-project-overlays (flick-repl-session-root session))
            (let* ((summary (gethash "summary" p))
                   (lost (gethash "lostBindings" p))
                   (lost-list (if (vectorp lost) (append lost nil) lost))
                   (lost-str (if lost-list
                                 (format " (lost: %s)" (string-join lost-list ", "))
                               "")))
              (flick-repl--comint-insert
               session
               (format "[%s] restarted%s%s\n"
                       (flick-repl-session-backend session)
                       (if (and (stringp summary) (not (string-empty-p summary)))
                           (format ": %s" summary)
                         "")
                       lost-str)))))
         (force-mode-line-update t))))))

(defun flick-repl--dispatch-frame (session frame)
  "Dispatch one decoded JSON-RPC FRAME belonging to SESSION."
  (let ((id (gethash "id" frame))
        (method (gethash "method" frame)))
    (cond
     (id
      (let ((cb (gethash id (flick-repl-session-pending session))))
        (remhash id (flick-repl-session-pending session))
        (when cb
          (funcall cb (gethash "result" frame) (gethash "error" frame)))))
     ((stringp method)
      (flick-repl--handle-notification session method (gethash "params" frame))))))

(defun flick-repl--process-filter (proc chunk)
  "Accumulate unibyte CHUNK from PROC and dispatch complete JSON-RPC frames."
  (when-let* ((session (process-get proc 'flick-repl-session)))
    (let* ((combined (concat (flick-repl-session-rx-buf session) chunk))
           (parsed (flick-repl--parse-frames combined)))
      (setf (flick-repl-session-rx-buf session) (cdr parsed))
      (dolist (frame (car parsed))
        (flick-repl--dispatch-frame session frame)))))

(defun flick-repl--process-sentinel (proc event)
  "Clean up REPL session when PROC exits or disconnects with EVENT."
  (when-let* ((session (process-get proc 'flick-repl-session)))
    (unless (process-live-p proc)
      (setf (flick-repl-session-busy session) nil)
      (let ((pending (flick-repl-session-pending session))
            (err (flick-repl--json-object "message" (string-trim event))))
        (maphash (lambda (_id cb)
                   (when cb (funcall cb nil err)))
                 pending)
        (clrhash pending))
      (when (eq (gethash (flick-repl-session-root session) flick-repl--sessions) session)
        (remhash (flick-repl-session-root session) flick-repl--sessions))
      (flick-repl--comint-insert session (format "[disconnected: %s]\n" (string-trim event)))
      (force-mode-line-update t))))

(defun flick-repl--comint-sender (proc input)
  "Send interactive INPUT typed in `*Flick: <project>*' over JSON-RPC on PROC."
  (when-let* ((session (process-get proc 'flick-repl-session)))
    (let ((trimmed (string-trim input)))
      (cond
       ((string-empty-p trimmed) nil)
       ((string= trimmed ":restart")
        (flick-repl--send-request session "restart" (flick-repl--json-object)))
       ((string= trimmed ":interrupt")
        (flick-repl--send-request session "interrupt" (flick-repl--json-object)))
       ((string-prefix-p ":backend " trimmed)
        (flick-repl--send-request
         session "setBackend"
         (flick-repl--json-object "backend" (string-trim (substring trimmed 9)))))
       (t
        (flick-repl--send-request
         session "eval"
         (flick-repl--json-object "text" trimmed)))))))

(defun flick-repl--open-transport (root buf)
  "Open a Unix socket, TCP discovery connection, or stdio process for ROOT in BUF.
Returns `(PROCESS TRANSPORT-SYMBOL TOKEN-OR-NIL)'."
  (let* ((project-name (file-name-nondirectory root))
         (proc-name (format "flick-repl:%s" project-name))
         (sock-path (flick-repl--socket-path root))
         (disc-path (flick-repl--discovery-path root))
         (result nil))
    ;; 1. Try existing project Unix domain socket on non-Windows.
    (when (and (not (eq system-type 'windows-nt))
               (file-exists-p sock-path))
      (condition-case nil
          (let ((proc (make-network-process
                       :name proc-name
                       :buffer buf
                       :family 'local
                       :service sock-path
                       :coding 'binary
                       :noquery t
                       :filter #'flick-repl--process-filter
                       :sentinel #'flick-repl--process-sentinel)))
            (setq result (list proc 'unix nil)))
        (error nil)))
    ;; 2. Try existing TCP discovery file + bearer token.
    (when (and (null result) (file-exists-p disc-path))
      (condition-case nil
          (let* ((raw (with-temp-buffer
                        (insert-file-contents disc-path)
                        (buffer-string)))
                 (disc (json-parse-string raw :object-type 'hash-table))
                 (addr (gethash "addr" disc))
                 (tok (gethash "token" disc))
                 (host-port (and (stringp addr) (flick-repl--parse-tcp-addr addr))))
            (when host-port
              (let ((proc (make-network-process
                           :name proc-name
                           :buffer buf
                           :host (car host-port)
                           :service (cdr host-port)
                           :coding 'binary
                           :noquery t
                           :filter #'flick-repl--process-filter
                           :sentinel #'flick-repl--process-sentinel)))
                (setq result (list proc 'tcp tok)))))
        (error nil)))
    ;; 3. Fallback: spawn `flick repl --listen stdio' in project root.
    (when (null result)
      (let* ((default-directory (file-name-as-directory root))
             (has-manifest (file-exists-p (expand-file-name "flick.toml" root)))
             (cmd (append (list flick-repl-program)
                          (when has-manifest (list "--project" root))
                          (list "repl" "--listen" "stdio")
                          flick-repl-extra-args))
             (stderr-buf (get-buffer-create (format " *Flick REPL stderr: %s*" project-name)))
             (proc (make-process
                    :name proc-name
                    :buffer buf
                    :command cmd
                    :connection-type 'pipe
                    :coding 'binary
                    :noquery t
                    :filter #'flick-repl--process-filter
                    :sentinel #'flick-repl--process-sentinel
                    :stderr stderr-buf)))
        (setq result (list proc 'stdio nil))))
    (set-process-coding-system (nth 0 result) 'binary 'binary)
    result))

(defun flick-repl--ensure-session (&optional dir)
  "Return the live `flick-repl-session' for DIR, connecting or starting one."
  (let* ((root (flick-repl--project-root dir))
         (existing (gethash root flick-repl--sessions)))
    (if (and existing
             (process-live-p (flick-repl-session-process existing))
             (buffer-live-p (flick-repl-session-buffer existing)))
        existing
      (let* ((project-name (file-name-nondirectory root))
             (buf-name (format "*Flick: %s*" project-name))
             (buf (get-buffer-create buf-name)))
        (with-current-buffer buf
          (unless (derived-mode-p 'flick-repl-comint-mode)
            (flick-repl-comint-mode))
          (setq default-directory (file-name-as-directory root)))
        (let* ((opened (flick-repl--open-transport root buf))
               (proc (nth 0 opened))
               (transport (nth 1 opened))
               (token (nth 2 opened))
               (session (flick-repl--make-session
                         :root root
                         :buffer buf
                         :process proc
                         :transport transport)))
          (process-put proc 'flick-repl-session session)
          (puthash root session flick-repl--sessions)
          (with-current-buffer buf
            (setq-local flick-repl--buffer-session session)
            (set-marker (process-mark proc) (point-max)))
          (when (and (stringp token) (not (string-empty-p token)))
            (flick-repl--send-request
             session "auth" (flick-repl--json-object "token" token)))
          (flick-repl--send-request
           session "describe" (flick-repl--json-object)
           (lambda (res _err)
             (when (hash-table-p res)
               (let ((b (gethash "backend" res)))
                 (when (and (stringp b) (not (string-empty-p b)))
                   (setf (flick-repl-session-backend session) b)))
               (setf (flick-repl-session-ready session) t)
               (flick-repl--comint-insert
                session
                (format "[%s] connected (%s)\nflick> "
                        (flick-repl-session-backend session)
                        (flick-repl-session-transport session)))
               (force-mode-line-update t))))
          (force-mode-line-update t)
          session)))))

(defun flick-repl--current-session (&optional dir)
  "Return the active `flick-repl-session' for DIR without starting a new one."
  (or flick-repl--buffer-session
      (let* ((root (flick-repl--project-root dir))
             (session (gethash root flick-repl--sessions)))
        (when (and session (process-live-p (flick-repl-session-process session)))
          session))))

(defun flick-repl--shutdown-session (session)
  "Close SESSION cleanly and remove it from the registry."
  (when session
    (let ((proc (flick-repl-session-process session)))
      (when (and proc (process-live-p proc))
        (when (eq (flick-repl-session-transport session) 'stdio)
          (ignore-errors
            (flick-repl--send-request session "shutdown" (flick-repl--json-object)))
          (accept-process-output proc 0.2))
        (delete-process proc)))
    (remhash (flick-repl-session-root session) flick-repl--sessions)
    (force-mode-line-update t)))

(provide 'flick-repl-transport)
;;; flick-repl-transport.el ends here
