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

(defvar-local flick-repl--buffer-root nil
  "Canonical project root owned by the current `*Flick: <project>*' buffer.")

(defconst flick-repl--prompt "flick> "
  "Interactive prompt displayed in `*Flick: <project>*' comint buffers.")

(defconst flick-repl--help-text
  (concat
   "Flick REPL commands:\n"
   "  :t, :type <expr>           Show the type of an expression\n"
   "  :k, :kind <type>           Show the kind of a type\n"
   "  :i, :info <name>           Inspect a name, its definition, and instances\n"
   "  :b, :browse [Module]       List exports of a module or the current session\n"
   "  :doc <name>                Show a signature and its /// documentation\n"
   "  :search [--all] <query>    Search for functions by type signature or name\n"
   "  :ls, :env [prefix|Module]  List visible names and modules\n"
   "  :backend [name]            List available backends or switch active backend\n"
   "  :handle <expr>             Install a session-wide effect handler\n"
   "  :provide <expr>            Install a session-wide service layer\n"
   "  :restart                   Restart the backend and restore the session\n"
   "  :interrupt                 Interrupt the running evaluation\n"
   "  :help, :h, :?              Show this command summary\n"
   "  :quit, :q                  Disconnect this REPL buffer")
  "Command reference printed by `:help', `:h', and `:?' in the comint buffer.")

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

(defun flick-repl--comint-pmark (buf proc)
  "Return the insertion position for comint output in BUF for PROC."
  (with-current-buffer buf
    (if (and proc (marker-position (process-mark proc)))
        (marker-position (process-mark proc))
      (point-max))))

(defun flick-repl--comint-at-prompt-p (buf proc)
  "Return non-nil when BUF's process mark sits right after a REPL prompt."
  (with-current-buffer buf
    (let ((pmark (flick-repl--comint-pmark buf proc))
          (inhibit-field-text-motion t))
      (save-excursion
        (goto-char pmark)
        (string-match-p
         "\\`flick\\(?:\\[[^]]+\\]\\)?> \\'"
         (buffer-substring-no-properties (line-beginning-position) pmark))))))

(defun flick-repl--comint-insert (session text)
  "Append raw TEXT cleanly to SESSION's comint buffer via `comint-output-filter'."
  (let ((buf (flick-repl-session-buffer session))
        (proc (flick-repl-session-process session)))
    (when (and (buffer-live-p buf) (stringp text) (not (string-empty-p text)))
      (if (and proc
               (process-live-p proc)
               (eq (process-buffer proc) buf)
               (marker-position (process-mark proc)))
          (comint-output-filter proc text)
        (with-current-buffer buf
          (let ((inhibit-read-only t))
            (save-excursion
              (goto-char (flick-repl--comint-pmark buf proc))
              (insert text)
              (when (and proc (marker-position (process-mark proc)))
                (set-marker (process-mark proc) (point))))))))))

(defun flick-repl--comint-insert-line (session text)
  "Insert TEXT on its own line(s) in SESSION's comint buffer, ending with newline."
  (let ((buf (flick-repl-session-buffer session))
        (proc (flick-repl-session-process session)))
    (when (and (buffer-live-p buf) (stringp text) (not (string-empty-p text)))
      (let* ((need-leading-nl
              (with-current-buffer buf
                (save-excursion
                  (goto-char (flick-repl--comint-pmark buf proc))
                  (not (bolp)))))
             (need-trailing-nl (not (string-suffix-p "\n" text)))
             (out (concat (if need-leading-nl "\n" "")
                          text
                          (if need-trailing-nl "\n" ""))))
        (flick-repl--comint-insert session out)))))

(defun flick-repl--comint-emit-prompt (session)
  "Emit `flick-repl--prompt' in SESSION's comint buffer unless already at one."
  (let ((buf (flick-repl-session-buffer session))
        (proc (flick-repl-session-process session)))
    (when (and (buffer-live-p buf)
               (or (null proc) (process-live-p proc))
               (not (flick-repl--comint-at-prompt-p buf proc)))
      (let ((need-nl
             (with-current-buffer buf
               (save-excursion
                 (goto-char (flick-repl--comint-pmark buf proc))
                 (not (bolp))))))
        (flick-repl--comint-insert
         session
         (if need-nl
             (concat "\n" flick-repl--prompt)
           flick-repl--prompt))))))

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
           (let ((buf (flick-repl-session-buffer session))
                 (proc (flick-repl-session-process session)))
             (flick-repl--comint-insert
              session
              (if (and (buffer-live-p buf) (flick-repl--comint-at-prompt-p buf proc))
                  (concat "\n" text)
                text))))))
      ("result"
       (let ((display (gethash "display" p)))
         (when (and (stringp display) (not (string-empty-p display)))
           (flick-repl--comint-insert-line session (format "=> %s" display)))))
      ("diagnostics"
       (let* ((file (gethash "file" p))
              (diags (gethash "diagnostics" p))
              (items (if (vectorp diags) (append diags nil) diags)))
         (dolist (d items)
           (let ((dfile (or (gethash "file" d) file))
                 (line (or (gethash "line" d) 1))
                 (col (or (gethash "column" d) 1))
                 (msg (or (gethash "message" d) "error")))
             (flick-repl--comint-insert-line
              session
              (if dfile
                  (format "%s:%d:%d: %s" dfile line col msg)
                (format "%d:%d: %s" line col msg)))))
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
              (flick-repl--comint-insert-line
               session
               (format "[%s] interrupted" (flick-repl-session-backend session))))
            (when (flick-repl-session-ready session)
              (flick-repl--comint-emit-prompt session)))
           ("restarted"
            (setf (flick-repl-session-busy session) nil)
            (flick-repl--clear-project-overlays (flick-repl-session-root session))
            (let* ((summary (gethash "summary" p))
                   (lost (gethash "lostBindings" p))
                   (lost-list (if (vectorp lost) (append lost nil) lost))
                   (lost-str (if lost-list
                                 (format " (lost: %s)" (string-join lost-list ", "))
                               "")))
              (flick-repl--comint-insert-line
               session
               (format "[%s] restarted%s%s"
                       (flick-repl-session-backend session)
                       (if (and (stringp summary) (not (string-empty-p summary)))
                           (format ": %s" summary)
                         "")
                       lost-str)))
            (when (flick-repl-session-ready session)
              (flick-repl--comint-emit-prompt session))))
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
      (flick-repl--comint-insert-line session (format "[disconnected: %s]" (string-trim event)))
      (force-mode-line-update t))))

(defun flick-repl--rpc-error-message (err fallback)
  "Extract human-readable error message from JSON-RPC error ERR or FALLBACK."
  (or (and (hash-table-p err)
           (let ((msg (gethash "message" err)))
             (and (stringp msg) (not (string-empty-p msg)) msg)))
      fallback))

(defun flick-repl--split-command (trimmed)
  "Split colon command TRIMMED into `(CMD . ARG)'."
  (if (string-match "\\`\\([^ \t\n\r]+\\)\\(?:[ \t\n\r]+\\(\\(?:.\\|\n\\)*\\)\\)?\\'" trimmed)
      (cons (match-string 1 trimmed)
            (string-trim (or (match-string 2 trimmed) "")))
    (cons trimmed "")))

(defun flick-repl--parse-search-args (arg)
  "Parse optional `--all' flag from `:search' ARG as `(QUERY . ALL-P)'."
  (let ((trimmed (string-trim (or arg ""))))
    (cond
     ((string-match "\\`--all\\(?:[ \t\n\r]+\\(\\(?:.\\|\n\\)*\\)\\)?\\'" trimmed)
      (cons (string-trim (or (match-string 1 trimmed) "")) t))
     ((string-match "\\`\\(\\(?:.\\|\n\\)*?\\)[ \t\n\r]+--all\\'" trimmed)
      (cons (string-trim (match-string 1 trimmed)) t))
     (t
      (cons trimmed nil)))))

(defun flick-repl--handle-inspect-reply (session res err)
  "Render JSON-RPC `inspect' reply `(RES ERR)' into SESSION's comint buffer."
  (cond
   (err
    (flick-repl--comint-insert-line
     session
     (flick-repl--rpc-error-message err "inspect RPC error")))
   ((hash-table-p res)
    (let ((stdout (gethash "stdout" res))
          (ok (gethash "ok" res))
          (interrupted (eq (gethash "interrupted" res) t))
          (output (gethash "output" res))
          (errmsg (gethash "error" res)))
      (when (and (stringp stdout) (not (string-empty-p stdout)))
        (flick-repl--comint-insert-line session stdout))
      (if (eq ok :false)
          (flick-repl--comint-insert-line
           session
           (cond
            (interrupted "interrupted")
            ((and (stringp errmsg) (not (string-empty-p errmsg))) errmsg)
            (t "inspect failed")))
        (when (and (stringp output) (not (string-empty-p output)))
          (flick-repl--comint-insert-line session output))))))
  (flick-repl--comint-emit-prompt session))

(defun flick-repl--handle-describe-backends-reply (session res err)
  "Render bare `:backend' `describe' reply `(RES ERR)' into SESSION's buffer."
  (cond
   (err
    (flick-repl--comint-insert-line
     session
     (flick-repl--rpc-error-message err "describe RPC error")))
   ((hash-table-p res)
    (let ((backend (gethash "backend" res))
          (backends (gethash "backends" res)))
      (when (and (stringp backend) (not (string-empty-p backend)))
        (setf (flick-repl-session-backend session) backend)
        (force-mode-line-update t))
      (let ((active (or (and (stringp backend) (not (string-empty-p backend)) backend)
                        (flick-repl-session-backend session)
                        "vm")))
        (cond
         ((and (stringp backends) (not (string-empty-p backends)))
          (if (string= (string-trim backends) active)
              (flick-repl--comint-insert-line session (format "backend: %s" active))
            (flick-repl--comint-insert-line
             session
             (format "backend: %s\n%s" active backends))))
         ((vectorp backends)
          (flick-repl--comint-insert-line
           session
           (format "backend: %s\nbackends: %s"
                   active
                   (mapconcat #'identity (append backends nil) ", "))))
         (t
          (flick-repl--comint-insert-line session (format "backend: %s" active))))))))
  (flick-repl--comint-emit-prompt session))

(defun flick-repl--handle-lifecycle-reply (session res err fallback-error)
  "Render `restart'/`setBackend' reply `(RES ERR)' errors and re-emit prompt."
  (cond
   (err
    (flick-repl--comint-insert-line
     session
     (flick-repl--rpc-error-message err fallback-error)))
   ((hash-table-p res)
    (let ((backend (gethash "backend" res))
          (ok (gethash "ok" res))
          (errmsg (gethash "error" res)))
      (when (and (stringp backend) (not (string-empty-p backend)))
        (setf (flick-repl-session-backend session) backend)
        (force-mode-line-update t))
      (when (eq ok :false)
        (flick-repl--comint-insert-line
         session
         (if (and (stringp errmsg) (not (string-empty-p errmsg)))
             errmsg
           fallback-error))))))
  (flick-repl--comint-emit-prompt session))

(defun flick-repl--handle-eval-reply (session res err)
  "Handle comint `eval' reply `(RES ERR)' fallback errors and re-emit prompt."
  (cond
   (err
    (flick-repl--comint-insert-line
     session
     (flick-repl--rpc-error-message err "eval RPC error")))
   ((hash-table-p res)
    (let* ((ok (gethash "ok" res))
           (interrupted (eq (gethash "interrupted" res) t))
           (diags (gethash "diagnostics" res))
           (has-diags (or (and (vectorp diags) (> (length diags) 0))
                          (and (listp diags) (not (null diags)))))
           (errmsg (gethash "error" res)))
      (when (and (eq ok :false)
                 (not interrupted)
                 (not has-diags)
                 (stringp errmsg)
                 (not (string-empty-p errmsg)))
        (flick-repl--comint-insert-line session errmsg)))))
  (flick-repl--comint-emit-prompt session))

(defun flick-repl--comint-sender (proc input)
  "Send interactive INPUT typed in `*Flick: <project>*' over JSON-RPC on PROC."
  (when-let* ((session (process-get proc 'flick-repl-session)))
    (let ((trimmed (string-trim input)))
      (if (string-empty-p trimmed)
          (flick-repl--comint-emit-prompt session)
        (let* ((parts (when (string-prefix-p ":" trimmed)
                        (flick-repl--split-command trimmed)))
               (cmd (car parts))
               (arg (cdr parts)))
          (pcase cmd
            ((or ":quit" ":q")
             ;; Defer teardown until `comint-send-input' finishes post-sender hooks.
             (run-at-time 0 nil #'flick-repl--shutdown-session session))
            ((or ":help" ":h" ":?")
             (flick-repl--comint-insert-line session flick-repl--help-text)
             (flick-repl--comint-emit-prompt session))
            (":restart"
             (flick-repl--clear-project-overlays (flick-repl-session-root session))
             (flick-repl--send-request
              session "restart" (flick-repl--json-object)
              (lambda (res err)
                (flick-repl--handle-lifecycle-reply session res err "restart failed"))))
            (":interrupt"
             (flick-repl--send-request
              session "interrupt" (flick-repl--json-object)
              (lambda (_res err)
                (when err
                  (flick-repl--comint-insert-line
                   session
                   (flick-repl--rpc-error-message err "interrupt RPC error")))
                (unless (flick-repl-session-busy session)
                  (flick-repl--comint-emit-prompt session)))))
            (":backend"
             (if (string-empty-p arg)
                 (flick-repl--send-request
                  session "describe" (flick-repl--json-object)
                  (lambda (res err)
                    (flick-repl--handle-describe-backends-reply session res err)))
               (flick-repl--send-request
                session "setBackend"
                (flick-repl--json-object "backend" arg)
                (lambda (res err)
                  (flick-repl--handle-lifecycle-reply session res err "failed to switch backend")))))
            ((or ":t" ":type" ":k" ":kind" ":i" ":info" ":b" ":browse" ":doc")
             (flick-repl--send-request
              session "inspect"
              (flick-repl--json-object "kind" cmd "target" arg)
              (lambda (res err)
                (flick-repl--handle-inspect-reply session res err))))
            (":search"
             (let* ((parsed (flick-repl--parse-search-args arg))
                    (query (car parsed))
                    (all-p (cdr parsed))
                    (params (if all-p
                                (flick-repl--json-object "kind" ":search" "target" query "all" t)
                              (flick-repl--json-object "kind" ":search" "target" query))))
               (flick-repl--send-request
                session "inspect" params
                (lambda (res err)
                  (flick-repl--handle-inspect-reply session res err)))))
            ((or ":ls" ":env")
             (flick-repl--send-request
              session "inspect"
              (flick-repl--json-object "kind" ":ls" "target" arg)
              (lambda (res err)
                (flick-repl--handle-inspect-reply session res err))))
            (_
             (flick-repl--send-request
              session "eval"
              (flick-repl--json-object "text" trimmed)
              (lambda (res err)
                (flick-repl--handle-eval-reply session res err))))))))))

(defun flick-repl--find-buffer-for-root (root)
  "Return an existing live Flick REPL comint buffer owned by ROOT, or nil."
  (cl-find-if
   (lambda (buf)
     (and (buffer-live-p buf)
          (with-current-buffer buf
            (and (derived-mode-p 'flick-repl-comint-mode)
                 (equal flick-repl--buffer-root root)))))
   (buffer-list)))

(defun flick-repl--buffer-available-for-root-p (name root)
  "Return non-nil if buffer NAME does not exist or already belongs to ROOT."
  (let ((existing (get-buffer name)))
    (or (null existing)
        (with-current-buffer existing
          (and (derived-mode-p 'flick-repl-comint-mode)
               (equal flick-repl--buffer-root root))))))

(defun flick-repl--choose-buffer-label (root)
  "Choose a unique human-readable label for ROOT's `*Flick: <label>*' buffer."
  (let* ((base (file-name-nondirectory root))
         (label (if (string-empty-p base) root base))
         (parent-dir (file-name-directory root)))
    (while (and (not (flick-repl--buffer-available-for-root-p
                      (format "*Flick: %s*" label) root))
                parent-dir)
      (let* ((trimmed (directory-file-name parent-dir))
             (part (file-name-nondirectory trimmed))
             (next-parent (file-name-directory trimmed)))
        (if (or (string-empty-p part) (equal trimmed parent-dir))
            (setq parent-dir nil)
          (setq label (concat part "/" label)
                parent-dir (if (equal next-parent parent-dir) nil next-parent)))))
    label))

(defun flick-repl--get-or-create-buffer (root)
  "Return the `*Flick: <label>*' comint buffer owned by canonical project ROOT."
  (or (flick-repl--find-buffer-for-root root)
      (let* ((label (flick-repl--choose-buffer-label root))
             (candidate (format "*Flick: %s*" label))
             (buf-name (if (flick-repl--buffer-available-for-root-p candidate root)
                           candidate
                         (generate-new-buffer-name candidate)))
             (buf (get-buffer-create buf-name)))
        (with-current-buffer buf
          (unless (derived-mode-p 'flick-repl-comint-mode)
            (flick-repl-comint-mode))
          (setq default-directory (file-name-as-directory root))
          (setq-local flick-repl--buffer-root root))
        buf)))

(defun flick-repl--buffer-label (buf root)
  "Return the disambiguated label for comint BUF belonging to ROOT."
  (let ((name (and (buffer-live-p buf) (buffer-name buf))))
    (if (and name (string-match "\\`\\*Flick: \\(.+\\)\\*\\'" name))
        (match-string 1 name)
      (let ((base (file-name-nondirectory root)))
        (if (string-empty-p base) root base)))))

(defun flick-repl--open-transport (root buf)
  "Open a Unix socket, TCP discovery connection, or stdio process for ROOT in BUF.
Returns `(PROCESS TRANSPORT-SYMBOL TOKEN-OR-NIL)'."
  (let* ((project-label (flick-repl--buffer-label buf root))
         (proc-name (format "flick-repl:%s" project-label))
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
             (stderr-buf (get-buffer-create (format " *Flick REPL stderr: %s*" project-label)))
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
      (let* ((buf (flick-repl--get-or-create-buffer root))
             (opened (flick-repl--open-transport root buf))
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
          (setq-local flick-repl--buffer-root root)
          (goto-char (point-max))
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
             (flick-repl--comint-insert-line
              session
              (format "[%s] connected (%s)"
                      (flick-repl-session-backend session)
                      (flick-repl-session-transport session)))
             (flick-repl--comint-emit-prompt session)
             (force-mode-line-update t))))
        (force-mode-line-update t)
        session))))

(defun flick-repl--current-session (&optional dir)
  "Return the active `flick-repl-session' for DIR without starting a new one."
  (or (and (null dir)
           flick-repl--buffer-session
           (process-live-p (flick-repl-session-process flick-repl--buffer-session))
           flick-repl--buffer-session)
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
