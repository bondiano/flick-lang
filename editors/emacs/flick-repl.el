;;; flick-repl.el --- Project REPL client for Flick  -*- lexical-binding: t; -*-

;; Author: Flick contributors
;; Version: 0.3.0
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages, processes, tools
;; URL: https://github.com/bondiano/flick-lang

;;; Commentary:

;; Connects Emacs buffers to the per-project Flick REPL server (`flick repl
;; --listen`) over `flick-repl/0.1` Content-Length JSON-RPC.
;;
;; Discovers an existing project Unix domain socket or authenticated localhost
;; TCP endpoint by nearest `flick.toml`, or spawns `flick repl --listen stdio`
;; directly in the project root.  Provides a comint REPL buffer named
;; `*Flick: <project>*`, `flick-repl-mode` keybindings for sending phrases,
;; regions, and buffers, inline result overlays, exact buffer-line diagnostic
;; overlays, and a mode-line backend/busy indicator.

;;; Code:

(require 'flick-repl-protocol)
(require 'flick-repl-lex)
(require 'flick-repl-phrase)
(require 'flick-repl-overlays)
(require 'flick-repl-transport)

;;;; Mode-line and interactive commands

(defun flick-repl--mode-line-lighter ()
  "Return dynamic mode-line lighter showing backend and busy state."
  (let ((session (flick-repl--current-session)))
    (if (null session)
        " Flick"
      (let ((backend (or (flick-repl-session-backend session) "vm")))
        (if (flick-repl-session-busy session)
            (format " Flick[%s:busy]" backend)
          (format " Flick[%s]" backend))))))

(defun flick-repl--after-change (_beg _end _len)
  "Clear stale inline result overlays after the current buffer is edited."
  (flick-repl--clear-result-overlays (current-buffer)))

(defun flick-repl--eval-span (buf text range end-line &optional callback)
  "Evaluate TEXT at RANGE (ending at 0-based END-LINE) from BUF."
  (let* ((session (flick-repl--ensure-session))
         (file (buffer-file-name buf))
         (params (if (and file range)
                     (flick-repl--json-object "file" file "range" range "text" text)
                   (flick-repl--json-object "text" text)))
         (start-line (if (hash-table-p range)
                         (or (gethash "line" (gethash "start" range)) end-line)
                       end-line)))
    (setf (flick-repl-session-busy session) t)
    (force-mode-line-update t)
    (flick-repl--send-request
     session "eval" params
     (lambda (res err)
       (setf (flick-repl-session-busy session) nil)
       (force-mode-line-update t)
       (when (and (hash-table-p res) (buffer-live-p buf))
         (let ((ok (eq (gethash "ok" res) t))
               (display (gethash "display" res))
               (diags (gethash "diagnostics" res)))
           (if ok
               (progn
                 (flick-repl--clear-diagnostics-in-lines buf start-line end-line)
                 (when (and (stringp display) (not (string-empty-p display)))
                   (flick-repl--set-result-overlay buf end-line display)))
             (when diags
               (flick-repl--clear-diagnostics-in-lines buf start-line end-line)
               (flick-repl--apply-diagnostics buf diags)))))
       (when callback
         (funcall callback res err))))))

;;;###autoload
(defun flick-repl-switch-to-repl ()
  "Switch to the project's `*Flick: <project>*' REPL buffer, starting it if needed."
  (interactive)
  (let ((session (flick-repl--ensure-session)))
    (pop-to-buffer (flick-repl-session-buffer session))))

;;;###autoload
(defun flick-repl-send-phrase (&optional callback)
  "Send the top-level Flick phrase at point to the project REPL.
Optional CALLBACK receives `(RESULT ERROR)'."
  (interactive)
  (let ((phrase (flick-repl-phrase-at-point)))
    (if (null phrase)
        (user-error "No evaluable Flick phrase at point")
      (flick-repl--eval-span
       (current-buffer)
       (plist-get phrase :text)
       (plist-get phrase :range)
       (plist-get phrase :end-line)
       callback)
      phrase)))

;;;###autoload
(defun flick-repl-send-phrase-and-next (&optional callback)
  "Send the top-level Flick phrase at point and advance point to the next phrase."
  (interactive)
  (let ((phrase (flick-repl-send-phrase callback)))
    (when phrase
      (goto-char (plist-get phrase :next-pos)))
    phrase))

;;;###autoload
(defun flick-repl-send-region (beg end &optional callback)
  "Send the active region BEG..END to the project REPL."
  (interactive "r")
  (let* ((text (buffer-substring-no-properties beg end))
         (range (flick-repl--json-object
                 "start" (flick-repl--utf16-pos-at beg)
                 "end" (flick-repl--utf16-pos-at end)))
         (end-line (1- (line-number-at-pos end t))))
    (flick-repl--eval-span (current-buffer) text range end-line callback)))

;;;###autoload
(defun flick-repl-send-buffer (&optional callback)
  "Send the entire current buffer to the project REPL via `evalBuffer'."
  (interactive)
  (let* ((buf (current-buffer))
         (session (flick-repl--ensure-session))
         (file (buffer-file-name buf))
         (text (buffer-substring-no-properties (point-min) (point-max)))
         (params (if file
                     (flick-repl--json-object "file" file "text" text)
                   (flick-repl--json-object "text" text))))
    (setf (flick-repl-session-busy session) t)
    (force-mode-line-update t)
    (flick-repl--send-request
     session "evalBuffer" params
     (lambda (res err)
       (setf (flick-repl-session-busy session) nil)
       (force-mode-line-update t)
       (when (and (hash-table-p res) (buffer-live-p buf))
         (let ((ok (eq (gethash "ok" res) t))
               (results (gethash "results" res))
               (diags (gethash "diagnostics" res)))
           (flick-repl--clear-diagnostic-overlays buf)
           (if ok
               (when (vectorp results)
                 (mapc (lambda (item)
                         (let* ((display (and (hash-table-p item) (gethash "display" item)))
                                (span (and (hash-table-p item) (gethash "span" item)))
                                (range (and (hash-table-p span) (gethash "range" span)))
                                (end-obj (and (hash-table-p range) (gethash "end" range)))
                                (end-line (and (hash-table-p end-obj) (gethash "line" end-obj))))
                           (when (and (stringp display) (integerp end-line))
                             (flick-repl--set-result-overlay buf end-line display))))
                       results))
             (when diags
               (flick-repl--apply-diagnostics buf diags)))))
       (when callback
         (funcall callback res err))))))

;;;###autoload
(defun flick-repl-interrupt (&optional callback)
  "Send a non-blocking `interrupt' RPC to the current project's Flick REPL."
  (interactive)
  (let ((session (flick-repl--current-session)))
    (if (null session)
        (user-error "No active Flick REPL session for this project")
      (flick-repl--send-request session "interrupt" (flick-repl--json-object) callback))))

;;;###autoload
(defun flick-repl-restart (&optional callback)
  "Restart the current project's Flick REPL and clear stale overlays."
  (interactive)
  (let ((session (or (flick-repl--current-session)
                     (flick-repl--ensure-session))))
    (flick-repl--clear-project-overlays (flick-repl-session-root session))
    (flick-repl--send-request
     session "restart" (flick-repl--json-object)
     (lambda (res err)
       (when (hash-table-p res)
         (let ((backend (gethash "backend" res)))
           (when (and (stringp backend) (not (string-empty-p backend)))
             (setf (flick-repl-session-backend session) backend))))
       (setf (flick-repl-session-busy session) nil)
       (force-mode-line-update t)
       (when callback
         (funcall callback res err))))))

(defvar flick-repl-mode-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "C-c C-z") #'flick-repl-switch-to-repl)
    (define-key map (kbd "C-c C-e") #'flick-repl-send-phrase)
    (define-key map (kbd "C-c C-r") #'flick-repl-send-region)
    (define-key map (kbd "C-c C-b") #'flick-repl-send-buffer)
    (define-key map (kbd "C-c C-c") #'flick-repl-interrupt)
    (define-key map (kbd "C-c C-k") #'flick-repl-restart)
    (define-key map (kbd "C-c C-n") #'flick-repl-send-phrase-and-next)
    map)
  "Keymap for `flick-repl-mode'.")

;;;###autoload
(define-minor-mode flick-repl-mode
  "Minor mode for evaluating Flick code in the project REPL."
  :init-value nil
  :lighter (:eval (flick-repl--mode-line-lighter))
  :keymap flick-repl-mode-map
  (if flick-repl-mode
      (add-hook 'after-change-functions #'flick-repl--after-change nil t)
    (remove-hook 'after-change-functions #'flick-repl--after-change t)
    (flick-repl--clear-result-overlays (current-buffer))
    (flick-repl--clear-diagnostic-overlays (current-buffer))))

(provide 'flick-repl)
;;; flick-repl.el ends here
