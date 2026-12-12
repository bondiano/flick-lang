;;; flick-repl-overlays.el --- Inline result and diagnostic overlays for Flick REPL  -*- lexical-binding: t; -*-

;; Author: Flick contributors
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages, processes, tools
;; URL: https://github.com/bondiano/flick-lang

;;; Commentary:

;; Manages inline ` => <value> : <type>' result overlays and exact-line
;; UTF-16 diagnostic overlays in Flick source buffers.

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'flick-repl-protocol)

(defface flick-repl-inline-result-face
  '((t :inherit font-lock-comment-face :slant italic))
  "Face used for inline ` => <value> : <type>' REPL result overlays."
  :group 'flick-repl)

(defface flick-repl-error-face
  '((((supports :underline (:style wave)))
     :underline (:style wave :color "Red1"))
    (t :inherit error :underline t))
  "Face used for REPL diagnostic overlays in source buffers."
  :group 'flick-repl)

(defun flick-repl--clear-result-overlays (buf)
  "Remove all Flick REPL inline result overlays from BUF."
  (when (buffer-live-p buf)
    (with-current-buffer buf
      (remove-overlays (point-min) (point-max) 'flick-repl-result t))))

(defun flick-repl--set-result-overlay (buf end-line display)
  "Show inline ` => DISPLAY' overlay at the end of 0-based END-LINE in BUF."
  (when (and (buffer-live-p buf) display (not (string-empty-p display)))
    (with-current-buffer buf
      (save-excursion
        (goto-char (point-min))
        (forward-line (max 0 end-line))
        (let ((bol (line-beginning-position))
              (eol (line-end-position)))
          (remove-overlays bol (min (point-max) (1+ eol)) 'flick-repl-result t)
          (let ((ov (make-overlay eol eol buf t nil)))
            (overlay-put ov 'flick-repl-result t)
            (overlay-put ov 'flick-repl-display display)
            (overlay-put ov 'after-string
                         (propertize (format " => %s" display)
                                     'face 'flick-repl-inline-result-face))
            ov))))))

(defun flick-repl--clear-diagnostic-overlays (buf)
  "Remove all Flick REPL diagnostic overlays from BUF."
  (when (buffer-live-p buf)
    (with-current-buffer buf
      (remove-overlays (point-min) (point-max) 'flick-repl-diagnostic t))))

(defun flick-repl--clear-diagnostics-in-lines (buf start-line end-line)
  "Remove diagnostic overlays overlapping 0-based START-LINE..END-LINE in BUF."
  (when (buffer-live-p buf)
    (with-current-buffer buf
      (let* ((reg-start (flick-repl--pos-from-lsp start-line 0))
             (reg-end (save-excursion
                        (goto-char (point-min))
                        (forward-line (max 0 end-line))
                        (min (point-max) (1+ (line-end-position))))))
        (remove-overlays reg-start reg-end 'flick-repl-diagnostic t)))))

(defun flick-repl--apply-diagnostics (buf diags)
  "Create diagnostic overlays in BUF for vector/list DIAGS."
  (when (buffer-live-p buf)
    (with-current-buffer buf
      (let ((items (if (vectorp diags) (append diags nil) diags)))
        (dolist (diag items)
          (let* ((range (gethash "range" diag))
                 (start-obj (and (hash-table-p range) (gethash "start" range)))
                 (end-obj (and (hash-table-p range) (gethash "end" range)))
                 (start-line (if (hash-table-p start-obj)
                                 (or (gethash "line" start-obj) 0)
                               (max 0 (1- (or (gethash "line" diag) 1)))))
                 (start-char (if (hash-table-p start-obj)
                                 (or (gethash "character" start-obj) 0)
                               (max 0 (1- (or (gethash "column" diag) 1)))))
                 (end-line (if (hash-table-p end-obj)
                               (or (gethash "line" end-obj) start-line)
                             start-line))
                 (end-char (if (hash-table-p end-obj)
                               (or (gethash "character" end-obj) (1+ start-char))
                             (1+ start-char)))
                 (start-pos (flick-repl--pos-from-lsp start-line start-char))
                 (raw-end (flick-repl--pos-from-lsp end-line end-char))
                 (end-pos (if (> raw-end start-pos)
                              raw-end
                            (min (point-max) (1+ start-pos))))
                 (msg (or (gethash "message" diag) "REPL evaluation error"))
                 (code (gethash "code" diag))
                 (line-1based (or (gethash "line" diag) (1+ start-line)))
                 (ov (make-overlay start-pos end-pos buf t nil)))
            (overlay-put ov 'flick-repl-diagnostic t)
            (overlay-put ov 'flick-repl-message msg)
            (overlay-put ov 'flick-repl-code code)
            (overlay-put ov 'flick-repl-line line-1based)
            (overlay-put ov 'face 'flick-repl-error-face)
            (overlay-put ov 'help-echo (if code (format "[%s] %s" code msg) msg))))))))

(defun flick-repl--find-buffer-for-file (file)
  "Return the live buffer visiting FILE, or nil."
  (when (and (stringp file) (not (string-empty-p file)))
    (or (get-file-buffer file)
        (let ((true (condition-case nil (file-truename file) (error file))))
          (cl-find-if (lambda (b)
                        (when-let* ((bf (buffer-file-name b)))
                          (string= (condition-case nil (file-truename bf) (error bf)) true)))
                      (buffer-list))))))

(defun flick-repl--clear-project-overlays (root)
  "Clear inline result and diagnostic overlays for all buffers under ROOT."
  (dolist (buf (buffer-list))
    (when (buffer-live-p buf)
      (with-current-buffer buf
        (when (and (or (bound-and-true-p flick-repl-mode)
                       buffer-file-name)
                   (string= (flick-repl--project-root) root))
          (flick-repl--clear-result-overlays buf)
          (flick-repl--clear-diagnostic-overlays buf))))))

(provide 'flick-repl-overlays)
;;; flick-repl-overlays.el ends here
