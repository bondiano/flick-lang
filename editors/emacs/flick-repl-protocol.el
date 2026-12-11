;;; flick-repl-protocol.el --- Framing and endpoint discovery for Flick REPL  -*- lexical-binding: t; -*-

;; Author: Flick contributors
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages, processes, tools
;; URL: https://github.com/bondiano/flick-lang

;;; Commentary:

;; Content-Length JSON-RPC framing, project-root endpoint discovery, and
;; UTF-16 position helpers shared across the Flick Emacs REPL client.

;;; Code:

(require 'json)
(require 'project)
(require 'subr-x)

(defgroup flick-repl nil
  "Project REPL integration for Flick."
  :group 'languages
  :prefix "flick-repl-")

;;;; JSON-RPC Content-Length framing

(defun flick-repl--json-object (&rest pairs)
  "Construct a string-keyed hash-table JSON object from alternating PAIRS."
  (let ((ht (make-hash-table :test 'equal)))
    (while pairs
      (let ((k (car pairs))
            (v (cadr pairs)))
        (puthash k v ht)
        (setq pairs (cddr pairs))))
    ht))

(defun flick-repl--encode-frame (object)
  "Encode OBJECT as a unibyte `Content-Length' JSON-RPC frame."
  (let* ((json-str (json-serialize object :null-object nil :false-object :false))
         (body (encode-coding-string json-str 'utf-8))
         (header (encode-coding-string
                  (format "Content-Length: %d\r\n\r\n" (length body))
                  'ascii)))
    (concat header body)))

(defun flick-repl--find-header-sep (buf)
  "Return `(INDEX . SEP-LEN)' for the first header separator in unibyte BUF."
  (let ((crlf (string-match "\r\n\r\n" buf))
        (lf (string-match "\n\n" buf)))
    (cond
     ((and crlf (or (null lf) (< crlf lf))) (cons crlf 4))
     (lf (cons lf 2))
     (t nil))))

(defun flick-repl--parse-frames (buf)
  "Parse all complete JSON-RPC frames from unibyte BUF.
Return `(FRAMES . REMAINDER)' where REMAINDER is unibyte."
  (let ((frames nil)
        (done nil))
    (while (not done)
      (let ((sep (flick-repl--find-header-sep buf)))
        (if (null sep)
            (setq done t)
          (let* ((sep-idx (car sep))
                 (sep-len (cdr sep))
                 (header (substring buf 0 sep-idx))
                 (case-fold-search t))
            (if (not (string-match "content-length:[ \t]*\\([0-9]+\\)" header))
                (error "Missing Content-Length header in Flick REPL frame: %s" header)
              (let* ((content-len (string-to-number (match-string 1 header)))
                     (body-start (+ sep-idx sep-len))
                     (body-end (+ body-start content-len)))
                (if (< (length buf) body-end)
                    (setq done t)
                  (let* ((raw-body (substring buf body-start body-end))
                         (decoded (decode-coding-string raw-body 'utf-8))
                         (parsed (json-parse-string decoded
                                                    :object-type 'hash-table
                                                    :null-object nil
                                                    :false-object :false)))
                    (push parsed frames)
                    (setq buf (substring buf body-end))))))))))
    (cons (nreverse frames) buf)))

;;;; Project root and endpoint discovery

(defun flick-repl--canonical-dir (dir)
  "Return canonical path for DIR without a trailing slash."
  (let* ((expanded (expand-file-name dir))
         (dir-only (if (and (file-exists-p expanded) (not (file-directory-p expanded)))
                       (file-name-directory expanded)
                     expanded))
         (resolved (condition-case nil
                       (file-truename dir-only)
                     (error dir-only))))
    (directory-file-name resolved)))

(defun flick-repl--project-root (&optional dir)
  "Resolve the canonical Flick project root for DIR or the current buffer."
  (let* ((start (or dir
                    (and buffer-file-name (file-name-directory buffer-file-name))
                    default-directory))
         (manifest-dir (and start (locate-dominating-file start "flick.toml"))))
    (cond
     (manifest-dir (flick-repl--canonical-dir manifest-dir))
     ((when-let* ((proj (and start (project-current nil start))))
        (flick-repl--canonical-dir (project-root proj))))
     (t (flick-repl--canonical-dir (or start default-directory))))))

(defun flick-repl--endpoint-dir ()
  "Return the per-user Flick REPL endpoint directory matching `flick-core'."
  (let ((xdg (getenv "XDG_CACHE_HOME"))
        (local-app (getenv "LOCALAPPDATA"))
        (home (getenv "HOME")))
    (expand-file-name
     "repl"
     (cond
      ((and xdg (not (string-empty-p xdg)))
       (expand-file-name "flick" xdg))
      ((and local-app (not (string-empty-p local-app)))
       (expand-file-name "flick" local-app))
      ((and home (not (string-empty-p home)))
       (expand-file-name ".cache/flick" home))
      (t
       (expand-file-name "flick" temporary-file-directory))))))

(defun flick-repl--project-key (canonical-root)
  "Return the 16-hex-character project key for CANONICAL-ROOT."
  (substring (secure-hash 'sha256 (encode-coding-string canonical-root 'utf-8)) 0 16))

(defun flick-repl--socket-path (canonical-root)
  "Return the default Unix domain socket path for CANONICAL-ROOT."
  (expand-file-name
   (format "session-%s.sock" (flick-repl--project-key canonical-root))
   (flick-repl--endpoint-dir)))

(defun flick-repl--discovery-path (canonical-root)
  "Return the default TCP discovery file path for CANONICAL-ROOT."
  (expand-file-name
   (format "session-%s.json" (flick-repl--project-key canonical-root))
   (flick-repl--endpoint-dir)))

(defun flick-repl--parse-tcp-addr (addr)
  "Parse `HOST:PORT' string ADDR into `(HOST . PORT-INT)'."
  (if (string-match "\\`\\[?\\([^]]+\\)\\]?:\\([0-9]+\\)\\'" (string-trim addr))
      (cons (match-string 1 addr) (string-to-number (match-string 2 addr)))
    (error "Invalid Flick REPL TCP address: %s" addr)))

;;;; UTF-16 position helpers

(defun flick-repl--utf16-len (str)
  "Return the number of UTF-16 code units in STR."
  (let ((units 0))
    (dotimes (i (length str))
      (setq units (+ units (if (> (aref str i) #xFFFF) 2 1))))
    units))

(defun flick-repl--utf16-pos-at (pos)
  "Return a JSON object `{line, character}' (0-based UTF-16) for POS."
  (save-excursion
    (goto-char pos)
    (let* ((line (1- (line-number-at-pos pos t)))
           (bol (line-beginning-position))
           (prefix (buffer-substring-no-properties bol pos)))
      (flick-repl--json-object
       "line" line
       "character" (flick-repl--utf16-len prefix)))))

(defun flick-repl--pos-from-lsp (line character)
  "Return buffer position for 0-based LINE and UTF-16 CHARACTER."
  (save-excursion
    (goto-char (point-min))
    (forward-line (max 0 line))
    (let ((units 0)
          (eol (line-end-position)))
      (while (and (< (point) eol) (< units character))
        (setq units (+ units (if (> (char-after) #xFFFF) 2 1)))
        (forward-char 1))
      (point))))

(provide 'flick-repl-protocol)
;;; flick-repl-protocol.el ends here
