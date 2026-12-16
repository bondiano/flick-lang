;;; flick-repl-test.el --- ERT tests for flick-repl.el  -*- lexical-binding: t; -*-

;;; Commentary:

;; Unit and real-binary ERT tests for `flick-repl.el' (`#1024`).

;;; Code:

(require 'cl-lib)
(require 'ert)
(require 'flick-repl)

(ert-deftest flick-repl-framing-roundtrip-and-split-utf8 ()
  "Content-Length framing handles multi-frame chunks and split UTF-8 bytes."
  (let* ((m1 (flick-repl--json-object
              "jsonrpc" "2.0"
              "id" 1
              "result" (flick-repl--json-object "display" "\"π𝄞 привет\" : String")))
         (m2 (flick-repl--json-object
              "jsonrpc" "2.0"
              "method" "state"
              "params" (flick-repl--json-object "status" "idle" "backend" "vm")))
         (wire (concat (flick-repl--encode-frame m1)
                       (flick-repl--encode-frame m2)))
         (buf (encode-coding-string "" 'binary))
         (received nil))
    ;; Feed 1 byte at a time across headers and multi-byte UTF-8 characters.
    (dotimes (i (length wire))
      (setq buf (concat buf (substring wire i (1+ i))))
      (let ((res (flick-repl--parse-frames buf)))
        (setq received (append received (car res))
              buf (cdr res))))
    (should (string-empty-p buf))
    (should (= (length received) 2))
    (should (equal (gethash "display" (gethash "result" (nth 0 received)))
                   "\"π𝄞 привет\" : String"))
    (should (equal (gethash "method" (nth 1 received)) "state"))
    (should (equal (gethash "backend" (gethash "params" (nth 1 received))) "vm"))))

(ert-deftest flick-repl-keymap-matches-specification ()
  "Verify every required `flick-repl-mode' keybinding."
  (should (eq (lookup-key flick-repl-mode-map (kbd "C-c C-z")) #'flick-repl-switch-to-repl))
  (should (eq (lookup-key flick-repl-mode-map (kbd "C-c C-e")) #'flick-repl-send-phrase))
  (should (eq (lookup-key flick-repl-mode-map (kbd "C-c C-r")) #'flick-repl-send-region))
  (should (eq (lookup-key flick-repl-mode-map (kbd "C-c C-b")) #'flick-repl-send-buffer))
  (should (eq (lookup-key flick-repl-mode-map (kbd "C-c C-c")) #'flick-repl-interrupt))
  (should (eq (lookup-key flick-repl-mode-map (kbd "C-c C-k")) #'flick-repl-restart))
  (should (eq (lookup-key flick-repl-mode-map (kbd "C-c C-n")) #'flick-repl-send-phrase-and-next)))

(ert-deftest flick-repl-phrase-at-point-extracts-declarations-and-expressions ()
  "Phrase extractor groups docs/attrs/signatures, skips module headers, and computes next-pos."
  (let ((src (string-join
              '("module App.Demo exposing ("
                "  double"
                ")"
                ""
                "// standalone comment"
                "/// Doubles x."
                "@inline"
                "double : Int -> Int"
                "let double x ="
                "  let inner = x + x"
                ""
                "  inner"
                ""
                "double 21"
                "1 + \"bad\""
                "module L = List")
              "\n")))
    (with-temp-buffer
      (insert src)
      ;; Inside module header -> nil.
      (goto-char (point-min))
      (should-not (flick-repl-phrase-at-point))
      ;; On doc comment line (line 6, 0-based 5) -> full grouped declaration + next-pos at `double 21'.
      (goto-char (point-min))
      (forward-line 5)
      (let ((p1 (flick-repl-phrase-at-point)))
        (should p1)
        (should (= (plist-get p1 :start-line) 5))
        (should (= (plist-get p1 :end-line) 11))
        (should (string-prefix-p "/// Doubles x.\n@inline\ndouble : Int -> Int" (plist-get p1 :text)))
        (should (string-suffix-p "  inner" (plist-get p1 :text)))
        ;; Next phrase starts at `double 21'.
        (goto-char (plist-get p1 :next-pos))
        (should (looking-at-p "double 21")))
      ;; Blank line inside indented body (0-based line 10) still finds the enclosing `let'.
      (goto-char (point-min))
      (forward-line 10)
      (should (= (plist-get (flick-repl-phrase-at-point) :start-line) 5))
      ;; Bare expression `double 21' (0-based line 13).
      (goto-char (point-min))
      (forward-line 13)
      (let ((p2 (flick-repl-phrase-at-point)))
        (should (equal (plist-get p2 :text) "double 21"))
        (goto-char (plist-get p2 :next-pos))
        (should (looking-at-p "1 \\+ \"bad\"")))
      ;; `module L = List' is preserved.
      (goto-char (point-min))
      (forward-line 15)
      (should (equal (plist-get (flick-repl-phrase-at-point) :text) "module L = List")))))

(ert-deftest flick-repl-mode-line-and-overlays-lifecycle ()
  "Mode-line reflects backend/busy state, and overlays map UTF-16 positions and clear on edit."
  (let* ((tmp-dir (make-temp-file "flick-emacs-unit-" t))
         (manifest (expand-file-name "flick.toml" tmp-dir))
         (main-fl (expand-file-name "Main.fl" tmp-dir))
         (root (flick-repl--canonical-dir tmp-dir)))
    (unwind-protect
        (progn
          (with-temp-file manifest
            (insert "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n"))
          (with-temp-file main-fl
            (insert "let π = \"𝄞\"\n1 + \"bad\"\n"))
          (let ((buf (find-file-noselect main-fl)))
            (unwind-protect
                (with-current-buffer buf
                  (flick-repl-mode 1)
                  ;; Disconnected lighter.
                  (should (equal (flick-repl--mode-line-lighter) " Flick"))
                  ;; Attach a mock live session via a dummy process to verify lighter states.
                  (let* ((dummy-proc (start-process "flick-dummy" nil "sleep" "30"))
                         (session (flick-repl--make-session
                                   :root root
                                   :buffer (current-buffer)
                                   :process dummy-proc
                                   :backend "vm"
                                   :busy nil)))
                    (unwind-protect
                        (progn
                          (puthash root session flick-repl--sessions)
                          (should (equal (flick-repl--mode-line-lighter) " Flick[vm]"))
                          (setf (flick-repl-session-busy session) t)
                          (should (equal (flick-repl--mode-line-lighter) " Flick[vm:busy]"))
                          (setf (flick-repl-session-backend session) "js"
                                (flick-repl-session-busy session) nil)
                          (should (equal (flick-repl--mode-line-lighter) " Flick[js]")))
                      (remhash root flick-repl--sessions)
                      (when (process-live-p dummy-proc)
                        (delete-process dummy-proc))))
                  ;; Inline result overlay & clear on edit.
                  (flick-repl--set-result-overlay buf 0 "\"𝄞\" : String")
                  (let ((ovs (cl-remove-if-not (lambda (o) (overlay-get o 'flick-repl-result))
                                               (overlays-in (point-min) (point-max)))))
                    (should (= (length ovs) 1))
                    (should (string-match-p "=> \"𝄞\" : String" (overlay-get (car ovs) 'after-string))))
                  (goto-char (point-max))
                  (insert "\n")
                  (should-not (cl-remove-if-not (lambda (o) (overlay-get o 'flick-repl-result))
                                                (overlays-in (point-min) (point-max))))
                  ;; Diagnostic overlay with UTF-16 position on line 1 (0-based) and line 0 after `𝄞'.
                  (let ((diag (flick-repl--json-object
                               "code" "FLICK-T001"
                               "severity" "error"
                               "message" "expected Int, found String"
                               "line" 2
                               "column" 5
                               "range" (flick-repl--json-object
                                        "start" (flick-repl--json-object "line" 1 "character" 4)
                                        "end" (flick-repl--json-object "line" 1 "character" 9)))))
                    (flick-repl--apply-diagnostics buf (list diag))
                    (let ((dovs (cl-remove-if-not (lambda (o) (overlay-get o 'flick-repl-diagnostic))
                                                  (overlays-in (point-min) (point-max)))))
                      (should (= (length dovs) 1))
                      (should (= (line-number-at-pos (overlay-start (car dovs))) 2))
                      (should (equal (buffer-substring-no-properties
                                      (overlay-start (car dovs))
                                      (overlay-end (car dovs)))
                                     "\"bad\"")))
                    ;; Clearing diagnostics for line 1 removes it.
                    (flick-repl--clear-diagnostics-in-lines buf 1 1)
                    (should-not (cl-remove-if-not (lambda (o) (overlay-get o 'flick-repl-diagnostic))
                                                  (overlays-in (point-min) (point-max)))))
                  ;; Verify UTF-16 surrogate pair column mapping on line 0 (`let π = "𝄞"`).
                  (let ((pos-after-clef (flick-repl--pos-from-lsp 0 11)))
                    (should (equal (char-after pos-after-clef) ?\"))))
              (set-buffer-modified-p nil)
              (kill-buffer buf))))
      (delete-directory tmp-dir t))))

(defun flick-repl-test--wait-until (pred &optional timeout-secs)
  "Pump process output until PRED returns non-nil or TIMEOUT-SECS elapse."
  (let ((deadline (+ (float-time) (or timeout-secs 60.0))))
    (while (and (not (funcall pred)) (< (float-time) deadline))
      (accept-process-output nil 0.05))
    (should (funcall pred))))

(ert-deftest flick-repl-integration-with-flick-bin ()
  "Real FLICK_BIN integration: let + expr, type error line, loop () + interrupt, restart."
  (skip-unless (and (getenv "FLICK_BIN") (not (string-empty-p (getenv "FLICK_BIN")))))
  (let* ((tmp-dir (make-temp-file "flick-emacs-e2e-" t))
         (src-dir (expand-file-name "src/App" tmp-dir))
         (manifest (expand-file-name "flick.toml" tmp-dir))
         (main-fl (expand-file-name "Main.fl" src-dir))
         (flick-repl-program (getenv "FLICK_BIN"))
         (session nil)
         (src-buf nil))
    (unwind-protect
        (progn
          (make-directory src-dir t)
          (with-temp-file manifest
            (insert "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n"))
          ;; 1-based lines:
          ;; 1: module App.Main exposing (..)
          ;; 2: (blank)
          ;; 3: double : Int -> Int
          ;; 4: let double x = x + x
          ;; 5: (blank)
          ;; 6: double 21
          ;; 7: 1 + "oops"
          ;; 8: loop : Unit -> Unit
          ;; 9: let rec loop () = loop ()
          ;; 10: loop ()
          (with-temp-file main-fl
            (insert (string-join
                     '("module App.Main exposing (..)"
                       ""
                       "double : Int -> Int"
                       "let double x = x + x"
                       ""
                       "double 21"
                       "1 + \"oops\""
                       "loop : Unit -> Unit"
                       "let rec loop () = loop ()"
                       "loop ()"
                       "")
                     "\n")))
          (setq src-buf (find-file-noselect main-fl))
          (with-current-buffer src-buf
            (flick-repl-mode 1)
            (setq session (flick-repl--ensure-session))
            (flick-repl-test--wait-until (lambda () (flick-repl-session-ready session)) 60.0)
            (should (equal (flick-repl--mode-line-lighter) " Flick[vm]"))
            (should (string-prefix-p "*Flick: " (buffer-name (flick-repl-session-buffer session))))

            ;; 1. Send top-level `let double` and advance to next phrase (`double 21`).
            (goto-char (point-min))
            (forward-line 3)
            (let ((done nil) (res nil))
              (flick-repl-send-phrase-and-next (lambda (r _e) (setq res r done t)))
              (flick-repl-test--wait-until (lambda () done) 20.0)
              (should (eq (gethash "ok" res) t)))
            (should (looking-at-p "double 21"))

            ;; 2. Send `double 21` -> value + type inline overlay and in REPL buffer.
            (let ((done nil) (res nil))
              (flick-repl-send-phrase (lambda (r _e) (setq res r done t)))
              (flick-repl-test--wait-until (lambda () done) 20.0)
              (should (eq (gethash "ok" res) t))
              (should (equal (gethash "display" res) "42 : Int")))
            (let ((ovs (cl-remove-if-not (lambda (o) (overlay-get o 'flick-repl-result))
                                         (overlays-in (point-min) (point-max)))))
              (should (= (length ovs) 1))
              (should (string-match-p "=> 42 : Int" (overlay-get (car ovs) 'after-string))))
            (with-current-buffer (flick-repl-session-buffer session)
              (should (string-match-p "42 : Int" (buffer-string))))

            ;; 3. Send type error on line 7 (0-based line 6) -> diagnostic overlay at exact line 7.
            (goto-char (point-min))
            (forward-line 6)
            (let ((done nil) (res nil))
              (flick-repl-send-phrase (lambda (r _e) (setq res r done t)))
              (flick-repl-test--wait-until (lambda () done) 20.0)
              (should (eq (gethash "ok" res) :false)))
            (let ((dovs (cl-remove-if-not (lambda (o) (overlay-get o 'flick-repl-diagnostic))
                                          (overlays-in (point-min) (point-max)))))
              (should (>= (length dovs) 1))
              (should (= (line-number-at-pos (overlay-start (car dovs))) 7)))

            ;; 4. Define `loop ()`, start `loop ()`, observe busy lighter, and interrupt cleanly.
            (goto-char (point-min))
            (forward-line 8)
            (let ((done nil) (res nil))
              (flick-repl-send-phrase (lambda (r _e) (setq res r done t)))
              (flick-repl-test--wait-until (lambda () done) 20.0)
              (should (eq (gethash "ok" res) t)))

            (goto-char (point-min))
            (forward-line 9)
            (let ((loop-done nil) (loop-res nil))
              (flick-repl-send-phrase (lambda (r _e) (setq loop-res r loop-done t)))
              (flick-repl-test--wait-until
               (lambda () (equal (flick-repl--mode-line-lighter) " Flick[vm:busy]"))
               10.0)
              (sleep-for 0.05)
              (flick-repl-interrupt)
              (flick-repl-test--wait-until (lambda () loop-done) 20.0)
              (should (eq (gethash "ok" loop-res) :false))
              (should (eq (gethash "interrupted" loop-res) t))
              (should (equal (flick-repl--mode-line-lighter) " Flick[vm]")))

            ;; 5. Restart clears overlays and restores `double` declaration.
            (let ((done nil) (res nil))
              (flick-repl-restart (lambda (r _e) (setq res r done t)))
              (flick-repl-test--wait-until (lambda () done) 20.0)
              (should (eq (gethash "ok" res) t)))
            (should-not (cl-remove-if-not (lambda (o) (overlay-get o 'flick-repl-diagnostic))
                                          (overlays-in (point-min) (point-max))))
            (should-not (cl-remove-if-not (lambda (o) (overlay-get o 'flick-repl-result))
                                          (overlays-in (point-min) (point-max))))
            (goto-char (point-min))
            (forward-line 5)
            (let ((done nil) (res nil))
              (flick-repl-send-phrase (lambda (r _e) (setq res r done t)))
              (flick-repl-test--wait-until (lambda () done) 20.0)
              (should (eq (gethash "ok" res) t))
              (should (equal (gethash "display" res) "42 : Int")))))
      (when session
        (let ((repl-buf (flick-repl-session-buffer session)))
          (flick-repl--shutdown-session session)
          (when (buffer-live-p repl-buf)
            (kill-buffer repl-buf))))
      (when (buffer-live-p src-buf)
        (with-current-buffer src-buf (set-buffer-modified-p nil))
        (kill-buffer src-buf))
      (delete-directory tmp-dir t))))

(provide 'flick-repl-test)
;;; flick-repl-test.el ends here
