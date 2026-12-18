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

(ert-deftest flick-repl-phrase-keeps-provide-body-with-head ()
  (dolist (comma '("" ","))
    (let* ((phrase (format "let go () = provide\n  a,\n  S ({ op = f })%s\n{ run () }" comma))
           (expected (list phrase "{ x = 1 }" "Layer.provide" "{ y = 2 }"))
           (phrases (flick-repl--extract-phrases (string-join expected "\n"))))
      (should (equal (mapcar (lambda (p) (plist-get p :text)) phrases) expected)))))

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

(defun flick-repl-test--start-mock-server (handler)
  "Start a localhost TCP JSON-RPC server invoking HANDLER on each request.
HANDLER receives `(CLIENT-PROC FRAME SEND-FN)' where SEND-FN writes one
JSON-RPC object frame back to CLIENT-PROC.
Returns `(SERVER-PROC . PORT)'."
  (let* ((rx-table (make-hash-table :test 'eq))
         (send-fn (lambda (client obj)
                    (when (process-live-p client)
                      (process-send-string client (flick-repl--encode-frame obj)))))
         (server
          (make-network-process
           :name "flick-mock-rpc"
           :server t
           :host "127.0.0.1"
           :service 0
           :coding 'binary
           :noquery t
           :filter (lambda (client chunk)
                     (let* ((prev (or (gethash client rx-table)
                                      (encode-coding-string "" 'binary)))
                            (parsed (flick-repl--parse-frames (concat prev chunk))))
                       (puthash client (cdr parsed) rx-table)
                       (dolist (frame (car parsed))
                         (funcall handler client frame send-fn))))
           :sentinel (lambda (client _event)
                       (unless (process-live-p client)
                         (remhash client rx-table)))))
         (port (cadr (process-contact server))))
    (cons server port)))

(defun flick-repl-test--write-tcp-discovery (root port &optional token)
  "Write a TCP discovery JSON file for ROOT pointing at 127.0.0.1:PORT."
  (let* ((disc-path (flick-repl--discovery-path root))
         (obj (if token
                  (flick-repl--json-object
                   "protocol" "flick-repl/0.1"
                   "transport" "tcp"
                   "addr" (format "127.0.0.1:%d" port)
                   "token" token)
                (flick-repl--json-object
                 "protocol" "flick-repl/0.1"
                 "transport" "tcp"
                 "addr" (format "127.0.0.1:%d" port)))))
    (make-directory (file-name-directory disc-path) t)
    (with-temp-file disc-path
      (insert (json-serialize obj)))))

(defun flick-repl-test--comint-send (buf text)
  "Type TEXT at the end of comint BUF and invoke `comint-send-input'."
  (with-current-buffer buf
    (goto-char (point-max))
    (insert text)
    (comint-send-input)))

(defun flick-repl-test--ends-with-prompt-p (buf)
  "Return non-nil when BUF ends with a single `flick> ' prompt."
  (with-current-buffer buf
    (let ((s (buffer-substring-no-properties (point-min) (point-max))))
      (and (string-suffix-p "flick> " s)
           (not (string-suffix-p "flick> flick> " s))
           (not (string-suffix-p "flick> \nflick> " s))))))

(ert-deftest flick-repl-comint-colon-commands-and-prompt-reemission ()
  "Comint colon commands route to inspect/describe/lifecycle RPCs and re-emit `flick> '."
  (let* ((tmp-dir (make-temp-file "flick-emacs-comint-" t))
         (cache-dir (expand-file-name "cache" tmp-dir))
         (proj-dir (expand-file-name "demo" tmp-dir))
         (process-environment (cons (concat "XDG_CACHE_HOME=" cache-dir)
                                    process-environment))
         (requests nil)
         (fail-ls nil)
         (server-pair nil)
         (session nil)
         (repl-buf nil))
    (unwind-protect
        (progn
          (make-directory proj-dir t)
          (with-temp-file (expand-file-name "flick.toml" proj-dir)
            (insert "[project]\nname = \"demo\"\n"))
          (let ((root (flick-repl--canonical-dir proj-dir)))
            (setq server-pair
                  (flick-repl-test--start-mock-server
                   (lambda (client frame send)
                     (let ((id (gethash "id" frame))
                           (method (gethash "method" frame))
                           (params (gethash "params" frame)))
                       (push (cons method params) requests)
                       (pcase method
                         ("describe"
                          (funcall
                           send client
                           (flick-repl--json-object
                            "jsonrpc" "2.0"
                            "id" id
                            "result" (flick-repl--json-object
                                      "protocol" "flick-repl/0.1"
                                      "backend" "vm"
                                      "backends" "* vm  live  0.3.0\n  js  replay  0.3.0"))))
                         ("eval"
                          (let ((text (gethash "text" params)))
                            (funcall send client
                                     (flick-repl--json-object
                                      "jsonrpc" "2.0" "method" "state"
                                      "params" (flick-repl--json-object "status" "busy" "backend" "vm")))
                            (if (string-match-p "bad" text)
                                (progn
                                  (funcall send client
                                           (flick-repl--json-object
                                            "jsonrpc" "2.0" "method" "diagnostics"
                                            "params" (flick-repl--json-object
                                                      "diagnostics"
                                                      (vector (flick-repl--json-object
                                                               "line" 1 "column" 5
                                                               "message" "type mismatch")))))
                                  (funcall send client
                                           (flick-repl--json-object
                                            "jsonrpc" "2.0" "method" "state"
                                            "params" (flick-repl--json-object "status" "idle" "backend" "vm")))
                                  (funcall send client
                                           (flick-repl--json-object
                                            "jsonrpc" "2.0" "id" id
                                            "result" (flick-repl--json-object "ok" :false))))
                              (funcall send client
                                       (flick-repl--json-object
                                        "jsonrpc" "2.0" "method" "result"
                                        "params" (flick-repl--json-object "display" "3 : Int")))
                              (funcall send client
                                       (flick-repl--json-object
                                        "jsonrpc" "2.0" "method" "state"
                                        "params" (flick-repl--json-object "status" "idle" "backend" "vm")))
                              (funcall send client
                                       (flick-repl--json-object
                                        "jsonrpc" "2.0" "id" id
                                        "result" (flick-repl--json-object "ok" t "display" "3 : Int"))))))
                         ("inspect"
                          (let ((kind (gethash "kind" params))
                                (target (or (gethash "target" params) ""))
                                (all-p (eq (gethash "all" params) t)))
                            (if (and fail-ls (string= kind ":ls"))
                                (funcall send client
                                         (flick-repl--json-object
                                          "jsonrpc" "2.0" "id" id
                                          "error" (flick-repl--json-object
                                                   "code" -32602
                                                   "message" "unknown inspect kind `:ls`")))
                              (funcall send client
                                       (flick-repl--json-object
                                        "jsonrpc" "2.0" "id" id
                                        "result" (flick-repl--json-object
                                                  "ok" t
                                                  "output" (format "INSPECT[%s:%s%s]"
                                                                   kind target
                                                                   (if all-p ":all" ""))
                                                  "stdout" ""))))))
                         ("setBackend"
                          (let ((target (gethash "backend" params)))
                            (if (string= target "bogus")
                                (funcall send client
                                         (flick-repl--json-object
                                          "jsonrpc" "2.0" "id" id
                                          "result" (flick-repl--json-object
                                                    "ok" :false
                                                    "backend" "vm"
                                                    "error" "unknown backend `bogus`")))
                              (funcall send client
                                       (flick-repl--json-object
                                        "jsonrpc" "2.0" "method" "state"
                                        "params" (flick-repl--json-object
                                                  "status" "restarted"
                                                  "backend" target
                                                  "summary" "switched backend")))
                              (funcall send client
                                       (flick-repl--json-object
                                        "jsonrpc" "2.0" "id" id
                                        "result" (flick-repl--json-object
                                                  "ok" t "backend" target))))))
                         ("restart"
                          (funcall send client
                                   (flick-repl--json-object
                                    "jsonrpc" "2.0" "method" "state"
                                    "params" (flick-repl--json-object
                                              "status" "restarted"
                                              "backend" "vm"
                                              "summary" "session reset")))
                          (funcall send client
                                   (flick-repl--json-object
                                    "jsonrpc" "2.0" "id" id
                                    "result" (flick-repl--json-object
                                              "ok" t "backend" "vm"))))
                         ("interrupt"
                          (funcall send client
                                   (flick-repl--json-object
                                    "jsonrpc" "2.0" "id" id
                                    "result" (flick-repl--json-object "interrupted" t)))))))))
            (flick-repl-test--write-tcp-discovery root (cdr server-pair))
            (setq session (flick-repl--ensure-session proj-dir))
            (setq repl-buf (flick-repl-session-buffer session))
            (flick-repl-test--wait-until (lambda () (flick-repl-session-ready session)) 5.0)
            (should (flick-repl-test--ends-with-prompt-p repl-buf))

            ;; 1. Eval expression -> result followed by re-emitted `flick> ' prompt.
            (flick-repl-test--comint-send repl-buf "1 + 2")
            (flick-repl-test--wait-until
             (lambda ()
               (with-current-buffer repl-buf
                 (string-match-p "=> 3 : Int\nflick> \\'" (buffer-string))))
             5.0)
            (should (flick-repl-test--ends-with-prompt-p repl-buf))

            ;; 2. Eval error -> diagnostic followed by re-emitted `flick> ' prompt.
            (flick-repl-test--comint-send repl-buf "1 + \"bad\"")
            (flick-repl-test--wait-until
             (lambda ()
               (with-current-buffer repl-buf
                 (string-match-p "1:5: type mismatch\nflick> \\'" (buffer-string))))
             5.0)
            (should (flick-repl-test--ends-with-prompt-p repl-buf))

            ;; 3. Inspect colon commands route to `inspect' (never `eval') and re-emit prompt.
            (dolist (case '(":t x" ":type x" ":k Int" ":kind Int"
                            ":i map" ":info map" ":b" ":browse List"
                            ":doc map" ":search a -> a" ":search --all a -> a"
                            ":ls" ":ls List" ":env"))
              (let ((before (length requests)))
                (flick-repl-test--comint-send repl-buf case)
                (flick-repl-test--wait-until
                 (lambda ()
                   (and (> (length requests) before)
                        (flick-repl-test--ends-with-prompt-p repl-buf)))
                 5.0)
                (let ((req (car requests)))
                  (should (equal (car req) "inspect")))))
            (with-current-buffer repl-buf
              (let ((text (buffer-substring-no-properties (point-min) (point-max))))
                (should (string-match-p "INSPECT\\[:t:x\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:type:x\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:k:Int\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:i:map\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:browse:List\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:doc:map\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:search:a -> a\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:search:a -> a:all\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:ls:\\]\nflick> " text))
                (should (string-match-p "INSPECT\\[:ls:List\\]\nflick> " text))))

            ;; 4. Unsupported inspect error (-32602) displays cleanly and re-emits prompt.
            (setq fail-ls t)
            (flick-repl-test--comint-send repl-buf ":ls")
            (flick-repl-test--wait-until
             (lambda ()
               (with-current-buffer repl-buf
                 (string-match-p "unknown inspect kind `:ls`\nflick> \\'" (buffer-string))))
             5.0)
            (setq fail-ls nil)

            ;; 5. Bare `:backend' queries `describe' and shows active backend + backends table.
            (let ((before (length requests)))
              (flick-repl-test--comint-send repl-buf ":backend")
              (flick-repl-test--wait-until
               (lambda ()
                 (and (> (length requests) before)
                      (with-current-buffer repl-buf
                        (string-match-p "\\* vm  live  0\\.3\\.0\n  js  replay  0\\.3\\.0\nflick> \\'"
                                        (buffer-string)))))
               5.0)
              (should (equal (caar requests) "describe")))

            ;; 6. `:backend <name>' routes to `setBackend' and shows errors on invalid names.
            (flick-repl-test--comint-send repl-buf ":backend bogus")
            (flick-repl-test--wait-until
             (lambda ()
               (with-current-buffer repl-buf
                 (string-match-p "unknown backend `bogus`\nflick> \\'" (buffer-string))))
             5.0)
            (should (equal (caar requests) "setBackend"))

            (flick-repl-test--comint-send repl-buf ":backend js")
            (flick-repl-test--wait-until
             (lambda ()
               (with-current-buffer repl-buf
                 (string-match-p "\\[js\\] restarted: switched backend\nflick> \\'" (buffer-string))))
             5.0)
            (should (equal (flick-repl-session-backend session) "js"))

            ;; 7. `:help' / `:h' / `:?' print help locally without RPC `eval' and re-emit prompt.
            (let ((before (length requests)))
              (dolist (hcmd '(":help" ":h" ":?"))
                (flick-repl-test--comint-send repl-buf hcmd)
                (should (flick-repl-test--ends-with-prompt-p repl-buf)))
              (should (= (length requests) before))
              (with-current-buffer repl-buf
                (should (string-match-p ":backend" (buffer-string)))))

            ;; 8. `:restart' and `:interrupt' work and re-emit prompt cleanly.
            (flick-repl-test--comint-send repl-buf ":restart")
            (flick-repl-test--wait-until
             (lambda ()
               (with-current-buffer repl-buf
                 (string-match-p "\\[vm\\] restarted: session reset\nflick> \\'" (buffer-string))))
             5.0)

            (let ((before (length requests)))
              (flick-repl-test--comint-send repl-buf ":interrupt")
              (flick-repl-test--wait-until
               (lambda ()
                 (and (> (length requests) before)
                      (flick-repl-test--ends-with-prompt-p repl-buf)))
               5.0)
              (should (equal (caar requests) "interrupt")))

            ;; 9. Duplicate `state: idle' notification does NOT emit a duplicate prompt.
            (flick-repl--handle-notification
             session "state" (flick-repl--json-object "status" "idle" "backend" "vm"))
            (should (flick-repl-test--ends-with-prompt-p repl-buf))

            ;; 10. `:quit' disconnects cleanly without sending `eval'.
            (let ((before (length requests)))
              (flick-repl-test--comint-send repl-buf ":quit")
              (flick-repl-test--wait-until
               (lambda () (not (process-live-p (flick-repl-session-process session))))
               5.0)
              (should (= (length requests) before)))

            ;; 11. Reconnect and verify `:q' alias also disconnects cleanly.
            (setq session (flick-repl--ensure-session proj-dir))
            (flick-repl-test--wait-until (lambda () (flick-repl-session-ready session)) 5.0)
            (let ((before (length requests)))
              (flick-repl-test--comint-send repl-buf ":q")
              (flick-repl-test--wait-until
               (lambda () (not (process-live-p (flick-repl-session-process session))))
               5.0)
              (should (= (length requests) before)))))
      (when session
        (flick-repl--shutdown-session session))
      (when (buffer-live-p repl-buf)
        (kill-buffer repl-buf))
      (when (and server-pair (process-live-p (car server-pair)))
        (delete-process (car server-pair)))
      (delete-directory tmp-dir t))))

(ert-deftest flick-repl-same-basename-projects-use-distinct-buffers ()
  "Opening distinct projects sharing a directory basename creates disambiguated buffers."
  (let* ((tmp-dir (make-temp-file "flick-emacs-samebase-" t))
         (cache-dir (expand-file-name "cache" tmp-dir))
         (dir-a (expand-file-name "a/app" tmp-dir))
         (dir-b (expand-file-name "b/app" tmp-dir))
         (dir-xb (expand-file-name "x/b/app" tmp-dir))
         (process-environment (cons (concat "XDG_CACHE_HOME=" cache-dir)
                                    process-environment))
         (servers nil)
         (sessions nil)
         (buffers nil))
    (unwind-protect
        (progn
          (dolist (dir (list dir-a dir-b dir-xb))
            (make-directory dir t)
            (with-temp-file (expand-file-name "flick.toml" dir)
              (insert "[project]\nname = \"app\"\n"))
            (let* ((root (flick-repl--canonical-dir dir))
                   (srv (flick-repl-test--start-mock-server
                         (lambda (client frame send)
                           (when (equal (gethash "method" frame) "describe")
                             (funcall send client
                                      (flick-repl--json-object
                                       "jsonrpc" "2.0"
                                       "id" (gethash "id" frame)
                                       "result" (flick-repl--json-object
                                                 "protocol" "flick-repl/0.1"
                                                 "backend" "vm"))))))))
              (push (car srv) servers)
              (flick-repl-test--write-tcp-discovery root (cdr srv))))
          (let* ((sess-a (flick-repl--ensure-session dir-a))
                 (buf-a (flick-repl-session-buffer sess-a))
                 (sess-b (flick-repl--ensure-session dir-b))
                 (buf-b (flick-repl-session-buffer sess-b))
                 (sess-xb (flick-repl--ensure-session dir-xb))
                 (buf-xb (flick-repl-session-buffer sess-xb)))
            (setq sessions (list sess-a sess-b sess-xb)
                  buffers (list buf-a buf-b buf-xb))
            (flick-repl-test--wait-until
             (lambda ()
               (and (flick-repl-session-ready sess-a)
                    (flick-repl-session-ready sess-b)
                    (flick-repl-session-ready sess-xb)))
             5.0)
            ;; All three projects have distinct live buffers and distinct buffer-local sessions.
            (should-not (eq buf-a buf-b))
            (should-not (eq buf-b buf-xb))
            (should-not (eq buf-a buf-xb))
            (should (equal (buffer-name buf-a) "*Flick: app*"))
            (should (equal (buffer-name buf-b) "*Flick: b/app*"))
            (should (equal (buffer-name buf-xb) "*Flick: x/b/app*"))
            (should (eq (buffer-local-value 'flick-repl--buffer-session buf-a) sess-a))
            (should (eq (buffer-local-value 'flick-repl--buffer-session buf-b) sess-b))
            (should (eq (buffer-local-value 'flick-repl--buffer-session buf-xb) sess-xb))

            ;; Re-opening dir-a while live returns its existing session and buffer.
            (let ((reopened (flick-repl--ensure-session dir-a)))
              (should (eq reopened sess-a))
              (should (eq (flick-repl-session-buffer reopened) buf-a)))

            ;; Shutting down dir-a and reconnecting reuses buf-a without touching buf-b.
            (flick-repl--shutdown-session sess-a)
            (let ((reconnected (flick-repl--ensure-session dir-a)))
              (push reconnected sessions)
              (flick-repl-test--wait-until (lambda () (flick-repl-session-ready reconnected)) 5.0)
              (should (eq (flick-repl-session-buffer reconnected) buf-a))
              (should (eq (buffer-local-value 'flick-repl--buffer-session buf-a) reconnected))
              (should (eq (buffer-local-value 'flick-repl--buffer-session buf-b) sess-b)))))
      (dolist (s sessions)
        (flick-repl--shutdown-session s))
      (dolist (b buffers)
        (when (buffer-live-p b)
          (kill-buffer b)))
      (dolist (srv servers)
        (when (process-live-p srv)
          (delete-process srv)))
      (delete-directory tmp-dir t))))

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
              (should (equal (gethash "display" res) "42 : Int")))

            ;; 6. Interactive comint commands route to inspect/describe/help/restart and re-emit `flick> '.
            (let ((repl-buf (flick-repl-session-buffer session)))
              (flick-repl-test--wait-until
               (lambda () (flick-repl-test--ends-with-prompt-p repl-buf))
               5.0)
              (dolist (check '(("double 21" . "=> 42 : Int\nflick> \\'")
                               (":t double" . "Int -> Int\nflick> \\'")
                               (":k Int" . "Type\nflick> \\'")
                               (":i double" . "double.*Int -> Int\\(?:.\\|\n\\)*\nflick> \\'")
                               (":doc double" . "double.*Int -> Int\\(?:.\\|\n\\)*\nflick> \\'")
                               (":browse" . "double\\(?:.\\|\n\\)*\nflick> \\'")
                               (":search Int -> Int" . "double\\(?:.\\|\n\\)*\nflick> \\'")
                               (":backend" . "backend: vm\\(?:.\\|\n\\)*\\* vm\\(?:.\\|\n\\)*\nflick> \\'")
                               (":help" . "Flick REPL commands:\\(?:.\\|\n\\)*\nflick> \\'")
                               (":restart" . "\\[vm\\] restarted\\(?:.\\|\n\\)*\nflick> \\'")))
                (let ((cmd (car check))
                      (pattern (cdr check)))
                  (flick-repl-test--comint-send repl-buf cmd)
                  (flick-repl-test--wait-until
                   (lambda ()
                     (with-current-buffer repl-buf
                       (string-match-p pattern
                                       (buffer-substring-no-properties (point-min) (point-max)))))
                   20.0)
                  (should (flick-repl-test--ends-with-prompt-p repl-buf))))
              (with-current-buffer repl-buf
                (should-not (string-match-p
                             "expected an expression, found ':'"
                             (buffer-substring-no-properties (point-min) (point-max)))))
              ;; `:quit' cleanly closes the live stdio REPL process.
              (flick-repl-test--comint-send repl-buf ":quit")
              (flick-repl-test--wait-until
               (lambda () (not (process-live-p (flick-repl-session-process session))))
               10.0))))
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
