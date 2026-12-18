;;; flick-repl-phrase.el --- Layout-aware Flick phrase extractor  -*- lexical-binding: t; -*-

;; Author: Flick contributors
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages, processes, tools
;; URL: https://github.com/bondiano/flick-lang

;;; Commentary:

;; Top-level phrase extraction for Flick buffers using bracket depth and
;; column-0 layout rules, grouping `///' doc comments, `@attributes', and
;; `name : Type' signatures with their following `let'/`foreign' declarations
;; while skipping `module ... exposing' headers.

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'flick-repl-protocol)
(require 'flick-repl-lex)

(declare-function treesit-ready-p "treesit" (language &optional quiet))
(declare-function treesit-node-at "treesit" (pos &optional parser-or-lang named))

(defconst flick-repl--continuation-start-words
  '("|" "else" "then" "catch" "deriving" "where" "in")
  "Column-0 tokens that continue the preceding top-level Flick phrase.")

(defconst flick-repl--continuation-end-tokens
  '("=" "->" "=>" "with" "then" "else" "do" "in"
    "|>" "<|" "++" "+" "-" "*" "/" "&&" "||")
  "Trailing tokens indicating the phrase continues on the following line.")

(defconst flick-repl--non-signature-heads
  '("module" "import" "let" "type" "opaque" "class" "instance" "service"
    "error" "foreign" "if" "then" "else" "match" "with" "try" "catch"
    "fun" "for" "do" "in" "task" "await" "lazy" "scope" "provide"
    "ignore" "todo" "echo" "assert" "true" "false" "not" "none"
    "where" "deriving" "forall")
  "Keywords that cannot start a `name : Type' signature.")

(cl-defstruct (flick-repl--line-info
               (:constructor flick-repl--make-line-info))
  start
  end
  (depth-at-start 0)
  (continued-token nil)
  (starts-provide-body nil)
  (indent nil)
  (role 'blank)
  (first-code nil)
  (second-code nil)
  (last-code nil)
  (is-signature nil)
  (private-module nil)
  (top-eq nil)
  (top-exposing nil))

(defun flick-repl--analyze-lines (source)
  "Analyze lines of SOURCE into a vector of `flick-repl--line-info'."
  (let* ((lines (flick-repl--compute-lines source))
         (num-lines (length lines))
         (infos (make-vector num-lines nil))
         (depth-recorded (make-vector num-lines nil))
         (sig-tokens (make-vector num-lines nil))
         (first-non-ws (make-vector num-lines nil))
         (tokens (flick-repl--scan-tokens source))
         (depth 0)
         (pending-provide nil)
         (src-len (length source)))
    (dotimes (idx num-lines)
      (let ((bounds (aref lines idx)))
        (aset infos idx (flick-repl--make-line-info :start (car bounds) :end (cdr bounds)))))
    (dolist (tok tokens)
      (let ((kind (nth 0 tok))
            (tstart (nth 1 tok))
            (tend (nth 2 tok))
            (ttext (nth 3 tok)))
        (when (< tstart src-len)
          (let* ((sline (flick-repl--line-index-at lines tstart))
                 (eline (if (> tend tstart)
                            (flick-repl--line-index-at lines (1- tend))
                          sline))
                 (info (aref infos sline)))
            (unless (aref depth-recorded sline)
              (setf (flick-repl--line-info-depth-at-start info) depth)
              (aset depth-recorded sline t))
            (when (and (> eline sline) (not (eq kind 'newline)))
              (let ((l (1+ sline)))
                (while (<= l eline)
                  (let ((linfo (aref infos l)))
                    (setf (flick-repl--line-info-continued-token linfo) t)
                    (unless (aref depth-recorded l)
                      (setf (flick-repl--line-info-depth-at-start linfo) depth)
                      (aset depth-recorded l t)))
                  (setq l (1+ l)))))
            (unless (memq kind '(ws newline))
              (when (null (flick-repl--line-info-indent info))
                (setf (flick-repl--line-info-indent info)
                      (- tstart (flick-repl--line-info-start info))))
              (when (null (aref first-non-ws sline))
                (aset first-non-ws sline kind)))
            (unless (memq kind '(ws newline comment doc))
              (when (= depth 0)
                ;; A provider list can end with its opening brace back at column zero.
                (when (= tstart (flick-repl--line-info-start info))
                  (setf (flick-repl--line-info-starts-provide-body info)
                        (and pending-provide (equal ttext "{")))
                  (setq pending-provide nil))
                (when (equal ttext "{") (setq pending-provide nil))
                (when (and (equal ttext "provide")
                           (not (equal (nth 3 (car (aref sig-tokens sline))) ".")))
                  (setq pending-provide t))
                (when (and (eq kind 'op) (string= ttext "="))
                  (setf (flick-repl--line-info-top-eq info) t))
                (when (and (eq kind 'word) (string= ttext "exposing"))
                  (setf (flick-repl--line-info-top-exposing info) t)))
              (aset sig-tokens sline (cons tok (aref sig-tokens sline))))
            (cond
             ((eq kind 'open) (setq depth (1+ depth)))
             ((eq kind 'close) (setq depth (max 0 (1- depth)))))))))
    (let ((running-depth 0))
      (dotimes (idx num-lines)
        (if (aref depth-recorded idx)
            (setq running-depth (flick-repl--line-info-depth-at-start (aref infos idx)))
          (setf (flick-repl--line-info-depth-at-start (aref infos idx)) running-depth))))
    (dotimes (idx num-lines)
      (let ((info (aref infos idx))
            (row (nreverse (aref sig-tokens idx))))
        (if row
            (let ((first-tok (car row))
                  (second-tok (cadr row))
                  (last-tok (car (last row))))
              (setf (flick-repl--line-info-first-code info) first-tok)
              (setf (flick-repl--line-info-second-code info) second-tok)
              (setf (flick-repl--line-info-last-code info) last-tok)
              (if (eq (nth 0 first-tok) 'attr)
                  (setf (flick-repl--line-info-role info) 'attr)
                (setf (flick-repl--line-info-role info) 'code)
                (when (and (eq (nth 0 first-tok) 'word)
                           (string= (nth 3 first-tok) "private")
                           second-tok
                           (eq (nth 0 second-tok) 'word)
                           (string= (nth 3 second-tok) "module"))
                  (setf (flick-repl--line-info-private-module info) t))
                (when (and (eq (nth 0 first-tok) 'word)
                           (flick-repl--lower-ident-p (nth 3 first-tok))
                           (not (member (nth 3 first-tok) flick-repl--non-signature-heads))
                           second-tok
                           (eq (nth 0 second-tok) 'op)
                           (string= (nth 3 second-tok) ":")
                           (not (flick-repl--line-info-top-eq info)))
                  (setf (flick-repl--line-info-is-signature info) t))))
          (setf (flick-repl--line-info-role info)
                (pcase (aref first-non-ws idx)
                  ('nil 'blank)
                  ('doc 'doc)
                  (_ 'comment))))))
    infos))

(defun flick-repl--starts-continuation-p (info)
  "Return non-nil if INFO begins with a continuation keyword/operator."
  (let ((tok (flick-repl--line-info-first-code info)))
    (or (flick-repl--line-info-starts-provide-body info)
        (and tok (member (nth 3 tok) flick-repl--continuation-start-words)))))

(defun flick-repl--ends-open-continuation-p (info)
  "Return non-nil if INFO ends with an open continuation operator/keyword."
  (let ((tok (flick-repl--line-info-last-code info)))
    (and tok (member (nth 3 tok) flick-repl--continuation-end-tokens))))

(defun flick-repl--module-head-p (info)
  "Return non-nil if INFO starts with `module' or `private module'."
  (and (eq (flick-repl--line-info-role info) 'code)
       (or (let ((tok (flick-repl--line-info-first-code info)))
             (and tok (eq (nth 0 tok) 'word) (string= (nth 3 tok) "module")))
           (flick-repl--line-info-private-module info))))

(defun flick-repl--extract-phrases (source)
  "Extract all top-level Flick phrases from SOURCE.
Each element is a plist with `:text', `:start-offset', `:end-offset',
`:start-line', `:end-line', and `:range'."
  (if (string-empty-p source)
      nil
    (let* ((infos (flick-repl--analyze-lines source))
           (num-lines (length infos))
           (phrases nil)
           (i 0))
      (while (< i num-lines)
        (let ((first (aref infos i)))
          (if (memq (flick-repl--line-info-role first) '(blank comment))
              (setq i (1+ i))
            (let ((start-line i)
                  (end-line i)
                  (last-non-blank i)
                  (phase (cond
                          ((memq (flick-repl--line-info-role first) '(doc attr)) 'meta)
                          ((flick-repl--line-info-is-signature first) 'sig)
                          (t 'body)))
                  (has-code (eq (flick-repl--line-info-role first) 'code))
                  (first-is-module (flick-repl--module-head-p first))
                  (has-exposing (flick-repl--line-info-top-exposing first))
                  (has-top-eq (flick-repl--line-info-top-eq first))
                  (j (1+ i))
                  (stop nil))
              (while (and (< j num-lines) (not stop))
                (let ((line (aref infos j)))
                  (cond
                   ((or (> (flick-repl--line-info-depth-at-start line) 0)
                        (flick-repl--line-info-continued-token line))
                    (when (and (eq (flick-repl--line-info-role line) 'code) (not has-code))
                      (setq has-code t
                            first-is-module (flick-repl--module-head-p line)))
                    (setq has-exposing (or has-exposing (flick-repl--line-info-top-exposing line))
                          has-top-eq (or has-top-eq (flick-repl--line-info-top-eq line))
                          end-line j)
                    (unless (eq (flick-repl--line-info-role line) 'blank)
                      (setq last-non-blank j))
                    (setq j (1+ j)))
                   ((eq (flick-repl--line-info-role line) 'blank)
                    (let ((k (1+ j))
                          (next-nb nil))
                      (while (and (< k num-lines) (null next-nb))
                        (unless (eq (flick-repl--line-info-role (aref infos k)) 'blank)
                          (setq next-nb k))
                        (setq k (1+ k)))
                      (if (and next-nb
                               (let ((nline (aref infos next-nb)))
                                 (or (> (or (flick-repl--line-info-indent nline) 0) 0)
                                     (flick-repl--starts-continuation-p nline))))
                          (setq j (1+ j))
                        (setq stop t))))
                   ((> (or (flick-repl--line-info-indent line) 0) 0)
                    (when (and (eq (flick-repl--line-info-role line) 'code) (not has-code))
                      (setq has-code t
                            first-is-module (flick-repl--module-head-p line)))
                    (setq has-exposing (or has-exposing (flick-repl--line-info-top-exposing line))
                          has-top-eq (or has-top-eq (flick-repl--line-info-top-eq line))
                          end-line j
                          last-non-blank j
                          j (1+ j)))
                   ((eq (flick-repl--line-info-role line) 'comment)
                    (setq stop t))
                   ((flick-repl--starts-continuation-p line)
                    (setq has-exposing (or has-exposing (flick-repl--line-info-top-exposing line))
                          has-top-eq (or has-top-eq (flick-repl--line-info-top-eq line))
                          end-line j
                          last-non-blank j
                          j (1+ j)))
                   ((eq phase 'meta)
                    (when (eq (flick-repl--line-info-role line) 'code)
                      (unless has-code
                        (setq has-code t
                              first-is-module (flick-repl--module-head-p line)))
                      (setq phase (if (flick-repl--line-info-is-signature line) 'sig 'body)))
                    (setq has-exposing (or has-exposing (flick-repl--line-info-top-exposing line))
                          has-top-eq (or has-top-eq (flick-repl--line-info-top-eq line))
                          end-line j
                          last-non-blank j
                          j (1+ j)))
                   ((eq phase 'sig)
                    (let ((fc (flick-repl--line-info-first-code line)))
                      (cond
                       ((and fc (eq (nth 0 fc) 'word)
                             (member (nth 3 fc) '("let" "foreign")))
                        (setq phase 'body
                              has-exposing (or has-exposing (flick-repl--line-info-top-exposing line))
                              has-top-eq (or has-top-eq (flick-repl--line-info-top-eq line))
                              end-line j
                              last-non-blank j
                              j (1+ j)))
                       ((memq (flick-repl--line-info-role line) '(doc attr))
                        (setq end-line j
                              last-non-blank j
                              j (1+ j)))
                       (t (setq stop t)))))
                   ((and (eq (flick-repl--line-info-role line) 'code)
                         (flick-repl--ends-open-continuation-p (aref infos last-non-blank)))
                    (setq has-exposing (or has-exposing (flick-repl--line-info-top-exposing line))
                          has-top-eq (or has-top-eq (flick-repl--line-info-top-eq line))
                          end-line j
                          last-non-blank j
                          j (1+ j)))
                   (t (setq stop t)))))
              (setq i j)
              (when (and has-code (not (and first-is-module has-exposing (not has-top-eq))))
                (let* ((start-off (flick-repl--line-info-start (aref infos start-line)))
                       (end-off (flick-repl--line-info-end (aref infos end-line)))
                       (text (substring source start-off end-off))
                       (end-line-text (substring source
                                                 (flick-repl--line-info-start (aref infos end-line))
                                                 end-off)))
                  (unless (string-blank-p text)
                    (push (list :text text
                                :start-offset start-off
                                :end-offset end-off
                                :start-line start-line
                                :end-line end-line
                                :range (flick-repl--json-object
                                        "start" (flick-repl--json-object "line" start-line "character" 0)
                                        "end" (flick-repl--json-object
                                               "line" end-line
                                               "character" (flick-repl--utf16-len end-line-text))))
                          phrases))))))))
      (nreverse phrases))))

(defun flick-repl-phrase-at-point (&optional pos)
  "Return plist describing the top-level Flick phrase at POS (default: point).
Includes `:text', `:start', `:end', `:start-line', `:end-line', `:range',
and `:next-pos'.  Returns nil when POS is not inside an evaluable phrase."
  (let* ((at (or pos (point)))
         (_ts-node (when (and (fboundp 'treesit-ready-p)
                              (treesit-ready-p 'flick t))
                     (treesit-node-at at 'flick)))
         (source (buffer-substring-no-properties (point-min) (point-max)))
         (line (1- (line-number-at-pos at t)))
         (phrases (flick-repl--extract-phrases source))
         (found nil))
    (while (and phrases (null found))
      (let ((cur (car phrases))
            (rest (cdr phrases)))
        (when (and (<= (plist-get cur :start-line) line)
                   (<= line (plist-get cur :end-line)))
          (let* ((start-pos (+ (point-min) (plist-get cur :start-offset)))
                 (end-pos (+ (point-min) (plist-get cur :end-offset)))
                 (next-pos (if rest
                               (+ (point-min) (plist-get (car rest) :start-offset))
                             end-pos)))
            (setq found (list :text (plist-get cur :text)
                              :start start-pos
                              :end end-pos
                              :start-line (plist-get cur :start-line)
                              :end-line (plist-get cur :end-line)
                              :range (plist-get cur :range)
                              :next-pos next-pos))))
        (setq phrases rest)))
    found))

(provide 'flick-repl-phrase)
;;; flick-repl-phrase.el ends here
