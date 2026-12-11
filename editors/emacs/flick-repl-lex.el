;;; flick-repl-lex.el --- Lexical scanner for Flick REPL phrase extraction  -*- lexical-binding: t; -*-

;; Author: Flick contributors
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages, processes, tools
;; URL: https://github.com/bondiano/flick-lang

;;; Commentary:

;; Zero-dependency Flick lexical scanner handling nested `/* */' block comments,
;; `///' doc comments, triple-quoted and raw strings, `\{...}' interpolation,
;; char literals, `@attributes', brackets, identifiers, numbers, and operators.

;;; Code:

(defun flick-repl--ident-start-p (ch)
  "Return non-nil when CH can start a Flick identifier."
  (or (and (>= ch ?a) (<= ch ?z))
      (and (>= ch ?A) (<= ch ?Z))
      (= ch ?_)))

(defun flick-repl--ident-continue-p (ch)
  "Return non-nil when CH can continue a Flick identifier."
  (or (flick-repl--ident-start-p ch)
      (and (>= ch ?0) (<= ch ?9))))

(defun flick-repl--lower-ident-p (word)
  "Return non-nil when WORD starts with a lowercase letter or underscore."
  (and (> (length word) 0)
       (let ((c (aref word 0)))
         (or (and (>= c ?a) (<= c ?z)) (= c ?_)))))

(defun flick-repl--compute-lines (source)
  "Return a vector of `(START . END)' 0-based string offsets per line in SOURCE."
  (let ((lines nil)
        (start 0)
        (n (length source))
        (i 0))
    (while (< i n)
      (when (= (aref source i) ?\n)
        (let ((end (if (and (> i start) (= (aref source (1- i)) ?\r)) (1- i) i)))
          (push (cons start end) lines)
          (setq start (1+ i))))
      (setq i (1+ i)))
    (when (< start n)
      (let ((end (if (= (aref source (1- n)) ?\r) (1- n) n)))
        (push (cons start end) lines)))
    (vconcat (nreverse lines))))

(defun flick-repl--line-index-at (lines offset)
  "Binary search 0-based line index in vector LINES for OFFSET."
  (let ((lo 0)
        (hi (1- (length lines)))
        (ans 0))
    (while (<= lo hi)
      (let ((mid (/ (+ lo hi) 2)))
        (if (<= (car (aref lines mid)) offset)
            (setq ans mid
                  lo (1+ mid))
          (setq hi (1- mid)))))
    ans))

(defun flick-repl--scan-tokens (source)
  "Lex SOURCE into a list of `(KIND START END TEXT)' tokens."
  (let ((tokens nil)
        (i 0)
        (n (length source)))
    (while (< i n)
      (let ((ch (aref source i)))
        (cond
         ((= ch ?\n)
          (push (list 'newline i (1+ i) "\n") tokens)
          (setq i (1+ i)))
         ((memq ch '(?\s ?\t ?\r))
          (let ((start i))
            (while (and (< i n) (memq (aref source i) '(?\s ?\t ?\r)))
              (setq i (1+ i)))
            (push (list 'ws start i (substring source start i)) tokens)))
         ;; Line comment or /// doc comment
         ((and (= ch ?/) (< (1+ i) n) (= (aref source (1+ i)) ?/))
          (let* ((start i)
                 (is-doc (and (< (+ i 2) n)
                              (= (aref source (+ i 2)) ?/)
                              (or (>= (+ i 3) n) (/= (aref source (+ i 3)) ?/)))))
            (while (and (< i n) (/= (aref source i) ?\n))
              (setq i (1+ i)))
            (push (list (if is-doc 'doc 'comment) start i (substring source start i)) tokens)))
         ;; Nested /* ... */ block comment
         ((and (= ch ?/) (< (1+ i) n) (= (aref source (1+ i)) ?*))
          (let ((start i)
                (depth 1))
            (setq i (+ i 2))
            (while (and (< i n) (> depth 0))
              (cond
               ((and (= (aref source i) ?/) (< (1+ i) n) (= (aref source (1+ i)) ?*))
                (setq depth (1+ depth) i (+ i 2)))
               ((and (= (aref source i) ?*) (< (1+ i) n) (= (aref source (1+ i)) ?/))
                (setq depth (1- depth) i (+ i 2)))
               (t (setq i (1+ i)))))
            (push (list 'comment start i (substring source start i)) tokens)))
         ;; Triple-quoted multiline string """..."""
         ((and (= ch ?\") (<= (+ i 3) n) (string= (substring source i (+ i 3)) "\"\"\""))
          (let ((start i)
                (quotes 0))
            (setq i (+ i 3))
            (while (and (< i n) (< quotes 3))
              (if (= (aref source i) ?\")
                  (setq quotes (1+ quotes) i (1+ i))
                (setq quotes 0)
                (if (and (= (aref source i) ?\\) (< (1+ i) n))
                    (setq i (+ i 2))
                  (setq i (1+ i)))))
            (push (list 'string start i (substring source start i)) tokens)))
         ;; Raw string r"..." / r#"..."#
         ((and (= ch ?r) (< (1+ i) n) (memq (aref source (1+ i)) '(?\" ?#)))
          (let ((j (1+ i))
                (hashes 0))
            (while (and (< j n) (= (aref source j) ?#))
              (setq hashes (1+ hashes) j (1+ j)))
            (if (and (< j n) (= (aref source j) ?\"))
                (let* ((start i)
                       (closer (concat "\"" (make-string hashes ?#)))
                       (found (string-search closer source (1+ j))))
                  (setq i (if found (+ found (length closer)) n))
                  (push (list 'string start i (substring source start i)) tokens))
              ;; Ordinary identifier starting with `r'
              (let ((start i))
                (setq i (1+ i))
                (while (and (< i n) (flick-repl--ident-continue-p (aref source i)))
                  (setq i (1+ i)))
                (push (list 'word start i (substring source start i)) tokens)))))
         ;; Normal string "..." with \{...} interpolation
         ((= ch ?\")
          (let ((start i)
                (interp-depth 0)
                (stop nil))
            (setq i (1+ i))
            (while (and (< i n) (not stop))
              (let ((c (aref source i)))
                (cond
                 ((> interp-depth 0)
                  (cond
                   ((= c ?{) (setq interp-depth (1+ interp-depth) i (1+ i)))
                   ((= c ?}) (setq interp-depth (1- interp-depth) i (1+ i)))
                   ((= c ?\")
                    (setq i (1+ i))
                    (while (and (< i n) (/= (aref source i) ?\"))
                      (setq i (+ i (if (and (= (aref source i) ?\\) (< (1+ i) n)) 2 1))))
                    (when (< i n) (setq i (1+ i))))
                   ((= c ?\n) (setq stop t))
                   (t (setq i (1+ i)))))
                 ((and (= c ?\\) (< (1+ i) n))
                  (when (= (aref source (1+ i)) ?{)
                    (setq interp-depth 1))
                  (setq i (+ i 2)))
                 ((= c ?\")
                  (setq i (1+ i) stop t))
                 ((= c ?\n)
                  (setq stop t))
                 (t (setq i (1+ i))))))
            (push (list 'string start i (substring source start i)) tokens)))
         ;; Char literal or label 'a / 'lbl
         ((= ch ?')
          (let ((start i))
            (cond
             ((and (< (1+ i) n) (= (aref source (1+ i)) ?\\))
              (let ((j (+ i 2)))
                (cond
                 ((and (< (+ j 1) n) (= (aref source j) ?u) (= (aref source (1+ j)) ?{))
                  (let ((cb (string-search "}" source (+ j 2))))
                    (if (and cb (< (1+ cb) n) (= (aref source (1+ cb)) ?'))
                        (setq i (+ cb 2))
                      (setq i (1+ i)))))
                 ((and (< (1+ j) n) (= (aref source (1+ j)) ?'))
                  (setq i (+ j 2)))
                 (t (setq i (1+ i))))))
             ((and (< (+ i 2) n)
                   (/= (aref source (1+ i)) ?')
                   (/= (aref source (1+ i)) ?\n)
                   (= (aref source (+ i 2)) ?'))
              (setq i (+ i 3)))
             (t
              (setq i (1+ i))
              (while (and (< i n) (flick-repl--ident-continue-p (aref source i)))
                (setq i (1+ i)))))
            (push (list 'code start i (substring source start i)) tokens)))
         ;; Attribute @name
         ((= ch ?@)
          (let ((start i))
            (setq i (1+ i))
            (while (and (< i n) (or (flick-repl--ident-continue-p (aref source i))
                                    (= (aref source i) ?.)))
              (setq i (1+ i)))
            (push (list 'attr start i (substring source start i)) tokens)))
         ;; Brackets
         ((memq ch '(?\( ?\[ ?{))
          (push (list 'open i (1+ i) (char-to-string ch)) tokens)
          (setq i (1+ i)))
         ((memq ch '(?\) ?\] ?}))
          (push (list 'close i (1+ i) (char-to-string ch)) tokens)
          (setq i (1+ i)))
         ;; Word
         ((flick-repl--ident-start-p ch)
          (let ((start i))
            (setq i (1+ i))
            (while (and (< i n) (flick-repl--ident-continue-p (aref source i)))
              (setq i (1+ i)))
            (push (list 'word start i (substring source start i)) tokens)))
         ;; Number
         ((and (>= ch ?0) (<= ch ?9))
          (let ((start i))
            (setq i (1+ i))
            (while (and (< i n)
                        (let ((c (aref source i)))
                          (or (and (>= c ?0) (<= c ?9))
                              (and (>= c ?a) (<= c ?z))
                              (and (>= c ?A) (<= c ?Z))
                              (= c ?_) (= c ?.))))
              (setq i (1+ i)))
            (push (list 'code start i (substring source start i)) tokens)))
         ;; Operators
         (t
          (let* ((three (and (<= (+ i 3) n) (substring source i (+ i 3))))
                 (two (and (<= (+ i 2) n) (substring source i (+ i 2)))))
            (cond
             ((member three '("..." "..<"))
              (push (list 'op i (+ i 3) three) tokens)
              (setq i (+ i 3)))
             ((member two '("->" "<-" "=>" "==" "!=" "<=" ">=" "|>" "<|"
                            ">>" "<<" "||" "&&" "++" "**" ".." ".?"))
              (push (list 'op i (+ i 2) two) tokens)
              (setq i (+ i 2)))
             (t
              (push (list 'op i (1+ i) (char-to-string ch)) tokens)
              (setq i (1+ i)))))))))
    (nreverse tokens)))

(provide 'flick-repl-lex)
;;; flick-repl-lex.el ends here
