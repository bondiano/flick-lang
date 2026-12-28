(doc_comment) @comment.doc
(line_comment) @comment
(block_comment) @comment

[(string) (raw_string) (multiline_string)] @string
(interpolation ["\\{" "}"] @punctuation.special)
(number) @number
(boolean) @boolean

; Both `fun` and its backslash shorthand introduce lambdas.
(keyword) @keyword
(field_mode) @keyword
(optimize_mode) @keyword
((keyword) @_op
  (#any-of? @_op "not" "orelse")) @keyword.operator
; `...` keeps the same operator scope in record spreads and list rest patterns.
; In `->Sets.Held`, `->` and `.` are operators and both names are constructors.
(operator) @operator

(attribute) @attribute
(label) @label
(char) @string.special
(constructor) @type
[(member) (projection_field)] @property
(identifier) @variable
; `_`, a placeholder or a wildcard, and a numbered placeholder `_1`, `_2`, …;
; `_0`, `_01` and `_name` stay names
((identifier) @variable.special
  (#match? @variable.special "^_([1-9][0-9]*)?$"))

; Keywords are plain `keyword` nodes (aliased tokens), so select their text with
; `#eq?`; an anonymous child such as `(keyword "component")` is a query error
; that disables all highlighting. `cli` clause words stay `@variable`: capturing
; them as `@keyword` overlaps the generic identifier rule.
(_ (keyword) @_let . (identifier) @function
  (#eq? @_let "let"))
; REPL-only `let!` binding keyword (`let` + `!`)
(_ (keyword) @_let . (operator) @keyword
  (#eq? @_let "let")
  (#eq? @keyword "!"))
(_ (identifier) @function . (operator) @_colon
  (#eq? @function "await")
  (#eq? @_colon ":"))
(_ (keyword) @_let . (keyword) @_rec . (identifier) @function
  (#eq? @_let "let")
  (#eq? @_rec "rec"))
(_ (keyword) @_foreign . (keyword) . (identifier) @function
  (#eq? @_foreign "foreign"))
(_ (keyword) @_component . (identifier) @function
  (#eq? @_component "component"))
; captured as `@keyword` again, so the word keeps its colour whichever capture wins
(_ (keyword) @keyword . (identifier) @function
  (#any-of? @keyword "proof" "law"))
; an entry of a contract written on the line of its `where`
(_ (keyword) @_where . (identifier) @keyword
  (#eq? @_where "where")
  (#any-of? @keyword "require" "ensure"))
; the head of a plugin's blocks, as an import exposes it
(_ (keyword) @_plugin . (identifier) @function.macro
  (#eq? @_plugin "plugin"))

; `orelse` is allowed as a record label in `{ orelse = … }` and `{ orelse : … }`
(braces (keyword) @property . (operator) @_assign
  (#eq? @property "orelse")
  (#any-of? @_assign "=" ":"))

["(" ")" "[" "]" "{" "}"] @punctuation.bracket
; Includes unparenthesized commas between the patterns of a clause function.
(operator ["," ";"]) @punctuation.delimiter
