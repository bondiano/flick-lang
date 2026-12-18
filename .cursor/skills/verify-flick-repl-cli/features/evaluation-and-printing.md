# Evaluation, Printing, Settings, and Fixes

## Sub-features

- Value evaluation, persistent `let` bindings, and `value : Type` display
- Custom `Show` instance display override
- Reference cycle detection (`<cycle>`) and `print-depth` / `print-width` formatting
- Large value truncation (`64 KiB`) and 10,000-line stdout spill with `:output`
- Session options via `:set` (`editmode`, `print-depth`, `print-width`, `timeout`, `replay-effects`, `redef-mode`)
- Evaluation timeout enforcement and recovery
- Error diagnostics and `--diagnostics json`
- Safe fix preview (`:fix`) and immediate application (`:fix!`)

## How to get to it (user POV)

Start `flick repl` (interactively or with `--eval` / piped stdin), submit Flick expressions and declarations, tune formatting or execution limits with `:set`, inspect spilled stdout with `:output`, or apply suggested compiler fixes with `:fix` / `:fix!`.

## Driving it with repl-pty.py

Preconditions: `repl-pty.py doctor` passes.

- **Custom `Show` override and `Ref` cycle printing**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color "import Ref" "type Box = Box (Ref (Option Box))" "let! r = Ref.make None" "let b = Box r" "let! _ = Ref.set r (Some b)" "b" "type Secret = Secret Int" $'instance Show Secret =\n  let show (Secret _) = "<redacted>"' "Secret 12345"` -> stdout contains `Box (ref (Some (Box <cycle>))) : Box^{none}` and `<redacted> : Secret`, exit code `0`.
- **Print depth, print width, and option validation**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going ":set" ":set print-depth 2" "[[[1, 2, 3, 4], [5, 6]], [[7]]]" ":set print-width 20" "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]" ":set print-depth 0"` -> stdout prints `[[…, …], […]] : List (List (List Int))` and multi-line list wrapping; stderr reports `invalid print-depth \`0\`: expected an integer >= 1`.
- **10,000-line stdout spill, `:output`, and 64 KiB value truncation**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color "import Platform" "import String" 'Platform.stdout_line (String.repeat 10500 "x\n")' ":output" 'String.repeat 70000 "a"'` -> stdout includes `… 501 more lines (see :output)`, full output on `:output`, and `… (truncated at 65536 bytes; 4477 more bytes)`.
- **Timeout enforcement and recovery**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going $'spin : Int -> Int\nlet rec spin n = spin (n + 1)' ":set timeout 100ms" "spin 0" "1 + 2"` -> stderr contains `timed out after 100ms` and subsequent `1 + 2` prints `3 : Int`.
- **Safe fix preview and application**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going "let f = fun x -> x" ":fix!" "f 42" ":fix!"` -> first phrase fails with `FLICK-T097`, `:fix!` rewrites to `let f = identity`, `f 42` evaluates to `42 : Int`, second `:fix!` reports `no failed phrase to fix`.
- **JSON diagnostics flag check**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --diagnostics json '1 + "a"'` -> expected JSON diagnostic output on stderr/stdout.

## Gotchas

- **Product bug (`--diagnostics json` ignored)**: `flick --diagnostics json repl --eval '1 + "a"'` ignores `--diagnostics json` completely and renders plain human-formatted diagnostics instead of JSON, contrary to the CLI reference.
- **Product bug (timeout applies to declaration setup on cold phrases)**: setting `:set timeout 100ms` *before* compiling/defining a recursive declaration can trigger `timed out after 100ms` during the declaration itself before the function is ever called.
- **Non-interactive `:fix` confirmation**: running `:fix` (without `!`) when stdin is closed prints `Apply fix and resubmit? [y/N]` and cancels with `fix cancelled`; use `:fix!` in non-interactive runs or confirm with `y\n` over piped stdin.
