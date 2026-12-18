# Inspection and Code Views

## Sub-features

- Type and kind queries (`:t`/`:type`, `:k`/`:kind`)
- Symbol info, module browsing, scope listing, docs, and type/name search (`:i`/`:info`, `:browse`/`:b`, `:ls`, `:doc`, `:search [--all]`)
- Compiler output inspection (`:ir [--opt]`, `:js`, `:go`, and non-TTY `:bc`/`:bytecode` with `--all`, `--debug`, `--release`)

## How to get to it (user POV)

Use colon inspection commands at the `flick>` prompt (or via `--eval`) to check types, kinds, typeclass instances, docstrings, module exports, Hoogle-style type search, and lowered IR, JS, Go, or VM bytecode without evaluating side effects.

## Driving it with repl-pty.py

Preconditions: `repl-pty.py doctor` passes.

- **Type, kind, info, scope, doc, browse, and search**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color ":t 1 + 2" ":k Int" ":k Option" ":i Option" ":ls List" ":doc List.map" ":browse Option" ":search (a -> b) -> List a -> List b"` -> exit code `0`, stdout shows `Int`, `Type`, `Type -> Type`, `Option` definition + instances, `List` scope entries, `List.map` doc signature, `Option` exports, and `List.map` in search results.
- **Lowered IR and backend code views**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color ":ir --opt 1 + 2" ":js 1 + 2" ":go 1 + 2" ":bc 1 + 2"` -> exit code `0`, stdout renders optimized IR, emitted JavaScript, emitted Go, and non-TTY VM bytecode disassembly.

## Gotchas

- **Interactive vs non-interactive `:bc`**: in an interactive TTY, `:bc <phrase>` opens the full-screen interactive bytecode browser (verified in `verify-flick-repl-debugger`); in non-TTY (`--eval` or piped stdin), `:bc` prints plain text disassembly directly to stdout.
- **Interactive paging**: long `:i`, `:browse`, `:doc`, `:search`, `:js`, `:go`, or `:ir` responses open an interactive pager in a TTY when output exceeds terminal height; non-TTY runs print full text directly.
