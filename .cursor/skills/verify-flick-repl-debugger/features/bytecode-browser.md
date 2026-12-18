# Interactive Bytecode Browser (`:bc`)

## Sub-features

- Full-screen bytecode browser with `Code`, `Pools`, `Metrics`, and `Text` views (`t`, `m`, `p`)
- Live scope toggle (`a`: Phrase only vs All session code) and profile toggle (`r`: Debug vs Release)
- Live incremental search prompt (`/` query + `Enter` + `n`)
- Call-target navigation (`Enter` follow, `Backspace` return, `[` / `]` cycle references)
- Edit handoff (`e`) pre-filling the REPL prompt with `:bc [flags] <phrase>`

## How to get to it (user POV)

In an interactive `flick repl`, run `:bc <phrase>` (or `:bytecode <phrase>`) to open the full-screen bytecode browser, toggle between `Code`, `Pools`, `Metrics`, and `Text`, flip debug/release optimization or phrase/all scope, search with `/`, or press `e` to edit and re-submit the `:bc` command at the prompt.

## Driving it with repl-tui.py

Preconditions: `repl-tui.py doctor` passes.

- **Views, toggles, find prompt, and `e` edit handoff**: run `.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py run --cols 100 --rows 28 --no-color --script-json '[{"op":"wait_screen","pattern":"flick>","timeout":15,"fatal":true},{"op":"line","text":"let add1 x = x + 1"},{"op":"wait_screen","pattern":"vm ·","timeout":10},{"op":"line","text":":bc add1 41"},{"op":"sleep","ms":500},{"op":"screen","label":"bc_initial"},{"op":"key","key":"m"},{"op":"sleep","ms":200},{"op":"screen","label":"bc_metrics"},{"op":"key","key":"p"},{"op":"sleep","ms":200},{"op":"screen","label":"bc_pools"},{"op":"key","key":"t"},{"op":"sleep","ms":200},{"op":"screen","label":"bc_text"},{"op":"key","key":"t"},{"op":"key","key":"a"},{"op":"sleep","ms":250},{"op":"screen","label":"bc_all"},{"op":"key","key":"r"},{"op":"sleep","ms":250},{"op":"screen","label":"bc_release"},{"op":"key","key":"/"},{"op":"type","text":"add1"},{"op":"key","key":"enter"},{"op":"sleep","ms":200},{"op":"key","key":"e"},{"op":"sleep","ms":400},{"op":"screen","label":"after_e"},{"op":"key","key":"enter"},{"op":"sleep","ms":400},{"op":"screen","label":"reopened"}]'` -> initial frame shows `Debug · Phrase` with `f0 it`; `m` shows `╭ Metrics`, `p` shows `╭ VM image pools / Globals`, `t` shows `╭ Disassembly text`; `a` switches to `Debug · All` showing `f1 add1`; `r` switches to `Release · All` constant-folding to `lit r0, 42`; `e` exits alternate screen with `flick> :bc --all --release add1 41` pre-filled in the prompt; pressing `Enter` re-opens the browser directly in `Release · All`.

## Gotchas

- **Find prompt captures plain keys**: while `/` find mode is open, plain keys including `q` type into the search box; submit with `Enter` or cancel with `Esc` before pressing `q` or `e`.
- **Release constant folding hides inlined symbols**: pressing `r` on a constant expression like `add1 41` folds the entire call to `lit r0, 42`, so searching for `add1` in `Release` mode has no matches (expected optimizer behavior).
