# TUI Inspector (`:tui`)

## Sub-features

- Full-screen 4-tab inspector (`Session`, `Symbols`, `Bytecode`, `Jobs`)
- Tab switching (`Tab`, `Shift-Tab`, mouse clicks) and body scrolling
- Launching the interactive bytecode browser from the `Bytecode` tab (`Enter`) and returning cleanly (`q`)
- Edit handoff (`e`) from the nested bytecode browser back to the REPL prompt
- Narrow terminal resize adaptation without crashes or garbled borders
- Non-VM backend (`--target js`) inspector behavior

## How to get to it (user POV)

From an interactive `flick repl` prompt, run `:tui` (with no expression) to open the full-screen terminal inspector, switch across `Session`, `Symbols`, `Bytecode`, and `Jobs`, open the bytecode viewer from `Bytecode` with `Enter`, and press `q` to restore the REPL terminal.

## Driving it with repl-tui.py

Preconditions: `repl-tui.py doctor` passes.

- **All four tabs, nested bytecode launch, and narrow resize**: run `.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py run --cols 100 --rows 28 --no-color --script-json '[{"op":"wait_screen","pattern":"flick>","timeout":15,"fatal":true},{"op":"line","text":"let f x = x + 1"},{"op":"wait_screen","pattern":"vm ·","timeout":10},{"op":"line","text":"f 41"},{"op":"wait_screen","pattern":"42 : Int","timeout":10},{"op":"line","text":":tui"},{"op":"wait_screen","pattern":"Inspector","timeout":8,"fatal":true},{"op":"screen","label":"tab_session"},{"op":"key","key":"tab"},{"op":"sleep","ms":200},{"op":"screen","label":"tab_symbols"},{"op":"key","key":"tab"},{"op":"sleep","ms":200},{"op":"screen","label":"tab_bytecode"},{"op":"key","key":"enter"},{"op":"sleep","ms":300},{"op":"screen","label":"bytecode_from_tui"},{"op":"key","key":"q"},{"op":"sleep","ms":250},{"op":"screen","label":"back_to_tui"},{"op":"key","key":"tab"},{"op":"sleep","ms":200},{"op":"screen","label":"tab_jobs"},{"op":"resize","cols":36,"rows":10},{"op":"sleep","ms":200},{"op":"screen","label":"narrow_36x10"},{"op":"key","key":"q"},{"op":"wait_screen","pattern":"flick>","timeout":5},{"op":"screen","label":"restored"}]'` -> `Session` lists `[1] let f x = x + 1` and `[2] f 41`; `Symbols` lists `module Repl`; `Bytecode` + `Enter` opens `◆ Bytecode`; `q` returns to `◆ Inspector`; `36x10` collapses header cleanly (`◆ Inspector  Jobs  vm`); final `q` exits alternate screen (`in_alt: false`).
- **Nested bytecode `e` edit handoff**: open `:tui`, switch to `Bytecode`, press `Enter`, then press `e` -> exits alternate screen (`in_alt: false`) and pre-fills the `flick>` prompt buffer with `:bc <phrase>`.
- **Inspector on `--target js`**: launch with `--target js`, run `1 + 2`, run `:tui`, switch to `Bytecode`, press `Enter`, then `q` -> header shows `js`, `Session` lists `[1] 1 + 2`, and `Bytecode` disassembles the phrase cleanly.

## Gotchas

- **Non-TTY refusal**: running `:tui` via `--eval` or piped stdin (or inside `:paste`/`:end` even in a TTY) returns `` `:tui` requires a local interactive terminal ``.
- **Continuous animation frames**: `tachyonfx` transitions emit frames every ~16ms while the view settles; always wait with bounded timeouts rather than waiting for PTY silence.
