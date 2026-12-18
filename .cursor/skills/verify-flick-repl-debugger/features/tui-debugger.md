# Stepped TUI Debugger (`:debug <expr>` / `:tui <expr>`)

## Sub-features

- Stepping an expression instruction-by-instruction (`s`/`Space`), running/pausing (`c`), and quitting (`q`)
- Four debugger panes (`Bytecode`, `Stack`, `Registers`, `Output`) cycled via `Tab` / `Shift-Tab`
- Runtime defect presentation (`Output · Failed`) vs successful completion (`Output · Finished`)
- Mid-execution abort (`q`) removing transient debug modules cleanly
- Input validation errors (missing expr, declaration, `Eff` task, non-VM backend)

## How to get to it (user POV)

Run `:debug <expr>` (or `:tui <expr>`) in an interactive VM `flick repl` to open the four-pane VM bytecode stepper paused at instruction `0000`, step with `s`, continue with `c`, inspect stack frames and registers with `Tab`, and return to the prompt with `q`.

## Driving it with repl-tui.py

Preconditions: `repl-tui.py doctor` passes.

- **Step, switch panes, finish, and mid-execution abort**: run `.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py run --cols 100 --rows 28 --no-color --script-json '[{"op":"wait_screen","pattern":"flick>","timeout":15,"fatal":true},{"op":"line","text":"let inc x = x + 1"},{"op":"wait_screen","pattern":"vm ·","timeout":10},{"op":"line","text":"let dbl_inc x = inc (inc x)"},{"op":"sleep","ms":300},{"op":"line","text":":debug dbl_inc 20"},{"op":"sleep","ms":500},{"op":"screen","label":"dbg_start"},{"op":"key","key":"s"},{"op":"key","key":"s"},{"op":"key","key":"s"},{"op":"sleep","ms":250},{"op":"screen","label":"dbg_stepped"},{"op":"key","key":"tab"},{"op":"sleep","ms":150},{"op":"screen","label":"dbg_stack"},{"op":"key","key":"c"},{"op":"sleep","ms":400},{"op":"screen","label":"dbg_finished"},{"op":"key","key":"q"},{"op":"sleep","ms":300},{"op":"line","text":":debug dbl_inc 1"},{"op":"sleep","ms":400},{"op":"key","key":"q"},{"op":"sleep","ms":300},{"op":"line","text":"dbl_inc 10"},{"op":"wait_screen","pattern":"12 : Int","timeout":8},{"op":"screen","label":"after_abort"}]'` -> `dbg_start` shows `Paused · Engine · fiber 1` at `▶ 0000 lit r1, 20`; `dbg_stepped` advances into `f5`; `dbg_finished` shows `Finished`; quitting mid-execution leaves `dbl_inc 10` returning `12 : Int`.
- **Runtime defect in debugger (`:debug todo`)**: send `:debug todo`, press `c`, capture frame -> `Output · Failed` displays `` runtime error: Repl.View:3: `todo` reached ``.
- **Validation and non-VM refusal**: send `:debug`, `:debug let x = 1`, `:debug task { 1 }`, and `:debug 1 + 2` on `--target js` -> print `usage: :debug <expr>`, `pass a Flick expression to the debugger`, `the bytecode debugger cannot await Eff tasks`, and `stepping requires the vm backend (active backend: js)`.

## Gotchas

- **Product bug (`:debug` allowed while a CLI breakpoint phrase is already paused)**: when paused at a CLI breakpoint (`flick[Repl.P1.f:1]>`), running `:debug 1 + 2` or `:debug f 10` is **not** refused by the paused-session guard — it opens the TUI debugger concurrently on top of the paused CLI evaluation (unlike `:handle`, `:redef`, `:time`, `:image`, etc. which all refuse while paused).
- **Non-TTY refusal**: `:debug <expr>` over `--eval` or piped stdin returns `` `:debug` requires a local interactive terminal ``.
