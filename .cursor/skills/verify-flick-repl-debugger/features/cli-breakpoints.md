# CLI Breakpoints and Stepping (`:break`, `:step`, `:next`, `:finish`)

## Sub-features

- Function breakpoints (`:break <fn>`, `:break <Module.fn>`), file:line breakpoints (`:break <file.fl>:<n>`), effect-operation breakpoints (`:break op <Effect.op>`), and error/defect breakpoints (`:break error`)
- Listing and deleting breakpoints (`:breaks`, `:delete <n>`)
- Line stepping (`:step`, `:next`), step-out (`:finish`), resume (`:continue`), and abort (`:abort`)
- Stack and handler inspection (`:stack`, `:stack --handlers`), frame selection (`:frame <n>`), local variables (`:locals`), and in-frame expression evaluation
- Paused-session prompt indicator (`flick[Module.fn:line]>`) and session-mutation refusal guards

## How to get to it (user POV)

Set breakpoints on functions, loaded `.fl` lines, effect operations, or raised errors with `:break`, evaluate an expression that hits the breakpoint, inspect `:stack` / `:locals` or evaluate expressions in the paused frame, step with `:step`/`:next`/`:finish`, and resume with `:continue` or cancel with `:abort`.

## Driving it with repl-tui.py

Preconditions: `repl-tui.py doctor` passes (CLI breakpoint commands work identically in both PTY `repl-tui.py` and `--eval` `repl-pty.py`).

- **Function breakpoint, locals, in-frame eval, stepping, and abort**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going "let leaf n = n * 3" "let mid n = leaf (n + 1) + 2" ":break mid" "mid 4" ":stack" ":locals" ":frame 0" ":frame 99" "n + 100" ":step" ":finish" "mid 10" ":abort" ":delete 1" ":breaks"` -> pauses at `Repl.P2.mid`, prints `n = 4 : Int`, evaluates `n + 100` to `104 : Int`, `:frame 99` reports `no frame 99`, `:finish` returns `17 : Int`, `:abort` prints `interrupted`, `:delete 1` leaves `no breakpoints`.
- **File:line breakpoint (`:break <file.fl>:<n>`) and `:next`**: load a `.fl` file with `:load`, set `:break <file>:5` (and verify `:break <file>:0` / `:break <file>:999` report `<Mod> has no line ...`), call the function -> stops on line 5 with `x = 10 : Int`, `:next` advances to line 6 with `a = 11 : Int`, `:finish` completes returning `25 : Int`.
- **Effect operation (`:break op`) and error (`:break error`) breakpoints**: install `:handle | Ask.ask () -> 42`, run `:break op Ask.ask`, run `Ask.ask ()`, run `:stack --handlers`, `:continue` -> shows `under handlers of Repl.P1.Ask.ask` and `#1 Repl.P2.__repl_handler`, resumes to `42 : Int`; then set `:break error`, run `task { Fail.fail (Boom "kaboom") }` -> stops on raised error, `:abort` cleanly recovers.
- **Paused-session guards**: pause at `:break f` -> `f 5`, then test mutating commands (`:handle`, `:provide`, `:bg`, `:redef`, `:time`, `:alloc`, `:profile`, `:image save`, `:image load`, `:compare`, `:save`, `:restart`, and `:debug 1 + 2`).
- **Breakpoints inside `let` and `let!` phrases**: set `:break f`, then evaluate `let y = f 5` and `let! z = task { f 5 }`.

## Gotchas

- **Product bug (breakpoints completely ignored inside `let` and `let!` phrases)**: after `let f x = x + 10` and `:break f`, evaluating bare `f 5` stops at breakpoint 1, but evaluating `let y = f 5` or `let! z = task { f 5 }` **never stops** at the breakpoint and silently evaluates to `15`.
- **Product bug (`:break op` accepts empty effect or operation names)**: `:break op .foo` registers `breakpoint 2 on .foo` and `:break op Foo.` registers `breakpoint 3 on Foo.` instead of returning a validation error.
- **Product bug (in-frame evaluation errors leak internal wrapper and bogus unused-var warnings)**: entering an invalid expression or declaration (e.g. `let z = 99`) while paused at `f 5` exposes the internal synthetic wrapper `fun (x : Int) -> (let z = 99)` in diagnostics along with a spurious `warning[FLICK-R013]: 'x' is never used`.
- **Product bug (inconsistent paused-session guards)**: while paused at a breakpoint, `:handle`, `:provide`, `:bg`, `:redef`, `:time`, `:alloc`, `:profile`, `:image save`, and `:image load` properly refuse with `` a phrase is paused: `:continue` or `:abort` it first ``, **but** `:restart`, `:backend`, `:compare`, `:save`, and `:debug <expr>` bypass the guard (`:restart` silently drops the paused phrase and breakpoints; `:debug <expr>` runs concurrently over the paused VM).
