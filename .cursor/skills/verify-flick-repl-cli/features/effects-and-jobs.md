# Effects, Handlers, Services, Background Jobs, and `:rerun`

## Sub-features

- User-defined `effect` declarations and unhandled effect hints
- Session-wide effect handlers via `:handle` (both handler functions and leading `|` arms)
- Service declarations and session-wide layers via `:provide`
- REPL-only `let!` effectful bindings
- Background task spawning (`:bg`), listing (`:jobs`), and termination (`:kill`)
- Phrase re-execution via `:rerun <n>`

## How to get to it (user POV)

Declare effects or services in the REPL, observe unhandled effect messages when invoking operations, install persistent handlers with `:handle` or layers with `:provide`, bind effectful results with `let!`, run long-lived tasks in the background with `:bg`/`:jobs`/`:kill`, and replay numbered phrases with `:rerun`.

## Driving it with repl-pty.py

Preconditions: `repl-pty.py doctor` passes.

- **User effects, unhandled hints, `:handle`, and `let!`**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going "import Platform" $'effect Ask =\n  ask : Unit ->{} Int' "Ask.ask ()" ":handle | Ask.ask () -> 41" 'let! v = task { Platform.stdout_line "ran-once"; (Ask.ask ()) + 1 }' "v"` -> `Ask.ask ()` prints `unhandled effect \`Ask\` (operation \`ask\`); install a handler with \`:handle <expr>\`` on stderr; `:handle` prints `handling Ask`; `let! v` prints `ran-once`; `v` prints `42 : Int`.
- **Services and `:provide`**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going $'service Cfg =\n  port : Unit ->{} Int' "Cfg.port ()" ":provide Layer.succeed Cfg { port = fun () -> 8080 }" "Cfg.port ()"` -> `:provide` prints `provided Cfg` and `Cfg.port ()` prints `8080 : Int`.
- **Background jobs (`:bg`, `:jobs`, `:kill`)**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going $'loop_bg : Int -> Eff {} {} Int\nlet rec loop_bg n = task { await (loop_bg (n + 1)) }' ":bg loop_bg 0" ":jobs" ":kill 1" ":jobs" ":kill 999"` -> stdout prints `[1] started`, `[1] running loop_bg 0`, `[1] killed`, `[1] killed loop_bg 0`; `:kill 999` prints `no background job \`999\`` on stderr.
- **`:rerun <n>` validation and replay**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going "1 + 2" ":rerun 1" ":rerun 0" ":rerun 999" ":rerun abc"` -> `1 + 2` and `:rerun 1` both print `3 : Int`; invalid ids print `usage: :rerun <phrase-number>` or `no phrase 999 in session history`.

## Gotchas

- **Product bug (misleading hint for unhandled `service`)**: invoking an unprovided `service` operation (such as `Cfg.port ()`) prints `unhandled effect \`Cfg\` (operation \`port\`); install a handler with \`:handle <expr>\`` instead of directing the user to `:provide <expr>`.
- **Phrase numbering for `:rerun`**: failed phrases do not increment the committed session log phrase number; only committed phrases (imports, declarations, `:handle`, `:provide`, `let!`, expressions) receive `:rerun <n>` IDs, and `:rerun` itself appends a new phrase entry with a new ID.
