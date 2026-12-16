# Live Process Attach (`flick run --target vm --attach` + `flick repl --attach`)

## Sub-features

- Starting a VM app with an owner-only (`0600`) Unix attach socket (`--attach <path>`) or authenticated TCP attach listener (`--attach tcp://127.0.0.1:<port> --attach-token-file <path>`)
- Attaching via `flick repl --attach <addr>` (and `--attach-token-file <path>` for TCP)
- Reading live module globals (`base_val`, `App.Main.base_val`), invoking live functions (`greet 1`), and inspecting symbols (`:t`, `:ls`)
- Hot-swapping running app definitions in place via `:redef`
- Snapshotting the running app heap and modules via `:image save <path.fvm>`
- Refusing missing or invalid TCP bearer tokens (`0600` token file) and unsupported host mutations (`:backend`, `:restart`, `:reload`)

## How to get to it (user POV)

Launch a long-running Flick VM application with `flick run --target vm --attach <sock|tcp://...>`, attach to it from another terminal with `flick repl --attach <addr>`, inspect live globals, evaluate expressions against the running VM, hot-swap functions with `:redef`, or dump a VM snapshot with `:image save`.

## Driving it with repl-rpc.py

Preconditions: `repl-rpc.py doctor` passes; create a temporary app project (`kind = "app"`, `entry = "App.Main"`, `[dependencies]\nstd = "0.3.0"`) whose `main` sleeps via `Effect.sleep` (unwrapping `Duration.seconds 25`).

- **Unix socket live attach, remote eval, `:redef`, and `:image save`**: start `flick --project <dir> run --target vm --attach <tmp>/app.sock`, verify `<tmp>/app.sock` has mode `0600`, then run `flick repl --color never --attach <tmp>/app.sock --keep-going --eval 'base_val' --eval 'greet 1' --eval ':t App.Main.greet' --eval ':redef let greet x = x + 100' --eval 'greet 1' --eval ':image save <tmp>/attached.fvm'` -> prints `41 : Int`, `42 : Int`, `Int -> Int`, `redefined greet : Int -> Int`, `101 : Int`, and writes `<tmp>/attached.fvm` (`~41 KB, 11 modules, 30 initialized globals`).
- **TCP attach bearer-token enforcement**: start `flick --project <dir> run --target vm --attach tcp://127.0.0.1:<port> --attach-token-file <tmp>/attach.tok`, verify `<tmp>/attach.tok` has mode `0600`, confirm `flick repl --attach tcp://127.0.0.1:<port>` without token fails (`TCP attach requires an authentication token`), with wrong token fails (`authentication refused: missing or invalid attach token`), and with `--attach-token-file <tmp>/attach.tok` succeeds (`41 : Int`, `42 : Int`).
- **Unsupported host operations on attach**: run `:backend js`, `:restart`, `:reload`, and `:break App.Main.greet` while attached -> `:backend js`, `:restart`, and `:reload` return clear host-specific refusals.

## Gotchas

- **Product bug (misleading error for `:break` on attached VM)**: running `:break App.Main.greet` while attached to a live VM prints `debugging needs :backend vm` even though the active backend IS `vm` (unlike `:reload` which accurately states `` `:reload` is unavailable on an attached REPL ``).
- **Inconsistent TCP URI scheme vs `--listen`**: `--attach` requires `tcp://127.0.0.1:<port>` (with `//`), whereas `flick repl --listen` requires `tcp:127.0.0.1:<port>` (without `//`) and rejects `tcp://`.
- **Keep-alive requirement for test apps**: `Effect.never ()` alone exits immediately under VM counted execution (`counted execution does not yet support deadlock: no runnable fibers remain`); use `Effect.sleep` with an unwrapped `Duration.seconds` or a bound `Http.Server` to keep the VM process alive during attach verification.
