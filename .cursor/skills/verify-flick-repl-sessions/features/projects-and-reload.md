# Projects, Module Focus, Reloading, and File Watching

## Sub-features

- Explicit `--project <dir>` loading and automatic upward `flick.toml` discovery from subdirectories
- Single-file loading via `:load <path.fl>`
- Focusing a loaded module's private scope via `:module <Mod>` and returning via `:module Repl`
- Soft hot-reload via `:reload` and full session rebuild via `:reload!` (including `replay-effects = refuse|rerun`)
- Automatic filesystem watch reload via `--watch` in interactive TTY sessions

## How to get to it (user POV)

Start `flick repl --project <dir>` (or launch `flick repl` inside a Flick project directory, optionally with `--watch`), import project modules, focus private internals with `:module <Mod>`, edit `.fl` files on disk, and pick up changes automatically with `--watch` or manually with `:reload` / `:reload!`.

## Driving it with repl-rpc.py

Preconditions: `repl-rpc.py doctor` passes; create a temporary project with `schema-version = 1`, `[project]\nkind = "lib"`, `src/Demo/Math.fl` (`module Demo.Math exposing (add, scale)`), and `src/Demo/Main.fl` (`module Demo.Main exposing (run_val)`).

- **Project loading, `:module` focus, and auto-discovery**: run `flick repl --color never --project <dir> --eval 'import Demo.Math exposing (add, scale)' --eval 'add 20 22' --eval ':module Demo.Main' --eval 'run_val 10' --eval ':module' --eval ':module Repl' --eval ':reload'` -> prints `42 : Int`, `focused module Demo.Main (private names in scope, read-only)`, `21 : Int`, `Demo.Main`, `returned to Repl scope`, `no changes to reload`; running from `<dir>/src/Demo` without `--project` resolves `Demo.Math` automatically.
- **`:reload!` with `replay-effects = refuse`**: set `:set redef-mode hotswap` and `:set replay-effects refuse`, bind `let! fn_val = task { (+ 10) }` and `let! pure_int = task { 42 }`, then run `:reload!`, `:set`, `pure_int`, `fn_val 5` -> preserves `pure_int` as data (`42 : Int`), skips closure `fn_val` with explicit notice, and preserves `redef-mode = hotswap`.
- **`--watch` auto-reload in PTY**: start `flick repl --color never --project <dir> --watch` in a PTY, import `Demo.Math`, modify `src/Demo/Math.fl` on disk, wait ~1s -> prints `[watch] reloaded Demo.Math (rev 2, 2 definitions hot-swapped)`.
- **Project context on JS backend and `:compare`**: test `--project <dir> --target js`, `:compare add 10 20`, and `:backend js` from a `--project` session.

## Gotchas

- **Product bug (`--project` completely ignored by `--target js`, `:backend js`, and `:compare`)**: launching `flick repl --project <dir> --target js`, running `:compare add 10 20` inside a `--project` VM session (even the `vm` row in `:compare`!), or switching via `:backend js` all fail with `error[FLICK-R003]: unknown module 'Demo.Math'`.
- **Product bug (`:load <file.fl>` runs broken synthetic `import Mod (rev 1) exposing (..)` and pollutes `:fix`)**: `vm_project.rs` returns `"loaded Mod (rev 1)"`, and `session_io.rs` strips `"loaded "` and evaluates `import Mod (rev 1) exposing (..)` (silently discarding the parse error `FLICK-S007`), leaving `last_diagnostics` polluted so running `:fix` right after a clean `:load` emits `unsafe fixes (not applied): [FLICK-R012] remove the import`.
- **Product bug (`:load <relative>` ignores `--project`)**: when `--project <dir>` differs from the current working directory, `:load src/Demo/Math.fl` resolves against CWD instead of `<dir>` and fails with `No such file or directory`.
- **Product bug (invalid `flick.toml` silently swallowed in `--eval` mode)**: passing `--project <dir>` with an invalid `flick.toml` (`FLICK-P005`/`FLICK-P006`/`FLICK-P007`) prints **no** startup error in `--eval` mode and silently falls back to a standalone non-project REPL (only surfacing the manifest error later if `:reload!` is run; interactive TTY prints the error yet still opens a standalone REPL).
