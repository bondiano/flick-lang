# Session Persistence and VM Images (`:save`, `:stash`, `:load`, `:edit`, `:image`)

## Sub-features

- Exporting clean declarations into a compilable Flick module via `:save <path.fl> [Module.Name]` (verifiable with `flick check`)
- Saving raw transcripts via `:stash <path>` and replaying them via `:load <path>`
- External editor integration via `:edit` (`$VISUAL` / `$EDITOR`)
- Saving and restoring compiled VM heap/module snapshots via `:image save <path.fvm>` and `:image load <path.fvm>`

## How to get to it (user POV)

Export REPL declarations into a `.fl` module with `:save`, stash a raw session transcript with `:stash` and reload it later with `:load`, edit multiline phrases in `$EDITOR` with `:edit`, or snapshot and restore live VM state with `:image save` and `:image load`.

## Driving it with repl-rpc.py

Preconditions: `repl-rpc.py doctor` passes; always write temporary outputs under a scratch directory.

- **`:save` basic module + `flick check` verification**: run `flick repl --color never --eval 'let double x = x * 2' --eval 'let ans = double 21' --eval ':save <tmp>/basic.fl'` and verify `flick check <tmp>/basic.fl` exits `0`.
- **`:stash` and `:load` round-trip**: run `flick repl --color never --eval 'let x = 10' --eval 'let y = x * 3' --eval ':stash <tmp>/s.fl'`, then in a fresh session run `--eval ':load <tmp>/s.fl' --eval 'y'` -> prints `loaded 2 phrase(s) from ...` and `30 : Int`.
- **`:image save` and `:image load` round-trip**: run `--eval 'let k = 40' --eval 'let addk x = x + k' --eval ':image save <tmp>/snap.fvm'`, then in a fresh session run `--eval ':image load <tmp>/snap.fvm' --eval 'addk 2'` -> prints `loaded VM image ... (3 modules, 3 restored values)` and `42 : Int`.
- **Edge probes**: test `:save` with `:handle | Ask.ask () -> 42` + `let!`, `:save` with `let! x = task { 41 }` + `let y = x + 1`, `:stash` containing a multiline string with `-- phrase 99`, paths with spaces, and `:image load` followed by `:compare`/`:backend js` or inside a `--project` session.

## Gotchas

- **Product bug (`:save` crashes when `:handle | ...` and `let!` are both present)**: combining `:handle | Ask.ask () -> 42` with `let! x = task { Ask.ask () }` causes `:save` to fail completely with `could not infer 'session' signature for ':save': expected an expression, found '|'`; when `:handle` is present without `let!`, `:save` silently drops the handler.
- **Product bug (`:save` generates uncompilable Flick for `let!`-dependent declarations)**: saving `let! x = task { 41 }` followed by `let y = x + 1` hoists `let y = x + 1` outside `session ()` where `x` is out of scope and drops `await` on `task { 41 }`, so `flick check` fails on the generated `.fl` file with `error[FLICK-T001]: cannot find value 'x'`.
- **Product bug (`:stash` / `:load` delimiter injection corrupts multiline strings)**: any Flick multiline string containing a line starting with `-- phrase `, `-- command:`, or `-- failed:` is split in half by `parse_stash` on `:load`, producing `FLICK-S004: unterminated string` and losing the binding.
- **Product bug (`:stash` replays non-state commands like `:break` and `:?`)**: `is_non_replayable_command` omits `:?`, `:break`, `:bg`, `:tui`, `:bc`, etc., so `:load` re-executes saved breakpoints and prints help banners.
- **Product bug (`:save` and `:image` reject file paths with spaces)**: both `parse_save_args` and `parse_image_args` split blindly on whitespace, rejecting even quoted paths like `:save "/tmp/my dir/a.fl"`.
- **Product bug (`:image load` loses backend/compare history and project module visibility)**: after `:image load`, `addk 2` works on `vm`, **but** `:compare addk 2` and `:backend js` fail with `cannot find value 'addk'`; in a `--project` session, `:image load` of a snapshot that imported `Demo.Math` fails with `error[FLICK-R003]: unknown module 'Demo.Math'`.
