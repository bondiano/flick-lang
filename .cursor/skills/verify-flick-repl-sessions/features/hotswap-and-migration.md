# Live Hotswap and State Migration (`:redef`, `:migrate`)

## Sub-features

- Value hotswap via `:redef let <name> ...` with automatic dependent-caller relinking
- Signature-compatibility checking and atomic rollback on incompatible `:redef`
- Default shadow mode vs live hotswap mode (`:set redef-mode shadow|hotswap`)
- Record/type alias evolution with migration expressions (`:redef type alias State = ... with <fn>`) and atomic rollback on migration defect
- Per-binding cell migration via `:migrate <binding> <fn>`
- Non-VM backend refusal (`--target js`)

## How to get to it (user POV)

Define values, functions, and state types in a VM `flick repl` session, hot-swap implementations in place with `:redef` (or enable `:set redef-mode hotswap` for plain `let` declarations), evolve types and live values with `:redef type alias ... with ...` and `:migrate`, and observe existing callers immediately using the updated definitions while invalid changes roll back cleanly.

## Driving it with repl-rpc.py

Preconditions: `repl-rpc.py doctor` passes.

- **Value `:redef`, dependent relinking, and incompatible rollback**: run `flick repl --color never --keep-going --eval 'let f x = x + 1' --eval 'let g y = f y * 2' --eval 'g 5' --eval ':redef let f x = x + 10' --eval 'g 5' --eval ':redef let f x = "oops"' --eval 'g 5'` -> prints `12 : Int`, `redefined f : Int -> Int (0 cells migrated; 2 dependent(s) re-linked: ...)`, `30 : Int`, refuses the `String` signature with `refused ':redef' for 'f'` listing dependent `<repl:2>`, and preserves `g 5` as `30 : Int`.
- **`:set redef-mode hotswap` vs `shadow`**: define `let f x = x + 1`, `let g y = f y`, shadow `let f x = x + 50` (`g 1` stays `2 : Int`, `f 1` is `51 : Int`), then `:set redef-mode hotswap`, `let h y = f y`, `let f x = x + 100` -> `h 1` updates live to `101 : Int`.
- **Type evolution with rollback + `:migrate`**: define `type alias State = { count : Int }`, `let s : State = { count = 5 }`, `let counter = 10`; run `:redef type alias State = { count : Int; tag : String } with fun _ -> todo` (refused and rolled back atomically; `s` remains `{ count = 5 }`), then `:redef type alias State = { count : Int; tag : String } with ({ count = _.count + 10; tag = "v2" })` (`s` becomes `{ count = 15, tag = "v2" }`), then `:migrate counter fun n -> Int.to_string (n + 1)` (`counter` becomes `"11" : String`).
- **Non-VM backend refusal**: run `--target js --eval 'let f x = x + 1' --eval ':redef let f x = x + 2'` -> stderr prints `` `:redef let f x = x + 2` is not supported by this REPL engine ``.

## Gotchas

- **Product bug (`:redef` is completely lost on `:save`, `:compare`, `:restart`, and `:backend` switches)**: after `let f x = x + 1`, `let g y = f y`, `:redef let f x = x + 100`, live `g 1` returns `101 : Int`, **but**:
  - `:save out.fl` writes the stale pre-redef `let f x = x + 1` instead of `x + 100`;
  - `:compare g 1` prints `2 : Int` across all backends (`vm`, `js`, `go`);
  - `:restart` and `:backend js` silently revert `f` back to `x + 1` (`g 1` becomes `2 : Int`).
- **Syntax**: Flick record types use semicolon-separated fields (`{ count : Int; tag : String }`), and type hotswap syntax is `:redef type alias Name = ... with <migration_fn>`.
