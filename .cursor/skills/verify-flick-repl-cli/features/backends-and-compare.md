# Backends, Restart, Recovery, and `:compare`

## Sub-features

- Listing available backends (`:backend`)
- Live backend switching (`:backend js`, `:backend go`, `:backend vm`) and `:restart`
- Unified 3-step recovery: declarations replay, plain-data `let!` restore without re-running effects, non-data `let!` marked lost with `:t` intact and `:rerun <n>` hint
- Cross-backend comparison (`:compare`, `--backends LIST`, `--pure`)

## How to get to it (user POV)

List backends with `:backend`, switch execution engine mid-session with `:backend js` / `:backend go` / `:backend vm` or reset with `:restart`, verify that plain-data `let!` bindings survive without re-running side effects while non-data bindings (`Ref`, closures) guide you with `:rerun <n>`, and compare results across backends with `:compare`.

## Driving it with repl-pty.py

Preconditions: `repl-pty.py doctor` passes with `node`, `go`, and both JS/Go backend WASM components present.

- **Switch `vm -> js -> go -> vm` with plain-data and non-data `let!`**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going "import Platform" "import Ref" "let a = 10" 'let! xs = task { Platform.stdout_line "effect-xs"; [1, 2, 3] }' "let! r = Ref.make 7" "let! f = task { (+ 2) }" ":backend js" "a" "xs" ":t r" ":t f" "Ref.get r" ":backend go" "xs" ":backend vm" "xs" ":rerun 5" "Ref.get r"` -> `effect-xs` prints exactly once (not replayed on switches); `a` and `xs` return `10 : Int` and `[1, 2, 3] : List Int` on all backends; `:t r` prints `Ref Int` while `Ref.get r` prints `binding \`r\` was lost on session restart/switch (a mutable Ref); run \`:rerun 5\` to recreate it`; after `:rerun 5` on `vm`, `Ref.get r` returns `7 : Int`.
- **Cross-backend `:compare` with plain-data `let!`, non-data refusal, `--pure`, and `:handle`**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color --keep-going "import Platform" "import Ref" 'let! plain = task { Platform.stdout_line "once-cmp"; 21 }' "let! cell = Ref.make 5" ":compare plain * 2" ":compare Ref.get cell" ':compare --pure task { Platform.stdout_line "side"; 1 }' $'effect Ask =\n  ask : Unit ->{} Int' ":handle | Ask.ask () -> 10" ":compare (Ask.ask ()) + 5"` -> `:compare plain * 2` prints aligned `vm`/`js`/`go` table all returning `42 : Int` without re-printing `once-cmp`; `:compare Ref.get cell` refuses naming `cell (Ref Int)`; `--pure` refuses effectful expression; `:compare (Ask.ask ()) + 5` notes effects run once per backend and all three return `15 : Int`.
- **`:compare` and `:restart` after `:redef`**: run `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color "let f x = x + 1" "let g y = f y" ":redef let f x = x + 100" "g 1" ":compare g 1" ":restart" "g 1"` -> live `g 1` should match `:compare g 1` and survive `:restart` as `101 : Int`.

## Gotchas

- **Product bug (`let!` multi-field record bindings break `:compare`, `:backend`, `:restart`, and `:reload!`)**: after `let! r = task { { a = 1; b = 2 } }`, `flick/src/repl/compare/literal.rs:86` synthesizes `let r = { a = 1, b = 2 }` using commas instead of Flick's required semicolons, causing `error[FLICK-S007]: unexpected ','` and losing `r` on every backend switch, `:compare`, `:restart`, and `:reload!`.
- **Product bug (`:redef` lost on `:compare`, `:restart`, and `:backend` switch)**: after `let f x = x + 1`, `let g y = f y`, and `:redef let f x = x + 100`, live `g 1` evaluates to `101 : Int`, but `:compare g 1` reports `2 : Int` across `vm`, `js`, and `go`, and `:restart` silently reverts `f` back to `x + 1` so `g 1` returns `2 : Int`.
- **Product bug (`--project` ignored on non-VM backends and `:compare`)**: launching `flick repl --target js --project <dir>` or running `:compare` against a `--project` module ignores `--project` (see `verify-flick-repl-sessions` for full project repro).
- **Cold cache timing**: first switch to `js` or `go` on an empty cache compiles Wasmtime components (~15s); subsequent runs reuse `XDG_CACHE_HOME` and switch in <2s.
