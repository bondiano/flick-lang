# Flick REPL TUI & Debugger — Feature Map

## Baseline Preconditions

- Built `flick` binary (`target/e2e/flick` or `$FLICK_BIN`) with `FLICK_STD_PATH="$PWD/packages/std"`.
- `.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py doctor` returns exit code `0` and `"ok": true`.
- For non-VM backend TUI checks (`--target js`), `node` and `backends/js/package/component.wasm` must be available.

## Driving Conventions

- Always drive full-screen TUI views (`:tui`, `:bc`, `:debug <expr>`, `:tui <expr>`) through `.cursor/skills/verify-flick-repl-debugger/scripts/repl-tui.py run`.
- Assert `in_alt: true` when inside any TUI view and `in_alt: false` plus visible `flick>` prompt after pressing `q` or `e`.
- Because `tachyonfx` animations redraw continuously (~60fps), wait on visible text patterns via `wait_screen` or brief bounded `sleep` (200–400ms) rather than waiting for output silence.

## Proof and Skip Reporting

- Capture rendered screen frames with `--evidence /opt/cursor/artifacts/repl-verification/<name>.json`.
- Report every feature as **PASS**, **FAIL (product bug)**, or **SKIP (unmet precondition)** with exact evidence paths. Never weaken assertions to hide product defects.

## Feature Entry Contract

Each feature file in this directory contains exactly four H2 sections in order:
1. `Sub-features`
2. `How to get to it (user POV)`
3. `Driving it with repl-tui.py`
4. `Gotchas`

## Features Index

- [tui-inspector.md](tui-inspector.md) — `:tui` 4-tab inspector (`Session`, `Symbols`, `Bytecode`, `Jobs`), nested `:bc` launch, narrow resize, and non-VM backend behavior.
- [bytecode-browser.md](bytecode-browser.md) — Interactive `:bc` browser (`Code`/`Pools`/`Metrics`/`Text`, `a` scope, `r` profile, `/` find, `e` edit handoff).
- [tui-debugger.md](tui-debugger.md) — Stepped Engine TUI debugger (`:debug <expr>` / `:tui <expr>`), panes, stepping, defects, mid-abort cleanup, and error cases.
- [cli-breakpoints.md](cli-breakpoints.md) — CLI breakpoints (`:break fn|file:line|op|error`), `:step`/`:next`/`:finish`/`:continue`/`:abort`, `:stack`/`--handlers`, `:frame`, `:locals`, in-frame eval, and paused-session guards.
