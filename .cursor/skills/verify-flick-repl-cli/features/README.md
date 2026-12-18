# Flick CLI & Interactive PTY REPL — Feature Map

## Baseline Preconditions

- Built `flick` binary (`target/e2e/flick` or `$FLICK_BIN`) with `FLICK_STD_PATH="$PWD/packages/std"`.
- `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py doctor` returns exit code `0` and `"ok": true`.
- `node` and `go` installed on `PATH`, with `backends/js/package/component.wasm` and `backends/go/package/component.wasm` present for multi-backend and `:compare` journeys.

## Driving Conventions

- Always run via `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py`.
- Use `--no-color` for deterministic text assertions unless verifying ANSI styling.
- For interactive PTY scripts, wait for the right-prompt timing marker (`vm ·`) or an explicit output line after sending a phrase before issuing the next keystroke, because reedline echoes `flick>` before evaluation completes.
- Isolate state with fresh default temp dirs per run; pass `--data-dir <dir>` only when explicitly verifying cross-session history persistence.

## Proof and Skip Reporting

- Capture every verified run with `--evidence <path.json>` under `/opt/cursor/artifacts/repl-verification/`.
- Report each feature as **PASS**, **FAIL (product bug)**, or **SKIP (unmet precondition)** with exact evidence paths and observed output. Never weaken a journey to mask a failing expectation.

## Feature Entry Contract

Each feature file in this directory contains exactly four H2 sections in order:
1. `Sub-features`
2. `How to get to it (user POV)`
3. `Driving it with repl-pty.py`
4. `Gotchas`

## Features Index

- [evaluation-and-printing.md](evaluation-and-printing.md) — Expressions, declarations, value formatting, `Show`, cycles, limits, stdout spill (`:output`), `:set`, timeout, diagnostics, and `:fix`/`:fix!`.
- [interactive-editing.md](interactive-editing.md) — Welcome banner, multiline editing, `:paste`, Tab completion menu, history persistence/quarantine, vi/emacs modes, Ctrl-C/Ctrl-D.
- [effects-and-jobs.md](effects-and-jobs.md) — `let!`, user effects, `:handle`, `:provide`, `:bg`, `:jobs`, `:kill`, Ctrl-C interruption, and `:rerun`.
- [inspection-and-views.md](inspection-and-views.md) — `:t`, `:k`, `:i`, `:ls`, `:browse`, `:doc`, `:search`, `:js`, `:go`, `:ir`, and non-TTY `:bc`.
- [backends-and-compare.md](backends-and-compare.md) — `:backend`, switching across `vm`/`js`/`go`, `:restart`, plain-data vs lost `let!` recovery, and `:compare`.
- [measurement-and-profiling.md](measurement-and-profiling.md) — `:time`, `:alloc`, and `:profile` (including `--runs`, `--check-leaks`, `--interval`, `--folded`).
