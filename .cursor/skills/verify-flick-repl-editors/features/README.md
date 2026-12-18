# Flick REPL Editor Clients & Browser Web REPL — Feature Map

## Baseline Preconditions

- Built `flick` binary (`target/e2e/flick` or `$FLICK_BIN`) with `FLICK_STD_PATH="$PWD/packages/std"`.
- `node` (v24+) and `emacs` (29.1+) on `PATH`.
- `.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py doctor` returns exit code `0` and `"ok": true`.
- Full Browser WASM E2E (`docs/test/repl-engine.test.ts`, Playwright `docs/e2e/`) additionally requires prebuilt `docs/src/playground/wasm/{flick_wasm,flick_vm_wasm}.wasm` (`wasm-pack` + Binaryen `wasm-opt`).

## Driving Conventions

- Always invoke editor tests through `.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py` with `--evidence /opt/cursor/artifacts/repl-verification/<name>.json`.
- For edge-case probes against `editors/vscode/repl-client.js` or `editors/emacs/flick-repl.el`, isolate temporary projects under `/tmp` and clean up sessions via `client.dispose()` / `flick-repl--shutdown-session`.

## Proof and Skip Reporting

- Report every sub-feature as **PASS**, **FAIL (product bug)**, or **SKIP (unmet precondition)** citing the exact evidence artifact.

## Feature Entry Contract

Each feature file in this directory contains exactly four H2 sections in order:
1. `Sub-features`
2. `How to get to it (user POV)`
3. `Driving it with repl-editors.py`
4. `Gotchas`

## Features Index

- [vscode-repl-client.md](vscode-repl-client.md) — VS Code `ReplConnection` discovery, `createReplClient` status bar, inline decorations, diagnostics, and concurrency/editing edge cases.
- [emacs-repl-client.md](emacs-repl-client.md) — Emacs `flick-repl-mode`, `*Flick: <project>*` comint buffer, overlays, transport discovery, and multi-project behavior.
- [phrase-extractor-parity.md](phrase-extractor-parity.md) — 3-way phrase extraction and UTF-16 range parity across Rust `phraseAt`, VS Code JS, and Emacs Elisp.
- [web-repl-unit-and-codecs.md](web-repl-unit-and-codecs.md) — Browser Web REPL command scanner, completion filter, gzip URL share codec, and `wireValueToFlickLiteral` serialization.
