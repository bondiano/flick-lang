---
name: verify-flick-repl-editors
description: Verify the Flick REPL editor clients (`editors/vscode/` and `editors/emacs/`), 3-way phrase extractor parity (Rust `phraseAt` vs JS vs Elisp), and Browser Web REPL command/codec modules (`docs/src/repl/`).
---

# Verify Flick REPL Editor Clients & Browser Web REPL Units

This skill verifies the VS Code (`editors/vscode/repl-*.js`) and Emacs (`editors/emacs/flick-repl*.el`) REPL clients end-to-end against a real `flick repl --listen` binary, checks 3-way phrase-extractor parity against Rust `phraseAt`, and validates the Browser Web REPL command/share/value modules (`docs/src/repl/`).

## Launch

Build the `e2e` binary from the repository root:

```bash
FLICK_STD_PATH="$PWD/packages/std" cargo build -p flick --profile e2e --bin flick
```

Required runtimes:
- `node` (v24+ for `node --test` and native TypeScript execution on `docs/src/repl/*.ts`).
- `emacs` (29.1+ with batch ERT support for `editors/emacs/flick-repl-test.el`).
- `FLICK_STD_PATH="$PWD/packages/std"` and `FLICK_BIN="$PWD/target/e2e/flick"` — set automatically by the helper script.

Note on full Browser Web REPL WASM E2E: `docs/src/playground/wasm/{flick_wasm,flick_vm_wasm}.wasm` requires `wasm-pack` + Binaryen `wasm-opt` (version 133); when those build tools are absent, browser WASM execution tests (`docs/test/repl-engine.test.ts`, `repl-wasm-parity.test.ts`, Playwright `docs/e2e/`) must be reported as `SKIP (unmet precondition)` while non-WASM unit/codec checks (`docs/test/repl-commands.test.ts`, `commands.ts`, `share.ts`, `value.ts`) run directly via Node.

## Doctor

Run the editors & web-unit doctor check. It verifies `flick`, `node`, `emacs`, runs the live VS Code REPL suite (7 tests), the live Emacs ERT suite (5 tests), and the Web REPL commands unit suite (4 tests):

```bash
.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py doctor \
  --evidence /opt/cursor/artifacts/repl-verification/04-editors-doctor.json
```

Exit code `0` with `"ok": true` confirms all three live harnesses are healthy.

## Drive

Run individual verification suites or 3-way phrase parity checks:

```bash
# Live VS Code REPL client + protocol tests against target/e2e/flick
.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py vscode \
  --evidence /opt/cursor/artifacts/repl-verification/editors-vscode.json

# Live Emacs ERT REPL client tests against target/e2e/flick
.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py emacs \
  --evidence /opt/cursor/artifacts/repl-verification/editors-emacs.json

# 3-way phrase extractor parity: Rust phraseAt vs VS Code JS vs Emacs Elisp
.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py phrase-parity \
  --evidence /opt/cursor/artifacts/repl-verification/editors-phrase-parity.json

# Browser Web REPL non-WASM unit suite
.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py web-unit \
  --evidence /opt/cursor/artifacts/repl-verification/editors-web-unit.json
```

## Evidence

Save JSON evidence files under `/opt/cursor/artifacts/repl-verification/`. Record full test counts, stdout/stderr, parity comparison tables, and exact repro scripts for any client or serialization defects.

## Cleanup

Remove temporary harness scratch directories:

```bash
.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py cleanup
```

Confirm no stray `flick repl --listen` child processes remain (`ps -ef | grep '[f]lick repl'`).

## Helpers

- `.cursor/skills/verify-flick-repl-editors/scripts/repl-editors.py` — executable Python 3 stdlib-only driver (`doctor`, `vscode`, `emacs`, `phrase-parity`, `web-unit`, `cleanup`).

## Feature Map

See `.cursor/skills/verify-flick-repl-editors/features/README.md` for all editor client and Web REPL verification journeys.
