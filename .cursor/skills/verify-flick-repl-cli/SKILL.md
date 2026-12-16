---
name: verify-flick-repl-cli
description: Verify the Flick native CLI and interactive PTY REPL (`flick repl`), including evaluation, printing, reedline editing, completions, history, effects, background jobs, inspection, code views, backend switching, `:compare`, and `:time`/`:alloc`/`:profile`.
---

# Verify Flick CLI & Interactive PTY REPL

This skill verifies `flick repl` across both non-interactive (`--eval`, piped stdin) and real Linux PTY (`reedline`) sessions.

## Launch

Build the optimized `e2e` binary (fast execution with Rust debug assertions and overflow checks enabled) from the repository root:

```bash
FLICK_STD_PATH="$PWD/packages/std" cargo build -p flick --profile e2e --bin flick
```

Environment variables:
- `FLICK_STD_PATH="$PWD/packages/std"` — standard library path (defaulted automatically by the helper script).
- `FLICK_BIN="$PWD/target/e2e/flick"` — optional override; the helper searches `$FLICK_BIN`, `target/e2e/flick`, `target/release/flick`, and `target/debug/flick`.
- `FLICK_DATA_DIR` / `XDG_CONFIG_HOME` — isolated automatically per invocation in a fresh temp directory unless `--data-dir` / `--config-dir` is supplied.
- `XDG_CACHE_HOME` — intentionally left shared so Wasmtime caches compiled JS/Go backend components instead of recompiling on every run (cold compile takes ~15s; warm runs take <1s).

Startup timeout: allow up to 15 seconds for the first interactive `flick>` prompt on a cold VM/stdlib load, and up to 20 seconds on the first `:backend js` or `:backend go` switch.

## Doctor

Run the health check before any feature journey. It verifies the `flick` binary, `packages/std`, `node`, `go`, `backends/{js,go}/package/component.wasm`, PTY allocation, and a smoke VM evaluation (`1 + 2` -> `3 : Int`):

```bash
.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py doctor \
  --evidence /opt/cursor/artifacts/repl-verification/01-cli-doctor.json
```

Exit code `0` with `"ok": true` confirms readiness. Any failed check exits non-zero and names the missing binary, asset, or smoke failure.

## Drive

All driving goes through `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py`:

- **Non-interactive `--eval` phrases:**
  ```bash
  .cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py eval --no-color \
    --keep-going --evidence <artifact.json> \
    "let x = 41" "x + 1"
  ```
- **Piped stdin (non-TTY):**
  ```bash
  .cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py pipe --no-color \
    --input $':paste\nlet a = 1\nlet b = 2\n:end\na + b\n' \
    --evidence <artifact.json>
  ```
- **Interactive PTY (`reedline` TTY):**
  ```bash
  .cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py pty --no-color \
    --cols 100 --rows 30 \
    --script-json '[{"op":"wait","pattern":"flick>"},{"op":"send","text":"1 + 2\\r"},{"op":"wait","pattern":"3 : Int"},{"op":"snapshot","label":"eval"},{"op":"send","text":":q\\r"}]' \
    --evidence <artifact.json>
  ```
  Supported PTY action ops: `wait` (`pattern`, `timeout`, `fatal`), `mark`, `send` (decodes `\r`, `\n`, `\t`, `\e`, `\xNN`), `send_raw`, `sleep` (`ms`), `resize` (`cols`, `rows`), `signal` (`INT`/`TERM`), `snapshot` (`label`).

Key CLI flags accepted by `eval`, `pipe`, and `pty`: `--target <vm|js|go>`, `--project <path>`, `--timeout-ms <ms>`, `--keep-going`, `--vm-tier <tier>`, `--diagnostics <human|json>`, `--data-dir <dir>`, `--config-dir <dir>`, `--no-color`, `--cwd <dir>`, `--env KEY=VAL`.

## Evidence

Save proof artifacts outside temp scratch directories, for example under `/opt/cursor/artifacts/repl-verification/` (or a caller-specified directory). Every `--evidence <path.json>` file records:
- exact `command`, `cwd`, `returncode`, and `elapsed_ms`;
- full `stdout` and `stderr` (for `eval`/`pipe`) or ANSI-stripped `clean_output`, `steps`, and labeled `snapshots` (for `pty`).

A journey passes only when its expected observable stdout/stderr/snapshot lines and exit codes match; record unexpected failures verbatim with the exact artifact path.

## Cleanup

The harness automatically tears down child process groups (`SIGTERM` -> `SIGKILL`) and removes its per-run temp directories on exit. To sweep any leftover scratch directories after an aborted run:

```bash
.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py cleanup
```

Verify no stray `flick repl` processes remain (`ps -ef | grep '[f]lick repl'`) and confirm saved evidence files under `/opt/cursor/artifacts/` remain intact.

## Helpers

- `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py` — executable Python 3 stdlib-only CLI and PTY driver (`doctor`, `eval`, `pipe`, `pty`, `cleanup`). No external Python packages required.

## Feature Map

See `.cursor/skills/verify-flick-repl-cli/features/README.md` for the full feature index, baseline preconditions, and per-feature verification journeys.
