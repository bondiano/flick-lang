---
name: verify-flick-repl-sessions
description: Verify Flick REPL session management, project loading/reloading/watching, live hotswap and migration (`:redef`, `:migrate`), persistence and VM images (`:save`, `:stash`, `:load`, `:image`), JSON-RPC `--listen`/`--connect` servers, and live VM process `--attach`.
---

# Verify Flick REPL Sessions, Persistence, RPC Server & Live Attach

This skill verifies multi-module project integration, file watching, hot-swapping, session persistence, `flick-repl/0.1` Content-Length JSON-RPC servers (`--listen` / `--connect`), and live VM attach (`flick run --target vm --attach` + `flick repl --attach`).

## Launch

Build the `e2e` binary from the repository root:

```bash
FLICK_STD_PATH="$PWD/packages/std" cargo build -p flick --profile e2e --bin flick
```

Environment variables:
- `FLICK_STD_PATH="$PWD/packages/std"` — defaulted automatically by the helper script.
- `FLICK_BIN="$PWD/target/e2e/flick"` — optional binary override.
- `FLICK_DATA_DIR` / `XDG_CONFIG_HOME` — isolated per run in a fresh temp directory. Keep `XDG_CACHE_HOME` shared so precompiled builtins and backend `.wasm` caches stay warm (<1s startup instead of ~10s).

Startup timeout: allow up to 15 seconds for `--listen` readiness or `flick run --target vm --attach` socket creation.

## Doctor

Run the session/RPC doctor check. It launches `flick repl --listen stdio`, sends Content-Length framed `describe` and `eval` (`2 + 3`) JSON-RPC requests, verifies `flick-repl/0.1` capabilities and `"5"` output, and exits cleanly:

```bash
.cursor/skills/verify-flick-repl-sessions/scripts/repl-rpc.py doctor \
  --evidence /opt/cursor/artifacts/repl-verification/03-rpc-doctor.json
```

Exit code `0` with `"ok": true` confirms Content-Length JSON-RPC framing and engine health.

## Drive

Drive JSON-RPC servers with `.cursor/skills/verify-flick-repl-sessions/scripts/repl-rpc.py`:

```bash
# 1. Framed stdio RPC sequence
.cursor/skills/verify-flick-repl-sessions/scripts/repl-rpc.py rpc-stdio \
  --requests-json '[
    {"method":"describe","params":{}},
    {"method":"eval","params":{"text":"let x = 40"}},
    {"method":"eval","params":{"text":"x + 2"}},
    {"method":"inspect","params":{"kind":"type","target":"x"}}
  ]' \
  --evidence /opt/cursor/artifacts/repl-verification/rpc-stdio.json

# 2. Call an already-running Unix or TCP `--listen` server
.cursor/skills/verify-flick-repl-sessions/scripts/repl-rpc.py rpc-call \
  --endpoint unix:///tmp/demo.sock \
  --requests-json '[{"method":"describe","params":{}}]' \
  --evidence /opt/cursor/artifacts/repl-verification/rpc-call.json
```

For CLI project/hotswap/persistence workflows (`--project`, `:reload`, `:redef`, `:save`, `:stash`, `:image`, `--connect`, `--attach`), invoke `target/e2e/flick repl --color never ...` or `.cursor/skills/verify-flick-repl-cli/scripts/repl-pty.py` directly inside isolated temp directories.

## Evidence

Save JSON evidence bundles under `/opt/cursor/artifacts/repl-verification/`. Record exact request/response frames, broadcast notifications, generated `.fl` / `.fvm` files, `flick check` verification results, socket/token file permissions (`0600`), and process exit codes.

## Cleanup

Stop any spawned `--listen` or `flick run --attach` servers (`SIGTERM`, then `SIGKILL` if needed), remove temporary sockets and project directories, and sweep harness scratch directories:

```bash
.cursor/skills/verify-flick-repl-sessions/scripts/repl-rpc.py cleanup
```

Verify no stray `flick repl --listen` or `flick run --attach` processes remain (`ps -ef | grep '[f]lick '`).

## Helpers

- `.cursor/skills/verify-flick-repl-sessions/scripts/repl-rpc.py` — executable Python 3 stdlib-only JSON-RPC Content-Length harness (`doctor`, `rpc-stdio`, `rpc-call`, `cleanup`) supporting `stdio`, Unix sockets, and `tcp:` / `tcp://` endpoints with bearer token auth.

## Feature Map

See `.cursor/skills/verify-flick-repl-sessions/features/README.md` for all session, persistence, RPC, and attach feature journeys.
