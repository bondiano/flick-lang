# Flick REPL Sessions, RPC & Live Attach — Feature Map

## Baseline Preconditions

- Built `flick` binary (`target/e2e/flick` or `$FLICK_BIN`) with `FLICK_STD_PATH="$PWD/packages/std"`.
- `.cursor/skills/verify-flick-repl-sessions/scripts/repl-rpc.py doctor` returns exit code `0` and `"ok": true`.
- Shared `XDG_CACHE_HOME` preserved so builtins and JS/Go Wasmtime caches stay warm.

## Driving Conventions

- Always create temporary `flick.toml` projects with `schema-version = 1` and `[project]` (`kind = "lib"` or `kind = "app"` + `entry = "..."`; add `[dependencies]\nstd = "0.3.0"` when importing stdlib modules like `Effect` or `Duration`).
- Always pass `--color never` for CLI/connect/attach verification and inspect both `stdout` and `stderr`.
- For `:stash <path>` and `:save <path>`, always pass an absolute path inside a temporary directory (never a bare filename in the repo root).

## Proof and Skip Reporting

- Save structured JSON proof bundles under `/opt/cursor/artifacts/repl-verification/`.
- Report each sub-feature as **PASS**, **FAIL (product bug)**, or **SKIP (unmet precondition)** with exact repro commands and observed output.

## Feature Entry Contract

Each feature file in this directory contains exactly four H2 sections in order:
1. `Sub-features`
2. `How to get to it (user POV)`
3. `Driving it with repl-rpc.py`
4. `Gotchas`

## Features Index

- [projects-and-reload.md](projects-and-reload.md) — `--project`, auto-discovery, `:load <file.fl>`, `:module`, `:reload`, `:reload!`, and `--watch`.
- [hotswap-and-migration.md](hotswap-and-migration.md) — `:redef` values and types, `:set redef-mode hotswap|shadow`, `:migrate`, dependent relinking, and rollback.
- [persistence-and-images.md](persistence-and-images.md) — `:save`, `:stash`, `:load` replay, `:edit`, `:image save`, and `:image load`.
- [listen-and-connect.md](listen-and-connect.md) — `--listen stdio|<sock>|tcp:...`, bearer auth, broadcasts, `--connect` (`--start`, `--status`, `--eval`, `--file --line`, `--eval-file`, `--restart`, `--interrupt`).
- [live-attach.md](live-attach.md) — `flick run --target vm --attach` + `flick repl --attach` over Unix sockets and token-authenticated TCP.
