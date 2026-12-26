# Paired Native Build Benchmark (`flick build --target native` vs `go build`)

Implements the `#2547` paired source-to-executable build comparison harness,
measuring the full cost of producing runnable native executables for idiomatic
Flick and hand-written Go and saving artifact SHA-256 hashes for `#2527`.

## Workloads

All five workloads match useful work, dependency shape, exported boundaries,
and externally observed stdout. Source synthesis runs outside all timers and
records exact file, byte, line, declaration, and package counts for both sides:

- `small`: small CLI executable with a local path dependency (`dep`).
- `wide`: wide module fan-in graph (`--wide-count`, default 32 leaf modules).
- `deep`: linear dependency chain (`--deep-depth`, default 20 modules).
- `generics-effects`: generic ADT transformations (`Box`) + algebraic effect
  handler loop in Flick paired with Go generics + interface handler.
- `scale-100k`: multi-module generated project near 100,000 Flick lines
  (`--scale-lines 100000`) with the exact same logical program in Go.

## Cache & Edit Matrix

Each sample runs in a fresh isolated workspace and isolated caches
(`XDG_CACHE_HOME` / `.flick` / `FLICK_WASMTIME_CACHE_DIR` vs `GOCACHE` /
`GOMODCACHE`), alternating `["flick", "go"]` vs `["go", "flick"]` across
rounds and scenarios:

- `cold`: empty compiler and dependency caches.
- `warm-deps`: clean app build with pre-warmed dependency/tool caches.
- `noop`: exact rebuild with zero source edits.
- `comment`: trailing comment-only noise control (answer unchanged).
- `body`: leaf function body edit (answer changes; verified against a clean build).
- `signature-effect`: exported signature/effect change + caller update.
- `dep-edit`: edit inside the separate `dep` package.

## Anti-Cheat & Honest Verdicts

Every produced binary is validated outside the timer:

1. Flick must invoke `--target native` and emit a genuine native binary
   (ELF / Mach-O / PE header); Flick-to-Go transpilation and VM `.fvm` images
   are refused.
2. Both executables are run independently and checked for exit code `0` and
   exact expected stdout. Incremental edits (`comment`, `body`, `dep-edit`) are
   additionally cross-checked against an independent clean build.
3. Cache state, session mode, and worker count (`GOMAXPROCS` /
   `RAYON_NUM_THREADS`) must match across paired lanes.
4. `report.mjs` classifies rows honestly as `win`, `parity`, `loss`,
   `inconclusive`, `unsupported`, or `invalid` — losses and noisy runs are
   never reported as parity.

## Usage

```sh
# Run unit, anti-cheat, classification, and live paired verification tests:
node --test tools/perf/build-pairs/index.test.mjs

# Run the paired benchmark suite via just (inside an LLVM-enabled shell):
just bench-build-pairs

# Render a Markdown or JSON report from saved raw JSONL samples:
node tools/perf/build-pairs/report.mjs target/build-pairs.jsonl
node tools/perf/build-pairs/report.mjs target/build-pairs.jsonl --json
```
