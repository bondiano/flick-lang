# Warm LLVM Worker Pool and Dynamic DAG Step Scheduler

This document describes the host step scheduler, session-scoped tool
verification, unified resource budget, and warm LLVM worker pool implemented for
`#2557`. It governs how `flick` executes validated `ToolchainStep` DAGs emitted
by `flick/native` (and other host-tool backends) without changing language, IR,
or `flick-model` / Lean semantics.

## Architecture

### 1. Session-scoped verified tool checks

Previously, `execute.rs` called `Tool::recheck()` on every cache-miss step,
re-hashing the full host binary and spawning `<tool> --version` once per step
(over 70 times on a 32-CGU `wide` build).

`ToolSession` (`flick/src/backends/tools_llvm.rs`) shares verified tool handles
across all workers of a build:

- **First use / changed metadata:** Canonicalizes the invocation path, reads
  `fs::metadata`, and computes a SHA-256 digest of the executable before
  executing anything. If the digest mismatches the pin, execution fails closed
  immediately without spawning the binary. Version queries run only when the
  executable was not already verified for that canonical path and invocation by
  `Tool::at` or the checksum-verified persistent `stamps` store.
- **Subsequent steps in the same session:** Compares the canonical path and
  settled live stamp (`size:mtime_ns:inode` from `stamps::of`, extended with
  Unix `ctime_ns` so in-place writes and spoofed mtimes invalidate
  immediately). A matching settled stamp verifies via `canonicalize` + `stat`
  with zero re-hashing and zero `--version` spawns.
- **Fail-closed diagnostics:** Missing or tampered binaries map to
  `execute::Failure::Toolchain` and report `FLICK-P015` (or `FLICK-P029` when
  `go` is missing) in `flick/src/backends/component/outputs.rs`; tool execution
  errors and cancellations keep `FLICK-P050`.

### 2. Dynamic DAG ready-queue scheduler

`flick/src/backends/execute.rs` and `flick/src/backends/llvm_pool/dag.rs`
replace the strict `select_ready_wave` barrier with an event-driven ready queue:

- Steps are prioritized by `(downstream_depth, Reverse(order_rank))`, keeping
  critical-path `llvm-opt*` -> `llvm-llc*` chains ahead of shallower work.
- Ready steps check the `#2556` content-addressed `step_cache` immediately using
  borrowed input slices (zero byte copies on cache hits) and unlock dependents
  inline without touching a worker thread.
- As soon as any upstream step completes, its dependents become eligible
  immediately without waiting for slower sibling CGUs.
- Outputs are assembled in exact canonical `order` sequence after all steps
  succeed, enforcing the cumulative `EXECUTABLE_CACHE_BYTES` budget
  deterministically; concurrent failures select the lowest `order_rank` error
  deterministically across worker counts.

### 3. Unified CPU and memory admission budget

`ResourceBudget` (`flick/src/backends/llvm_pool/budget.rs`) enforces a single
concurrency and memory ceiling across outer compilation, LLVM steps, and
multi-threaded links (`ThinLTO` / `LLD`):

- Link steps parse `-Wl,--thinlto-jobs=N`, `-Wl,--threads=N`, and
  `--threads=N` from their arguments and reserve `N.clamp(1, max_workers)` CPU
  slots plus elevated memory weight so outer workers and internal linker threads
  never oversubscribe.
- Memory pressure bounds concurrent heavy LLVM jobs against a host-derived
  ceiling (70% of Linux `/proc/meminfo` `MemAvailable`, clamped to
  `[512 MiB, 32768 MiB]`, or `FLICK_LLVM_MEM_MB`).
- Forward progress is guaranteed: an idle budget (`active_jobs == 0`) always
  admits the highest-priority ready job, preventing deadlock under tight caps.

### 4. Warm `LlvmStepPool` and fused `opt | llc` pipe transport

`LlvmStepPool` (`flick/src/backends/llvm_pool.rs`, `exec.rs`, `fused.rs`) keeps
bounded reusable worker threads and private (`0o700`) scratch roots:

- **Fused `opt | llc` execution:** When an `llvm-opt*` step misses `step_cache`
  and feeds a matching `llvm-llc*` step (`opt` -> single `.bc` -> `llc` ->
  single `.o`, no host `reads`, no `..` arguments), both processes spawn
  concurrently in separate Unix process groups: `opt` reads its `.ll` file
  (preserving exact `source_filename` and line numbers in diagnostics) and
  streams bitcode to `-o -`, while a bounded in-memory tee pipes bitcode into
  `llc - -o -`. Both individual `#2556` `step_cache` entries (`opt` `.bc` and
  `llc` `.o`) are populated with byte-for-byte identical keys and payloads.
  Standalone `llvm-opt*` and `llvm-llc*` steps similarly use bounded stdio pipes
  when eligible. `--ir-only` emits zero steps and remains untouched.
- **Fresh fallback & threshold:** Setting `FLICK_FRESH_TOOLS=1` disables warm
  scratch workspaces and pipe fusion, running every step fresh in
  `Beside::new(out)`. Small builds below `pool_threshold` (default `2`) or with
  `max_workers == 1` execute inline without spawning pool threads.
- **Isolation, cancellation, stale-reply rejection, and crash recovery:**
  - Each job runs in a unique `0o700` subdirectory (`job-<epoch>-<job_id>-<seq>`)
    removed unconditionally on `Drop`; non-LLVM steps and steps with `reads` or
    `..` arguments run in `Beside::new(out)`.
  - Every submitted job carries a monotonic `JobToken { build_epoch, job_id }`.
    Replies from older epochs or unknown job IDs are rejected and discarded.
  - External cancellation or sibling failure sets a shared `abort` flag, stops
    every child process group (`SIGTERM`, then `SIGKILL` after 2 s), and awaits
    strict worker quiescence before returning, publishing no cache entries.
  - An RAII `ActiveJobGuard` reports worker panics as `WorkerEvent::Fault`; the
    coordinator joins the dead thread, wipes its scratch root, increments worker
    generation, and respawns a clean replacement worker. Workers also recycle
    after errors or `256` completed jobs.

## Environment controls

| Variable | Default | Purpose |
| --- | --- | --- |
| `FLICK_MAX_JOBS` | `min(available_parallelism, 8)` (clamped `1..=32`) | Unified CPU slot cap for the DAG scheduler and `LlvmStepPool`. Propagated by `tools/perf/build-pairs/run.mjs` alongside `GOMAXPROCS` and `RAYON_NUM_THREADS`. |
| `FLICK_LLVM_MEM_MB` | 70% of Linux `MemAvailable` (`512..=32768`, fallback `4096`) | Resident memory admission ceiling (MiB) across concurrent LLVM/link steps. |
| `FLICK_LLVM_POOL_THRESHOLD` | `2` | Minimum step count required to engage warm pool workers and fused piped transport. |
| `FLICK_FRESH_TOOLS` | unset (`false`) | Set to `1` or `true` to bypass warm scratch roots and `opt \| llc` pipe fusion and execute fresh unfused processes beside the output directory. |

## Measurements

Recorded on `2026-12-27` on `linux/x64` (`AMD Ryzen 9 9950X3D`, 32 logical
CPUs, `jobs=4`, Go `1.27.5`, LLVM/Clang `21.1.8`, release profile).

### 1. Isolated `wide` (32 CGUs, 72 external steps) scaling and ablation

Alternating 3-round cold-step-cache measurement of `backend external tool steps`
with pre-warmed Wasmtime cache (`FLICK_MAX_JOBS=1,2,4` warm pool vs
`FLICK_FRESH_TOOLS=1`, ambient host load average `75.7`):

| Configuration | `backend external tool steps` median (all 3 rounds) | `Emitting backend output` median | Relative to `warm-pool-j1` |
| --- | ---: | ---: | ---: |
| `warm-pool-j1` (`FLICK_MAX_JOBS=1`) | `2707.1 ms` (`3526.3`, `2707.1`, `2457.2`) | `3064.9 ms` | `1.00x` |
| `warm-pool-j2` (`FLICK_MAX_JOBS=2`) | `1772.9 ms` (`1772.9`, `2076.7`, `1763.1`) | `2086.3 ms` | `1.53x` faster |
| `warm-pool-j4` (`FLICK_MAX_JOBS=4`, default) | `1038.3 ms` (`1038.3`, `1217.3`, `1027.7`) | `1381.8 ms` | `2.61x` faster (`-20%` vs fresh `j4`) |
| `fresh-tools-j4` (`FLICK_MAX_JOBS=4 FLICK_FRESH_TOOLS=1`) | `1296.3 ms` (`1428.1`, `1296.3`, `1247.9`) | `1692.5 ms` | `2.09x` faster |

### 2. Paired `build-pairs` (`small`, `wide`, 3 rounds, `jobs=4`)

Reproduce:

```sh
node tools/perf/build-pairs/run.mjs --flick target/release/flick --rounds 3 --only small,wide
```

Note: ambient host CPU contention rose ~2.2x–3.5x between the baseline and
post-change runs (visible in Go wall time: e.g. `wide/cold` Go rose from
`2312.8 ms` to `5168.1 ms`, `small/body` Go rose from `101.1 ms` to `360.4 ms`),
so paired `Flick/Go` wall ratios and `Emitting backend output` stage times are
the apples-to-apples comparison:

| Workload / Scenario | Before Flick Wall / Go Wall (Ratio) | After Flick Wall / Go Wall (Ratio) | Before `emit` | After `emit` | `#2556` obj hit/miss |
| --- | --- | --- | ---: | ---: | ---: |
| `small / cold` | `10789.8 / 3160.3 ms` (`2.27x`) | `15281.2 / 8113.1 ms` (`1.80x`) | `545.2 ms` | `1044.9 ms` | `0 / 9` |
| `small / warm-deps` | `241.7 / 106.0 ms` (`2.05x`) | `1274.7 / 468.8 ms` (`1.68x`) | `176.0 ms` | `889.7 ms` | `9 / 0` |
| `small / noop` | `11.4 / 35.1 ms` (`0.32x`) | `40.8 / 161.7 ms` (`0.34x`) | — | — | — |
| `small / comment` | `210.7 / 33.9 ms` (`5.93x`) | `862.7 / 210.8 ms` (`4.09x`) | `134.7 ms` | `590.1 ms` | `9 / 0` |
| `small / body` | `365.4 / 101.1 ms` (`3.49x`) | `1078.6 / 360.4 ms` (`2.59x`) | `286.4 ms` | `745.2 ms` | `7 / 2` |
| `small / signature-effect` | `364.9 / 101.4 ms` (`3.60x`) | `970.1 / 506.4 ms` (`2.40x`) | `280.1 ms` | `705.7 ms` | `5 / 4` |
| `small / dep-edit` | `489.2 / 107.2 ms` (`4.32x`) | `845.4 / 277.2 ms` (`3.76x`) | `378.4 ms` | `502.6 ms` | `7 / 2` |
| `wide / cold` | `6225.8 / 2312.8 ms` (`2.65x`) | `12902.5 / 5168.1 ms` (`2.13x`) | `874.3 ms` | `765.5 ms` | `0 / 71` |
| `wide / warm-deps` | `317.7 / 108.1 ms` (`2.42x`) | `448.9 / 164.4 ms` (`2.67x`) | `189.0 ms` | `208.9 ms` | `71 / 0` |
| `wide / noop` | `13.9 / 35.0 ms` (`0.36x`) | `34.5 / 49.7 ms` (`0.42x`) | — | — | — |
| `wide / comment` | `250.8 / 33.8 ms` (`8.07x`) | `364.1 / 68.2 ms` (`5.34x`) | `152.6 ms` | `220.5 ms` | `71 / 0` |
| `wide / body` | `408.9 / 112.6 ms` (`3.38x`) | `542.3 / 160.7 ms` (`4.86x`) | `307.7 ms` | `367.4 ms` | `69 / 2` |
| `wide / signature-effect` | `581.5 / 133.2 ms` (`3.58x`) | `848.1 / 291.0 ms` (`2.64x`) | `472.5 ms` | `436.7 ms` | `67 / 4` |
| `wide / dep-edit` | `522.6 / 241.4 ms` (`2.25x`) | `1882.5 / 532.4 ms` (`3.87x`) | `326.3 ms` | `1279.0 ms` | `69 / 2` |

Despite 2.2x higher host load during the post-change `wide / cold` run,
`Emitting backend output` dropped from `874.3 ms` to `765.5 ms` (`-12.4%`
absolute, `-20%` paired Flick/Go ratio from `2.65x` to `2.13x`), and
`wide / signature-effect` `emit` dropped from `472.5 ms` to `436.7 ms` (`3.58x`
to `2.64x`).

## Verification

- `cargo fmt --all -- --check`
- `cargo clippy -p flick --all-targets -- -D warnings`
- `cargo test -p flick --bin flick backends::` (covers settled-stamp `recheck`
  and tamper/missing detection, unified CPU/memory budget, no-wave-barrier DAG
  scheduling, deterministic `.bc`/`.o`/executable outputs across worker counts
  `1`, `2`, `4` and `FLICK_FRESH_TOOLS=1`, cross-cache interoperability,
  alternating incompatible projects, malformed IR, mid-execution cancellation,
  stale-reply rejection, worker panic recovery, and real LLVM multi-CGU builds)
- `cargo test -p flick --test backends`
- `node --test tools/perf/build-pairs/index.test.mjs`
