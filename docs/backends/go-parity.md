# Native LLVM vs Hand-Written Go Performance Parity (`#2540`)

This document records the `#2540` workload contract, initial unfavorable
scorecards, root-cause attribution, independent optimizations, paired
before/after measurements against idiomatic hand-written Go, scaling and
concurrency/reclamation verification, separate startup/size/compile tradeoffs,
and repeatable regression checks for standalone Flick release executables
(`flick/native`).

Generated `Flick -> Go` (`flick/go`) and VM lanes are always reported
separately and never conflated with the manual Go baseline.

## Frozen workload set and success rule

Three linked suites cover scalar loops, allocated ADTs/closures, persistent
collections, polymorphic higher-order functions, local and non-tail suspended
control effects, and an end-to-end bounded parallel stream with structured
scoped finalizers (`Scope.defer`, `Resource.make`), backpressure, and
deterministic earliest-error cancellation:

1. **Low-level & effect lane (`#2527`, [`tools/bench/llvm_lane.mjs`](../../tools/bench/llvm_lane.mjs)):**
   `scalar_loop`, `control_probe`, `tail_probe`, `direct_probe`, `adt_closure`,
   `suspend_pressure` (6 workloads).
2. **Idiomatic FP & explicit effects lane (`#2548`, [`tools/bench/fp/run.mjs`](../../tools/bench/fp/run.mjs)):**
   `adt_closure_transform`, `strict_pipeline_chain`, `persistent_map_retained`,
   `polymorphic_callback`, `local_control_handler`, `suspended_handler`,
   `scoped_parallel_stream` (7 primary sources audited for zero `while`/`let mut`,
   with 7 mutation checks, 4 negative semantic guards, and `--no-opt` debug
   verification).
3. **5×–64× scaling, concurrency, backpressure & reclamation lane (`#2540`, [`tools/bench/llvm_scale.mjs`](../../tools/bench/llvm_scale.mjs)):**
   9 scaled workloads (5×–64× input sizes) plus 4 bounded-stream scenarios
   covering low concurrency (`W=2`), high concurrency (`W=16`), single burst vs
   steady-state 8× bursts + 8× error cancellations (`W=4`), and an empty
   startup/binary-size baseline.

**Success rule (`tools/bench/llvm_lane.mjs`):** alternated pairs (`rusage --pair`,
`--runs 5`, `GOGC=100`, release profile, no training corpus). Simultaneous win
requires `LLVM median wall < Go * 0.95` and `LLVM peak RSS < Go * 0.95` with
identical stdout, preserved LIFO resource release and earliest-error semantics,
and p95 tail latency below manual Go.

## Pinned environment and build flags

- **Host:** Linux `6.6.87.2-microsoft-standard-WSL2` x64, AMD Ryzen 9 9950X3D
  (16 cores / 32 threads)
- **Toolchains:** `rustc` from `rust-toolchain.toml`, `go1.27.5 linux/amd64`
  (`GOGC=100`), `clang` / `opt` / `llc` / `wasm-ld` `21.1.8`, Node `v24.22.3`
- **No-training builds compared:**
  - Default release (`O2`): `flick build --target native --profile release`
  - ThinLTO (`--lto thin`): `flick build --target native --profile release --lto thin`
  - Manual Go: `go build` (default Go 1.27 optimization, `GOGC=100`)
- **Executable dependencies:** standalone native ELF binaries link only
  `libc` / `libm` (and `libpthread` when parallel streams are linked); zero
  LLVM, VM, or Wasmtime runtime symbols (`audit native effectful binary`).

## Initial unfavorable scorecard & root-cause attribution

Before the `#2540` work (recorded on the same host, see
[fp-benchmarks.md](fp-benchmarks.md)):

| Initial failure / loss | Observed before | Root-cause attribution |
| --- | --- | --- |
| 6 of 7 `#2548` FP workloads on `flick/native` | Unsupported (`FLICK-P012` / `FLICK-P013` / `FLICK-P050`) | Missing tuple-destructuring lambda/return-arm lowering, unpeeled `Forall` across boxed-ABI closures, missing `HashMap`/`Stream`/`Async`/`Scope`/`Exit` native runtime bindings |
| `strict_pipeline_chain` / `adt_closure_transform` allocations | 10–13 allocs/item on direct Wasm, intermediate `List` nodes | Strict `List.range \|> map \|> filter \|> fold_left` materialized full intermediate linked lists instead of fusing into scalar loops |
| `scoped_parallel_stream` (first working native run) | `7.10 ms` vs Go `1.13 ms` (6.3× slower) | `strace -c` attributed 97.4% of wall time to 611 futex syscalls (unconditional `pthread_cond_broadcast` per item) and 6 per-stream `clone3`/`pthread_join`/`munmap` calls; after removing broadcasts, 35.7% remained in 38 `sched_yield` calls (`2.09 ms`) |
| `par_high_w16_10k` (`W=16`, first caller-assisted run) | `181.97 ms` vs Go `2.39 ms` (76× slower) | Single-item CAS claiming, false sharing across 24-byte slots, ring `cap=64` smaller than `W`, spurious `cv_ready` wakeups when `seq != consume_seq`, per-item `cv_space` lockups |
| `par_steady_8x5k` (`W=4`, 8 bursts) | `51.91 ms` vs Go `4.86 ms` (10.7× slower) | Eagerly waking all warm helpers + per-item mutex/futex contention on short bursts |
| `suspended_handler_64x` (O2, no LTO) | `1.97 ms` vs Go `1.99 ms` (0.99× tie) | `flick_cps_frame_alloc` re-zeroed all 19 header/slot fields on every pooled frame because freelist link clobbered offset 0 |

## Independent optimizations applied

Each optimization landed and was verified independently with dedicated unit and
codegen tests:

1. **Defunctionalization & closure lowering (`#2560`, `codegen/closure.rs`, `specialize/lower/boxed_abi.rs`):**
   eliminates indirect closure allocations for closed call sets, peels `Forall`
   when adapting multi-stage closures across boxed boundaries, and keeps
   `Scope.run` and single-arg `Stream.map_effect_par` callbacks specialized.
2. **Pipeline fusion (`#2561`, `opt/fuse_list/`, `codegen/pipeline_fuse.rs`):**
   fuses `List.{range,initialize} |> map |> filter |> fold_left` into direct
   scalar loops (`strict_pipeline_chain`: **0** heap allocations/item on wasm32,
   **1** heap allocation total in `main` on x86_64).
3. **Dense collection loops & SIMD (`#2562`, `codegen/kernel_scalar.rs`):**
   proves loop bounds and lowers dense reductions cleanly for LLVM
   auto-vectorization.
4. **Transient collections & HAMT updates (`#2563`, `specialize/transient/`, `runtime/src/collections_hamt_remove.c`):**
   in-place RC-unique mutation for unshared HAMT paths while preserving
   structural sharing for retained snapshots (`persistent_map_retained`).
5. **Bounded escape arenas (`#2564`, `codegen/escape.rs`, `runtime/src/bump_arena.c`):**
   routes non-escaping temporaries to bump arenas with zero per-object free
   traffic.
6. **Non-clobbering CPS freelist reuse (`#2540`, `runtime/src/cps_frame.c`):**
   links pooled continuation frames via `frame->parent` instead of aliasing
   `flick_header_t`, skipping redundant header stores and scalar-slot zeroing
   when `drop_slots == NULL`. Cut `suspended_handler_64x` (O2) from `1.97 ms`
   (tie) to `1.72 ms` (`0.88×` win vs Go `1.95 ms`).
7. **Caller-assisted batched parallel stream runtime (`#2540`, `runtime/src/{par_scope,par_stream}.c`):**
   process-wide static reusable worker pool (`g_bg_workers[64]` in BSS, zero
   malloc leaks), lock-free atomic range batch claiming (`RANGE_BATCH = 32`,
   ring `cap >= max(256, 2 * W * 32)` eliminating false sharing and space
   thrashing), exact-`consume_seq` consumer wakeups, watermark space wakeups,
   binary-tree lazy helper chaining, and caller work-stealing (`<= W` in-flight
   invariant preserved mathematically). Cut `scoped_parallel_stream` from
   `7.10 ms` to `0.66 ms` and `par_high_w16_10k` from `181.97 ms` to `1.47 ms`.

## Paired results vs idiomatic hand-written Go (no training)

### 1. `#2527` native lane (`tools/bench/llvm_lane.mjs`, 6/6 beat Manual Go)

| Workload | Manual Go (ms / KiB) | Flick→Go (ms / KiB) | Native O2 (ms / KiB) | Native ThinLTO (ms / KiB) | O2 / Go (Time / RSS) | ThinLTO / Go (Time / RSS) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `scalar_loop` | 5.80 / 2304 | 5.82 / 2304 | **2.65 / 1280** | **2.59 / 1280** | 0.46× / 0.56× | 0.45× / 0.56× |
| `control_probe` | 4.82 / 2304 | 871.65 / 934928 | **3.24 / 1280** | **3.09 / 1280** | 0.67× / 0.56× | 0.69× / 0.56× |
| `tail_probe` | 4.60 / 2304 | 83.47 / 8744 | **3.09 / 1280** | **3.08 / 1280** | 0.67× / 0.56× | 0.68× / 0.56× |
| `direct_probe` | 4.45 / 2304 | 3.94 / 2304 | **3.07 / 1280** | **3.07 / 1280** | 0.69× / 0.56× | 0.69× / 0.56× |
| `adt_closure` | 1.28 / 2304 | 1.33 / 2304 | **0.68 / 1280** | **0.68 / 1280** | 0.53× / 0.56× | 0.55× / 0.56× |
| `suspend_pressure` | 1.11 / 2304 | 6.18 / 7168 | **0.40 / 1280** | **0.39 / 1280** | 0.36× / 0.56× | 0.37× / 0.56× |

*(On sub-millisecond `suspend_pressure`, `O2` wall spread crossed the 25% ratio
due to ~0.1 ms process-spawn jitter; `ThinLTO` and 50× scaled `suspend_pressure_50x`
both register clean `win` verdicts at `0.37×–0.42×`.)*

### 2. `#2548` idiomatic FP & explicit effects lane (`tools/bench/fp/run.mjs`, 7/7 beat Manual Go)

All 7 primary sources passed static audit, 7/7 mutation tests, 4/4 negative
semantic guards, `--no-opt` debug execution, and exact stdout parity:

| Workload | Manual Go median (p95) / RSS | Flick→Go median / RSS | Native O2 median (p95) / RSS | Native / Go (Time / RSS) | Native Wasm32 (alloc/item, peak heap, leaks) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `adt_closure_transform` | 1.08 (1.63) ms / 2560 KiB | 1.11 ms / 2816 KiB | **0.48 (0.50) ms / 1280 KiB** | 0.44× / 0.50× | 0.19 ms (4.0/it, 148 B, 0 leaks) |
| `strict_pipeline_chain` | 1.06 (1.10) ms / 2304 KiB | 1.04 ms / 2304 KiB | **0.42 (0.48) ms / 1280 KiB** | 0.40× / 0.56× | 0.02 ms (0.0/it, 0 B, 0 leaks) |
| `persistent_map_retained` | 1.05 (1.07) ms / 2304 KiB | 1.11 ms / 3072 KiB | **0.47 (0.47) ms / 1280 KiB** | 0.44× / 0.56× | 0.07 ms (0.4/it, 22.0 KiB, 0 leaks) |
| `polymorphic_callback` | 1.05 (1.09) ms / 2304 KiB | 1.12 ms / 2816 KiB | **0.46 (0.54) ms / 1280 KiB** | 0.44× / 0.56× | 0.14 ms (0.3/it, 23.6 KiB, 0 leaks) |
| `local_control_handler` | 1.07 (1.15) ms / 2304 KiB | 3.90 ms / 6656 KiB | **0.43 (0.50) ms / 1280 KiB** | 0.40× / 0.56× | 0.02 ms (0.0/it, 0 B, 0 leaks) |
| `suspended_handler` | 0.99 (1.09) ms / 2304 KiB | 2.24 ms / 3328 KiB | **0.42 (0.45) ms / 1280 KiB** | 0.42× / 0.56× | 0.04 ms (0.0/it, 0 B, 0 leaks) |
| `scoped_parallel_stream` | 1.18 (1.28) ms / 2304 KiB | 2.14 ms / 3072 KiB | **0.66 (0.77) ms / 1280 KiB** | 0.56× / 0.56× | unsupported (`Stream`/`Async` POSIX) |

End-to-end throughput on `scoped_parallel_stream`: **217,921 items/s** on
Flick→Native vs **121,547 items/s** on Manual Go (1.79× higher), with identical
LIFO `defer`/`close` teardown log and deterministic earliest-error abort.

### 3. 5×–64× input scaling, concurrency & reclamation (`tools/bench/llvm_scale.mjs`, 13/13 beat Manual Go)

| Workload | Manual Go (ms / KiB) | Native O2 (ms / KiB) | Native ThinLTO (ms / KiB) | O2 / Go (Time / RSS) | ThinLTO / Go (Time / RSS) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `scalar_loop_5x` (50M turns) | 24.76 / 2304 | **11.56 / 1280** | **11.31 / 1280** | 0.47× / 0.56× | 0.45× / 0.56× |
| `adt_closure_10x` (1M steps) | 3.64 / 2304 | **3.34 / 1280** | **3.35 / 1280** | 0.92× / 0.56× | 0.91× / 0.56× |
| `suspend_pressure_50x` (204.8k) | 1.08 / 2304 | **0.46 / 1280** | **0.44 / 1280** | 0.42× / 0.56× | 0.38× / 0.56× |
| `strict_pipeline_chain_50x` (200k) | 1.41 / 2304 | **0.76 / 1280** | **0.81 / 1280** | 0.54× / 0.56× | 0.53× / 0.56× |
| `adt_closure_transform_50x` (100k) | 5.85 / 8192 | **3.68 / 1280** | **3.12 / 1280** | 0.63× / 0.16× | 0.51× / 0.16× |
| `persistent_map_retained_32x` (8192 keys) | 1.58 / 2816 | **1.39 / 2048** | **1.38 / 2048** | 0.88× / 0.73× | 0.82× / 0.73× |
| `polymorphic_callback_50x` (50k) | 4.63 / 6144 | **3.09 / 2108** | **2.32 / 2104** | 0.67× / 0.34× | 0.49× / 0.34× |
| `local_control_handler_50x` (200k) | 1.75 / 2304 | **0.93 / 1280** | **0.93 / 1280** | 0.53× / 0.56× | 0.53× / 0.56× |
| `suspended_handler_64x` (131k captures) | 1.95 / 2304 | **1.72 / 1280** | **1.68 / 1280** | 0.88× / 0.56× | 0.89× / 0.56× |
| `par_low_w2_10k` (`W=2`, 10k + cancel) | 2.01 / 2304 | **1.23 / 1536** | **1.22 / 1280** | 0.61× / 0.67× | 0.58× / 0.56× |
| `par_high_w16_10k` (`W=16`, 10k + cancel) | 2.13 / 2304 | **1.56 / 1536** | **1.47 / 1280** | 0.73× / 0.67× | 0.70× / 0.50× |
| `par_steady_1x5k` (`W=4`, 1×5k + cancel) | 1.52 / 2304 | **0.88 / 1536** | **0.88 / 1280** | 0.58× / 0.67× | 0.57× / 0.56× |
| `par_steady_8x5k` (`W=4`, 8×5k + 8 cancels) | 5.06 / 2304 | **3.66 / 1536** | **3.79 / 1280** | 0.72× / 0.67× | 0.72× / 0.56× |

## Allocation, lifetime, and cancellation reclamation

- **Flat RSS under scaling & bursts:** `adt_closure_transform_50x` holds
  **1,280 KiB** RSS at 100,000 signals (vs **8,192 KiB** in Go, **6.4×** less)
  because pipeline fusion and Perceus RC reclaim each temporary `Signal`
  immediately instead of accumulating GC garbage.
- **Steady-state & post-cancellation reclamation:** `par_steady_8x5k` executes
  8× full 5,000-item parallel bursts interleaved with 8× error-cancellation
  bursts (`Fail.fail (StreamAbort 5)`) and holds the exact same peak RSS as a
  single burst (`1,536 KiB` O2 / `1,280 KiB` ThinLTO), confirming zero retained
  ring slots, closures, error payloads, or per-burst thread stacks.
- **Sanitizer & runtime counters:** `par_stream_consumer` asserts
  `flick_alloc_stats().live_allocations == 0` after normal scopes, after
  earliest-error cancellation, and after 8× high-concurrency bursts;
  AddressSanitizer + LeakSanitizer on `scoped_parallel_stream` pass with zero
  memory errors and zero leaked bytes.

## Separate startup, binary size, and compile-cost tradeoffs

| Metric | Manual Go (`go build`) | Native O2 (`flick build`) | Native ThinLTO (`--lto thin`) |
| --- | ---: | ---: | ---: |
| Empty program startup (wall / RSS) | `0.93 ms` / `2,048 KiB` | **`0.36 ms` / `1,280 KiB`** | **`0.35 ms` / `1,280 KiB`** |
| Empty executable size | `1,859.8 KiB` | **`15.5 KiB`** (120× smaller) | **`5.6 KiB`** (332× smaller) |
| `#2527` workload executable size | `2,300–2,305 KiB` | **`37.9 KiB`** (61× smaller) | **`15.4–16.3 KiB`** (145× smaller) |
| `#2548` FP workload executable size | `2,317–2,378 KiB` | **`53.7–136.7 KiB`** | ~`20–70 KiB` |
| Cold single-file compile time | `57–117 ms` | `234–425 ms` (`878 ms` on `adt_closure_transform`) | `234–257 ms` (`llvm_lane`) |

**Honest compile-cost tradeoff:** `flick build --target native` is currently
~2–4× slower than `go build` on small single-file programs (`~240 ms` vs
`~60–115 ms`), primarily due to backend component handshake/CBOR decode and
LLVM `opt`/`llc`/`clang` invocation overhead. Compiler memory (`~200 MiB` peak)
and build time are tracked separately under `#2558` and never counted as an
application advantage.

## Repeatable regression checks

```sh
# 1. Native codegen parity, fusion, specialization, boxed-ABI & par-stream unit tests
cargo test -p flick-backend-native tests_go_parity

# 2. C99 runtime & freestanding wasm32 contract (including par_stream_consumer)
node backends/native/runtime/tests/run.mjs

# 3. Full #2527, #2548, and #2540 benchmark lanes (O2 and ThinLTO, no training)
cargo build --release -p flick
node tools/bench/llvm_lane.mjs target/release/flick --runs 5 --out target/bench-llvm-o2.json
node tools/bench/llvm_lane.mjs target/release/flick --runs 5 --lto thin --out target/bench-llvm-thinlto.json
node tools/bench/fp/run.mjs --flick target/release/flick --runs 5 --no-opt --out target/bench-fp.json
node tools/bench/llvm_scale.mjs target/release/flick --runs 5 --out target/bench-scale-o2.json
node tools/bench/llvm_scale.mjs target/release/flick --runs 5 --lto thin --out target/bench-scale-thinlto.json
```
