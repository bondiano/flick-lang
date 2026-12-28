# Idiomatic Functional Programming & Explicit Effects Performance Suite

This document specifies the `#2548` benchmark contract under
[`tools/bench/fp/`](../../tools/bench/fp/), paired with the lower-level LLVM vs
Go native benchmark lane (`#2527`, [`tools/bench/llvm_lane.mjs`](../../tools/bench/llvm_lane.mjs))
and cross-engine semantic oracle (`#2528`, [`tools/backend-conformance/cross_engine.mjs`](../../tools/backend-conformance/cross_engine.mjs)).

## Purpose

Programming style is part of Flick's performance contract. High-level immutable
values, algebraic data types, closures, polymorphic higher-order combinators,
explicit `control` effect handlers, and scoped parallel streams must be measured
directly rather than hand-flattened into imperative `while` loops or mutable
accumulators. Low-level Flick controls exist strictly as separate files to
quantify abstraction overhead and never replace primary sources.

## Running the suite

```sh
just bench-fp
# Or directly with debug usability verification (`--no-opt`):
node --test tools/bench/fp/index.test.mjs
node tools/bench/fp/run.mjs --flick target/debug/flick --runs 3 --no-opt --out target/bench-fp.json
```

`run.mjs` always runs the static anti-cheat auditor and deliberate-omission
mutation suite (`tools/bench/fp/audit.mjs`) plus all 4 negative semantic guard
fixtures before recording any benchmark numbers.

## Frozen workloads (`tools/bench/fp/workloads.json`)

| Workload | Primary FP Source | Abstractions Exercised | Control | Effect Row |
| --- | --- | --- | --- | --- |
| `adt_closure_transform` | `flick/adt_closure_transform.fl` | Recursive ADT (`Signal`), capturing closure, pattern match, `List.{initialize,map,fold_left}` | `control/adt_closure_transform.fl` | pure (`main: {IO}`) |
| `strict_pipeline_chain` | `flick/strict_pipeline_chain.fl` | Strict `List.range \|> List.map \|> List.filter \|> List.fold_left` with intermediate lists | `control/strict_pipeline_chain.fl` | pure (`main: {IO}`) |
| `persistent_map_retained` | `flick/persistent_map_retained.fl` | Persistent `HashMap` updates with retained midpoint snapshot verified unchanged | — | pure (`main: {IO}`) |
| `polymorphic_callback` | `flick/polymorphic_callback.fl` | `forall` higher-order `apply_twice` & `map_and_fold` across `Int`, `Vec2`, `Tagged`, dynamic branches | — | pure (`main: {IO}`) |
| `local_control_handler` | `flick/local_control_handler.fl` | Local `control` effect `Policy`, branched `resume`, `return` arm, and `Halt` abort probe | — | `{Policy}` / `{Halt}` |
| `suspended_handler` | `flick/suspended_handler.fl` | Genuinely non-tail `Trace.step` handler with non-commutative post-resume work and abort cut | — | `{Trace}` |
| `scoped_parallel_stream` | `flick/scoped_parallel_stream.fl` | `scope`, `Resource.make`, `Scope.defer` LIFO release, bounded `Stream.map_effect_par`, typed error teardown | — | `{IO, Async, Scope s; StreamAbort}` |

## Anti-cheat contract & negative fixtures

- **Static source audit (`audit.mjs`):** Primary FP sources must contain zero
  manual `while` loops and zero `let mut` accumulators, and must keep every
  required high-level construct listed in `workloads.json`.
- **Deliberate-omission mutation checks (`index.test.mjs`):** Seven executable
  mutation tests verify that rewriting a primary source into a `while` loop,
  adding `let mut`, skipping a handler, dropping an ADT branch, mutating a
  retained persistent map snapshot, omitting scoped LIFO cleanup, or leaking
  Perceus objects on Wasm fails loudly.
- **Negative semantic fixtures (`tools/bench/fp/negative/`):**
  - `hidden_effect_pure_cb.fl` -> `FLICK-E002` (service effect in pure callback)
  - `illegal_capture.fl` -> `FLICK-G002` (scoped handle captured past `scope`)
  - `leaked_mutable_state.fl` -> `FLICK-G002` (`Local` storage escaping `mut {}`)
  - `invalid_continuation_use.fl` -> `FLICK-G002` + `FLICK-E017` (`resume` escape and `control` in detached child)
- **Unoptimized usability (`--no-opt`):** Every workload is compiled and
  verified under `--profile debug` on VM Reference and `flick/go` (and
  `flick/native` where supported) so ordinary APIs never depend on optimization
  passes for correctness or usability.

## Initial baseline measurements & honest target gaps

Recorded on `2026-12-27` (`Linux 6.6.87.2-microsoft-standard-WSL2 x64`, AMD
Ryzen 9 9950X3D, Go `1.27.5`, Node `v24.22.3`, LLVM/Clang `21.1.8`, debug CLI
`flick 0.5.0`, `--runs 3 --no-opt`, `GOGC=100`):

- **Semantic & contract checks:** 7/7 primary audits clean, 7/7 deliberate
  omission mutations caught, 4/4 negative fixtures rejected with exact codes,
  7/7 `--no-opt` (`--profile debug`) runs passed, and exact stdout parity across
  Manual Go, Flick→Go, VM Reference, VM Engine (off & on), and every supported
  Native / Wasm profile.

| Workload | Manual Go | Flick→Go | VM Ref | VM Engine (on) | Flick→Native (`x86_64`) | Wasm (`wasm/node` export) | Native Wasm32 (`wasm32-node`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `adt_closure_transform` | 17.49 ms / 4096 KiB | 1.66 ms / 3584 KiB | 4992.22 ms / 268564 KiB | 255.84 ms / 148572 KiB | unsupported (`FLICK-P050`) | 1.59 ms (10.0 alloc/item, 0 leaks) | unsupported (`FLICK-P050`) |
| `strict_pipeline_chain` | 1.33 ms / 3584 KiB | 1.55 ms / 3584 KiB | 591.03 ms / 123320 KiB | 221.24 ms / 140048 KiB | unsupported (`FLICK-P012`) | 3.99 ms (13.0 alloc/item, 0 leaks) | unsupported (`FLICK-P012`) |
| `persistent_map_retained` | 16.77 ms / 3840 KiB | 8.33 ms / 3584 KiB | 466.52 ms / 126716 KiB | 385.20 ms / 126452 KiB | unsupported (`FLICK-P012`) | unsupported (`FLICK-P012`) | unsupported (`FLICK-P012`) |
| `polymorphic_callback` | 16.30 ms / 3840 KiB | 15.92 ms / 3584 KiB | 1252.67 ms / 125576 KiB | 639.04 ms / 145080 KiB | unsupported (`FLICK-P050`) | 3.61 ms (9.0 alloc/item, 0 leaks) | unsupported (`FLICK-P050`) |
| `local_control_handler` | 16.12 ms / 3584 KiB | 17.87 ms / 6656 KiB | 1151.91 ms / 125404 KiB | 451.83 ms / 138784 KiB | unsupported (`FLICK-P013`) | unsupported (`FLICK-P012`) | unsupported (`FLICK-P013`) |
| `suspended_handler` | 12.29 ms / 3840 KiB | 13.64 ms / 3584 KiB | 1017.11 ms / 125612 KiB | 446.86 ms / 139740 KiB | **4.09 ms / 3584 KiB** (28 CPS sites) | unsupported (`FLICK-P012`) | **0.26 ms** (0 leaks) |
| `scoped_parallel_stream` | 11.31 ms / 3584 KiB | 12.03 ms / 3584 KiB | 830.21 ms / 127212 KiB | 614.99 ms / 127588 KiB | unsupported (`FLICK-P012`) | unsupported (`FLICK-P012`) | unsupported (`FLICK-P012`) |

Low-level Flick controls ran on both `flick/go` and `flick/native` (`x86_64`):
`control/adt_closure_transform.fl` measured `1.78 ms` (`flick/go`) and
`1.17 ms / 3840 KiB` (`flick/native`); `control/strict_pipeline_chain.fl`
measured `1.57 ms` (`flick/go`) and `0.70 ms / 3840 KiB` (`flick/native`).

### Honest remaining target gaps & expensive abstractions

1. **`flick/native` (`x86_64` and `wasm32-node`):**
   - `strict_pipeline_chain` and `persistent_map_retained` fail lowering on
     tuple-destructuring lambda parameters (`FLICK-P012`: unresolved local `acc` / `ok`).
   - `adt_closure_transform` and `polymorphic_callback` emit LLVM IR rejected by
     `opt` verification on module CGUs (`FLICK-P050`).
   - `local_control_handler` traps in native preflight on a tuple-destructuring
     handler `return` arm (`FLICK-P013`).
   - `scoped_parallel_stream` is refused because `Exit.is_success`, `Stream`,
     and `Async` runtime bindings are not yet lowered on `flick/native` (`FLICK-P012`).
   - `suspended_handler` compiles and runs cleanly on both `x86_64` (`4.09 ms`,
     3× faster than manual Go) and freestanding `wasm32-node` (`0.26 ms`, 0 leaks),
     with 28 selective-CPS frame call sites in LLVM IR.
2. **Direct `flick/wasm` (`wasm/node`):**
   - Core Wasm profiles do not support CLI `Host.raw_stdout_line`; pure
     workloads run via `@export "bench_checksum"` with 0 host imports.
   - `adt_closure_transform` (`10.0 allocs/item`), `strict_pipeline_chain`
     (`13.0 allocs/item`), and `polymorphic_callback` (`9.0 allocs/item`)
     all show zero Perceus in-place reuses (`inPlaceReuses = 0`), highlighting
     intermediate list and closure/ADT allocation overhead as the primary
     optimization targets.
   - `persistent_map_retained` (`Instances.hash_prim`), `local_control_handler`
     (effectful call), `suspended_handler` (`handler`), and
     `scoped_parallel_stream` (`Stream`/`Async`/`Scope`) are explicitly refused
     with `FLICK-P012`.
3. **VM Reference & Engine:**
   - All 7 workloads execute with exact parity, including `HashMap`, non-tail
     continuations, and scoped parallel streams, while VM startup + runtime
     memory (`123–268 MiB` RSS under debug CLI) and recursive ADT traversal on
     Reference remain orders of magnitude slower than compiled Go/Native.

## Post-`#2540` parity measurements (all 7/7 native workloads beat Manual Go)

Recorded on the same host with release CLI (`target/release/flick`, `--runs 5 --no-opt`,
`GOGC=100`, no training corpus; full scaling, concurrency, and startup analysis in
[go-parity.md](go-parity.md)):

| Workload | Manual Go (p95 / RSS) | Flick→Go | VM Ref | VM Engine (on) | Flick→Native (`x86_64`) | Direct Wasm (`wasm/node`) | Native Wasm32 (`wasm32-node`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `adt_closure_transform` | 1.08 ms (1.63) / 2560 KiB | 1.11 ms / 2816 KiB | 43.00 ms / 47868 KiB | 25.29 ms / 48128 KiB | **0.48 ms (0.50) / 1280 KiB** | 1.06 ms (10.0/it, 0 leaks) | **0.19 ms** (4.0/it, 148 B peak, 0 leaks) |
| `strict_pipeline_chain` | 1.06 ms (1.10) / 2304 KiB | 1.04 ms / 2304 KiB | 35.56 ms / 45308 KiB | 24.04 ms / 48900 KiB | **0.42 ms (0.48) / 1280 KiB** | 2.31 ms (13.0/it, 0 leaks) | **0.02 ms** (0.0/it, 0 B peak, 0 leaks) |
| `persistent_map_retained` | 1.05 ms (1.07) / 2304 KiB | 1.11 ms / 3072 KiB | 36.48 ms / 48124 KiB | 31.94 ms / 47360 KiB | **0.47 ms (0.47) / 1280 KiB** | unsupported (`FLICK-P012`) | **0.07 ms** (0.4/it, 22.0 KiB peak, 0 leaks) |
| `polymorphic_callback` | 1.05 ms (1.09) / 2304 KiB | 1.12 ms / 2816 KiB | 55.62 ms / 47612 KiB | 29.05 ms / 50688 KiB | **0.46 ms (0.54) / 1280 KiB** | 1.42 ms (9.0/it, 0 leaks) | **0.14 ms** (0.3/it, 23.6 KiB peak, 0 leaks) |
| `local_control_handler` | 1.07 ms (1.15) / 2304 KiB | 3.90 ms / 6656 KiB | 39.09 ms / 47612 KiB | 26.86 ms / 55296 KiB | **0.43 ms (0.50) / 1280 KiB** | unsupported (`FLICK-P012`) | **0.02 ms** (0.0/it, 0 B peak, 0 leaks) |
| `suspended_handler` | 0.99 ms (1.09) / 2304 KiB | 2.24 ms / 3328 KiB | 31.96 ms / 47100 KiB | 25.57 ms / 48640 KiB | **0.42 ms (0.45) / 1280 KiB** | unsupported (`FLICK-P012`) | **0.04 ms** (0.0/it, 0 B peak, 0 leaks) |
| `scoped_parallel_stream` | 1.18 ms (1.28) / 2304 KiB | 2.14 ms / 3072 KiB | 57.31 ms / 49404 KiB | 54.21 ms / 49412 KiB | **0.66 ms (0.77) / 1280 KiB** | unsupported (`FLICK-P012`) | unsupported (`FLICK-P012`, POSIX threads) |

All 7 native gaps in `tools/bench/fp/workloads.json` and all 6 freestanding
`llvmWasm32` gaps are now closed (`null`), leaving only `scoped_parallel_stream`
explicitly marked unsupported on freestanding `wasm32` (no POSIX threads).
