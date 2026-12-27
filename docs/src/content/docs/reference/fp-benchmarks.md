---
title: "FP Performance Suite"
---

Flick treats idiomatic functional programming and explicit effects as part of its performance contract. The suite under `tools/bench/fp/` measures immutable algebraic data types, closures, strict `List` pipelines, persistent `HashMap` snapshots, polymorphic callbacks, local and genuinely suspended `control` handlers, and scoped parallel streams directly—without hand-flattening primary sources into imperative loops.

See [Backends](../backends/) for target profiles, [Effects](../effects/) for `control` and `abort` handlers, [Regions](../regions/) for `scope` and `mut` escape rules, and [Collections](../collections/) for `List` and `HashMap`.

## Workloads

All seven primary workloads live in `tools/bench/fp/flick/` with paired idiomatic manual Go counterparts in `tools/bench/fp/go/` and pinned expectations in `tools/bench/fp/workloads.json`:

| Workload | What it measures | Effect row | Low-level control |
| - | - | - | - |
| `adt_closure_transform` | Recursive ADT transformed by a capturing closure and pattern match over `List` | pure (`main: {IO}`) | `control/adt_closure_transform.fl` |
| `strict_pipeline_chain` | Strict `List.range \|> List.map \|> List.filter \|> List.fold_left` chain | pure (`main: {IO}`) | `control/strict_pipeline_chain.fl` |
| `persistent_map_retained` | Persistent `HashMap` updates with an older midpoint snapshot retained and checked unchanged | pure (`main: {IO}`) | — |
| `polymorphic_callback` | Polymorphic higher-order callbacks instantiated at `Int`, a record, and an ADT with dynamic branches | pure (`main: {IO}`) | — |
| `local_control_handler` | Locally handled `control` effect with branched `resume`, `return` arm, and early-abort probe | `{Policy}` / `{Halt}` | — |
| `suspended_handler` | Genuinely non-tail suspended `control` handler with non-commutative post-resume work and abort cut | `{Trace}` | — |
| `scoped_parallel_stream` | Scoped `Resource.make` and `Scope.defer` LIFO cleanup inside bounded `Stream.map_effect_par` with typed error teardown | `{IO, Async, Scope s; StreamAbort}` | — |

Low-level Flick controls exist only to quantify abstraction overhead alongside the high-level source; they never replace primary workloads.

## Running and verifying

```sh
# Anti-cheat audit, deliberate-omission mutation suite, and manifest checks
node --test tools/bench/fp/index.test.mjs

# Full suite across Manual Go, Flick->Go, VM Reference, VM Engine, Flick->Native, and Wasm profiles
just bench-fp

# Include unoptimized `--profile debug` usability verification
node tools/bench/fp/run.mjs --flick target/release/flick --runs 3 --no-opt --out target/bench-fp.json
```

Each JSON and Markdown report keeps the high-level Flick source paths and contents visible, cross-links the paired LLVM vs Go native lane (`tools/bench/llvm_lane.mjs`), and records compiler work, wall median, p95 tail, peak RSS, throughput, Perceus allocations per item on Wasm profiles, and which source abstraction remained expensive.

## Anti-cheat contract and negative guards

Before measuring, `tools/bench/fp/audit.mjs` enforces two guarantees:

1. **Primary source integrity:** Primary FP sources must not introduce manual `while` loops or `let mut` accumulators and must retain every required high-level abstraction declared in `workloads.json`. An executable mutation suite in `tools/bench/fp/index.test.mjs` verifies that deliberate cheats—rewriting a primary workload into a `while` loop, skipping a handler, dropping an ADT branch, mutating a retained persistent snapshot, omitting scoped LIFO cleanup, or leaking Perceus objects on Wasm—fail loudly.
2. **Compiler semantic guards (`tools/bench/fp/negative/`):** Every run verifies that `flick check` rejects four negative programs with pinned diagnostic codes:
   - `hidden_effect_pure_cb.fl`: hidden service effect in a pure callback (`FLICK-E002`).
   - `illegal_capture.fl`: closure capturing a scoped handle past its `scope` (`FLICK-G002`).
   - `leaked_mutable_state.fl`: `Local` mutable state escaping its `mut {}` region (`FLICK-G002`).
   - `invalid_continuation_use.fl`: `resume` escaping its handler region and `control` used inside a detached `parallel` child (`FLICK-G002`, `FLICK-E017`).

With `--no-opt`, the runner also compiles and executes the workloads under `--profile debug` so ordinary functional and effectful APIs stay usable when optimizations are disabled.

## Current target coverage and remaining gaps

All seven workloads pass with exact independent stdout parity across Manual Go, `flick/go`, VM Reference, and VM Engine (acceleration off and on), as well as `--profile debug` (`--no-opt`). Known remaining gaps on native and Wasm backends are recorded explicitly as `unsupported` rather than hidden or worked around by rewriting primary sources:

| Target | Passing workloads | Honest remaining gaps |
| - | - | - |
| `flick/go`, `flick/vm` (Reference & Engine) | All 7/7 | VM Reference and Engine carry higher runtime RSS and interpreter overhead on recursive ADT and stream workloads compared to compiled executables. |
| `flick/native` (`x86_64-unknown-linux-gnu`) | `suspended_handler` (plus both low-level controls) | Tuple-destructuring lambda parameters (`strict_pipeline_chain`, `persistent_map_retained`: `FLICK-P012`), LLVM IR verification on ADT/list CGUs (`adt_closure_transform`, `polymorphic_callback`: `FLICK-P050`), preflight trap on tuple handler `return` arms (`local_control_handler`: `FLICK-P013`), and `Exit`/`Stream`/`Async` runtime lowering (`scoped_parallel_stream`: `FLICK-P012`). |
| `flick/wasm` (`wasm/node`, pure export) | `adt_closure_transform`, `strict_pipeline_chain`, `polymorphic_callback` | CLI `Host.raw_stdout_line` is unsupported on core Wasm; `Instances.hash_prim` (`persistent_map_retained`), effect handlers (`local_control_handler`, `suspended_handler`), and `Stream`/`Async`/`Scope` (`scoped_parallel_stream`) are refused with `FLICK-P012`. Passing workloads currently report 9–13 Perceus allocations/item with 0 in-place reuses (and 0 leaks). |
| `flick/native` (`native/wasm32-node`, pure export) | `suspended_handler` | Shares the `flick/native` lowering gaps above plus the core Wasm restriction on POSIX `Host.raw_stdout_line`. |
