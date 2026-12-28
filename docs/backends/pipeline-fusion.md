# Array, Byte, and Iterator Pipeline Fusion (`#2561`)

Shared portable IR pipeline fusion (`flick-backend-support/src/opt/fuse_list/`)
rewrites multi-stage `List`, `OwnedArray`/`Slice`, `Bytes`, and `Seq` iterator
pipelines into single-pass, allocation-free scalar loops across the portable
release optimizer (JS/Go/Wasm), the VM Perceus lowering
(`flick-core/src/opt/perceus/source/list_fuse.rs`), and the `flick/native` LLVM
backend (`backends/native/src/codegen/pipeline_fuse.rs`).

Builds on `#1053` (`List` chain fusion), `#2120` (`List.zip`/`zip_with` fusion),
and `#2478` (shared two-fold fusion), keeping all ordinary APIs usable and
unfused under `--profile debug`.

## Supported Producers, Stages, and Loop Forms

Canonical stdlib modules are verified via `Known::builtin(module)` and
`Known::is(Lang::*, ...)` so user modules that shadow `List`, `Bytes`,
`OwnedArray`, or `Seq` are never rewritten.

| Producer family | Recognized producers | Selected `FusedLoopKind` | Underlying element access |
| - | - | - | - |
| `List` | `List.range`, `List.zip`, `List.zip_with`, strict `Generate`, existing `List` values | `ScalarIndexLoop`, `TwoInputIndexLoop`, `GeneratorLoop`, `CollectionEachLoop`, `SharedMultiFoldLoop` | `i`, `listGet`, `Yield`, or `Each` |
| `OwnedArray` / `Slice` | `OwnedArray.into_list`, `OwnedArray.slice_to_list` (and `OwnedArray.Core.raw_*`) for non-affine element types | `OwnedArrayScalarLoop` | `OwnedArray.Core.raw_as_slice` (if owned) + `0..raw_slice_length` + `raw_slice_get` |
| `Bytes` | `Bytes.to_list`, `Bytes.bytes_to_seq`, `Collections.ToSeq(Bytes).to_seq` | `BytesScalarLoop` | `0..Bytes.length` + `Bytes.get_proven` (VM `BytesIntrinsic::At`, LLVM `@flick_bytes_at`) |
| `Seq` iterators | `Seq.range`, `Seq.range_to`, `Seq.from`, `Seq.of_list`, `Seq.unfold`, `Seq.singleton`, `Seq.empty`, lazy `Generate { strict: false, sync: false, limit: None }` | `ScalarIndexLoop`, `IteratorStateLoop`, `CollectionEachLoop`, `GeneratorLoop` | `start..until`, overflow-safe `start..=end` (`i == end` stop for `i32::MAX`), scalarized `unfold` state loop (eliding `Some((elem, next))` when single-branch), or `Each` |

A build leaves out the library functions a program does not use, and does so
before the rewrites. A function that a rewrite calls by itself is a lang item
or has a line in `opt::CALLED_BY_REWRITES`, so that the build keeps it.

### Supported Pipeline Stages

- **Transformers**: `map`, `filter`, `filter_map`, `take`, `take_while` (`List.take_while` / `List.Slice.take_while` and `Seq.take_while`).
- **Consumers**: `fold_left` / pure `Seq.fold` (`fold_pure`), `length`, `sum`, `all`, `any`, `count_by`, `find`, `first`, and `Seq.to_list` (including mixed `Seq.* |> Seq.to_list |> List.*` pipelines respecting the strictness barrier at `Seq.to_list`).
- **Single-use `let` absorption & shared multi-fold**: Single-use block `let` chains fuse across droppable statements (`lets.rs`); two folds over one `let` producer fuse into a single `SharedMultiFoldLoop` (`shared.rs`) when no observable work intervenes.

## Iterator Stopping and Cleanup Protocol

Lazy `Seq` pipelines obey three explicit rules:

1. **Consumer requirement**: An unconsumed `Seq` expression (e.g., returning a lazy `Seq` from a function) is never eagerly materialized into a loop. Fusion only runs once a strict consumer (`Seq.fold` pure, `any`, `all`, `find`, `first`, `to_list`) terminates the chain.
2. **Bounded termination**: Infinite `Seq.from` requires at least one downstream short-circuit stage (`take`, `take_while`, `any`, `all`, `find`, `first`) in the fused segment. Inclusive `Seq.range_to start end` stops before incrementing when `i == end`, terminating cleanly at `end == i32::MAX` without signed wrap-around.
3. **Cleanup and opacity refusal**: Any opaque `Seq` parameter/call result, sync generator (`Generate { sync: true }`), `Handle`/`Within` expression, `Scope.{defer, add_finalizer, acquire_release, run}`, or `Effect.{ensuring, acquire_release, on_interrupt}` is refused with `IteratorCleanupProtocol` (or `UnresolvedEffect` for `Seq.fold` effectful / `Seq.each`), ensuring cleanup hooks execute exactly once in their original dynamic scope.

## Soundness Proof Obligations

A pure Flick function signature does **not** imply totality: pure code may
diverge through recursion, trap via `Int.unsafe_div` / `BigInt` division or
negative exponentiation, fail a guarded match, or mutate enclosing state.
`safety.rs` classifies every callback and intervening statement along an ordered
lattice:

```text
Total < PartialPure < UnresolvedEffect < IteratorCleanup < VisibleMutation < AliasedMutableView
```

- **Strict stages** (`List`, `Bytes.to_list`, `OwnedArray`, and stages after `Seq.to_list`):
  - Every fused stage must be pure (`Total` or `PartialPure`).
  - Adjacent strict stages fuse only when `prefix_total || step_total`, preserving exact first observable failure/divergence order.
  - Short-circuit stages (`take`, `take_while`, `all`, `any`, `find`, `first`) additionally require `prefix_total` so an earlier failing element in the skipped suffix is never dropped.
  - Intervening mutable-view writes (`OwnedArray.slice_set`, `Local.Array.set`, `StorageOp::ArrayStore`) between a snapshot (`slice_to_list`) and consumer prevent absorption, preserving snapshot isolation.
- **Lazy `Seq` stages**: Stages interleave element-by-element by definition, so pure `PartialPure` callbacks may fuse with each other and with short-circuit stages when free of mutation, aliasing, effects, and cleanup protocols.
- **Producer reuse & duplication bounds**:
  - Multi-consumer intermediates that escape or have >2 / non-fold consumers stay materialized (`MultiConsumerMaterialized`).
  - Multi-yield `Generate` fusion enforces `yields * step_nodes <= 256` (`UnboundedCodeDuplication`).
  - Affine `OwnedArray` elements (`Owned`, `OwnedArray`, `Slice`) are excluded from `into_list` slice-view rewriting.

## Optimization Report and Structured Skip Reasons

`FusionReport` (`flick-backend-support/src/opt/fuse_list/report.rs`) is wired into:
- `OptimizeTelemetry.fusion` (`optimize_with_telemetry` JSON `"fusion"`),
- VM lowering (`perceus::lower_roots_with_declarations_and_fusion_report`), and
- `flick/native` (`EmittedModule::fusion_report` and `exports.json` `"pipeline_fusion"`).

| `FusionSkipReason` | JSON tag | Trigger |
| - | - | - |
| `VisibleMutation` | `visible_mutation` | Outer `var` read/assign, `Ref.*`, `Atomic.*`, or non-array storage mutation |
| `AliasedMutableView` | `aliased_mutable_view` | `OwnedArray` / `Slice` / `Local.Array` mutation in callback or between snapshot and consumer |
| `ChangedFailureOrder` | `changed_failure_order` | Two adjacent partial strict stages or unrewritable generator short-circuit |
| `UnresolvedEffect` | `unresolved_effect` | Non-pure stage (`Runtime`/`Sync` effect call), `Perform`/`Await`/`Lift`, `Seq.each`, or effectful `Seq.fold` / `List.*` |
| `NonTotalCallback` | `non_total_callback` | Short-circuit strict stage following a non-total callback (`Int.unsafe_div`, recursion, refutable pattern, guarded match) |
| `MultiConsumerMaterialized` | `multi_consumer_materialized` | Producer consumed >1 times where shared multi-fold does not apply |
| `IteratorCleanupProtocol` | `iterator_cleanup_protocol` | Opaque `Seq`, `Generate { sync: true }`, `Handle`/`Within`, `Scope.defer`, or `Effect.ensuring` |
| `UnboundedCodeDuplication` | `unbounded_code_duplication` | Multi-yield `Generate` exceeding duplication node budget |
| `DeferredByMode` | `deferred_by_mode` | Deferred by `DeferKnownLists` (compile-time eval) or `MultiStepRange` fast path |
| `InsufficientStages` | `insufficient_stages` | Too few stages to remove an intermediate, or `Seq.from` without a short-circuit |
| `ArgumentEvaluationOrder` | `argument_evaluation_order` | Piped (`\|>`) step with non-droppable argument expression |

## Target Integration Notes

- **VM (`flick-core/src/opt/perceus/`)**:
  - `list_fuse.rs` validates canonical stdlib modules via `builtin_module_of` (preserving lazy stdlib loading `#2551`) and handles target-conditional `@native "flick:*"` foreigns (e.g., `Bytes.get_proven`).
  - `saturated_intrinsics.rs` lowers saturated `Bytes.length`, `Bytes.get_proven`, `OwnedArray.Core.raw_slice_length`, and `OwnedArray.Core.raw_slice_get` directly without curried closures or `Option` boxing, and `direct.rs` enables pipeline fusion in `@no_alloc` functions.
- **LLVM (`backends/native/`)**:
  - `pipeline_fuse.rs` runs when `policy.flick_opt` is true (`--profile release`/`fast`/`max`) and is skipped under `--profile debug`.
  - `collections.rs` and `ownership.rs` honor `SpecExprKind::Each { stop }` for early-exit loops.
  - `expr_foreign.rs` and `kernel_scalar.rs` strip redundant polymorphic `Box` wrappers on `"flick:rt"`/`"flick:String"` kernels and borrow collection handles on read-only hot kernels (`bytesLength`, `bytesAt`, `ownedArraySliceLength`, `ownedArraySliceGet`, `listLength`) to eliminate per-iteration retain/release traffic.

## Measurements

### VM (`flick-vm`, `--profile e2e`, `N = 256`, `reps = 20`, `5,120` elements)

Reproduced with:
`FLICK_STD_PATH="$PWD/packages/std" cargo test -p flick-vm --test pipeline_fusion_2561 --profile e2e -- --ignored --nocapture`

| Workload | Traversals (before -> after) | Intermediates (before -> after) | Bytecode instrs | Dispatches / elem | Heap allocs / elem | T1 Engine (ns/elem) | T2 Native (ns/elem) |
| - | -: | -: | -: | -: | -: | -: | -: |
| `bytes_pipeline` (`Bytes.to_list \|> map \|> filter \|> map \|> fold_left`) | `4 -> 1` | `4 -> 0` | `493 -> 403` | `28.70 -> 16.59` | `4.52 -> 0.01*` | `2168.4 -> 524.2` (4.1x) | `394.5 -> 321.2` (1.2x) |
| `bytes_control` (hand-written `while` + `Bytes.get_proven`) | `1 -> 1` | `0 -> 0` | `529 -> 439` | `34.09 -> 30.09` | `1.01 -> 0.01*` | `1023.0 -> 739.4` | `637.5 -> 416.2` |
| `owned_slice_pipeline` (`slice_to_list \|> map \|> filter \|> map \|> fold_left`) | `4 -> 1` | `4 -> 0` | `378 -> 200` | `27.72 -> 19.59` | `4.53 -> 0.01*` | `1876.5 -> 635.8` (3.0x) | `349.3 -> 406.0` |
| `owned_slice_control` (hand-written `while` + `OwnedArray.slice_get`) | `1 -> 1` | `0 -> 0` | `359 -> 359` | `42.61 -> 42.61` | `0.01* -> 0.01*` | `1161.8 -> 1358.6` | `547.1 -> 559.3` |
| `seq_range_pipeline` (`Seq.range \|> map \|> filter \|> fold`) | `1 -> 1` | `3 Seq -> 0` | `234 -> 63` | `57.82 -> 14.07` | `8.04 -> 0.01*` | `2762.3 -> 359.2` (7.7x) | `3579.8 -> 15.0` (239x) |
| `seq_unfold_pipeline` (`Seq.unfold \|> take_while \|> fold`) | `1 -> 1` | `2 Seq + Option/Tuple -> 0` | `253 -> 116` | `32.85 -> 11.69` | `5.06 -> 0.01*` | `1743.2 -> 262.8` (6.6x) | `2169.4 -> 11.3` (192x) |

*\*`0.01` reflects O(`reps`) loop setup (`20 / 5120 = 0.0039`); per-element heap allocations are `0`.*

### LLVM Native (`x86_64-unknown-linux-gnu`, `opt -passes=verify,default<O2> -> llc -O2 -> clang -O2`)

Reproduced with:
`cargo test -p flick-backend-native measure_llvm_pipeline_fusion -- --ignored --nocapture`

| Workload | Runtime | Heap allocations | Live leaks | Notes |
| - | -: | -: | -: | - |
| `bytes_sum` (`500k reps × 4 B = 2M` bytes, `Bytes.to_list \|> map \|> filter \|> fold_left`) | `1.24 ns/elem` | `1` total (`0.000/elem`) | `0` | Single allocation is the `encode_utf8` input before the loop |
| `bytes_sum_loop` (hand-written `while` + `Bytes.get_proven` control) | `1.12 ns/elem` | `1` total (`0.000/elem`) | `0` | Fused pipeline matches hand-written scalar loop within ~10% |
| `seq_pipeline(10000)` (`Seq.range \|> map \|> take_while (< 20) \|> fold`, `500k` calls) | `1.92 ns/call` | `0` total (`0.000/elem`) | `0` | Early exit terminates after 10 elements with zero heap traffic |
| `owned_pipeline(256)` (`raw_make \|> raw_into_list \|> take 5 \|> fold_left`, `10k` calls) | `286.90 ns/call` | `3` O(1)/call (`0/elem`) | `0` | Allocates only `OwnedArray` input + view; zero intermediate `List` |

- **Compile time & code size**: Fused 4-function module emitted in `2.90 ms` (`16,059 B` LLVM IR), optimized + lowered by `opt`/`llc` in `49.82 ms` (`3,232 B` `.o`, `36,696 B` linked executable with C99 runtime), peak RSS `20,736 KB`. Single-function hand-written control emitted in `0.54 ms` (`7,180 B` IR, `34.31 ms` `opt`/`llc`, `1,184 B` `.o`).

## Verification Suite

- Unit & safety proofs: `flick-backend-support/src/opt/fuse_list/{tests_pipelines.rs, tests_safety.rs}`
- End-to-end IR validation & telemetry reports: `flick-core/src/opt/fuse_pipeline_tests.rs`
- VM Reference / T1 / T2 oracle, edge cases, error order, cleanup, and allocations: `vm/flick-vm/tests/pipeline_fusion_2561.rs`
- LLVM native execution, `flick_alloc_stats`, `--profile debug` vs `--profile release`, and `exports.json`: `backends/native/src/codegen/{tests_fusion.rs, tests_fusion_bench.rs}`
