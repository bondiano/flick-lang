# Phase M: memory without a collector

This is the shared memory-lowering contract for Wasm and Native, not a
description of a shipped native backend. It extends the value semantics of
[the core](core.md) and the by-use lifetime rules of [regions](regions.md).
Host JavaScript/Go garbage collection and Rust `Rc` used for syntax sharing
are not evidence for this contract.

## 1. Implementation boundary

| Obligation | Current implementation | Still required for the phase gate |
| - | - | - |
| M1: explicit ownership | Shared memory IR, Perceus insertion, exhaustive source expression lowering (`Destructure`, `let mut`, `loop`/`while`/`for` + labeled exits, `Option?`, strict/lazy comprehensions and `Seq.*`, `Record.*`, `Lazy`, `Scope`/`Resource` LIFO finalizers, one-shot `control` handlers with tail-resume and discontinuation, TCO, O(1) `ListSlice`/`ListRange`, generational counted heap, inline locals), Stage 3 pure/pure-effect stdlib counted lowering/primitives, Stage 4 cooperative single-threaded async/fiber/layer/STM/observability/config/arbitrary/streaming runtime (`Fiber`, `Deferred`, `FiberGroup`, `Layer` dynamic/memo/merge, `Context.Reference`, `Clock`/`TestClock`, `Schedule`/`ExecutionPlan`, `Latch`/`Semaphore`/`PartitionedSemaphore`, `Queue`/`PubSub`/`SynchronizedRef`/`SubscriptionRef`, `Cache`/`ScopedCache`/`Pool`/`RcRef`/`RcMap`/`LayerMap`/`LayerRef`, `Tx` STM, `Events`/`ErrorReporter`/`Tracer`/`Logger`/`Metric`/`Request`/`Crypto`, `Config`/`ConfigProvider`, `Arbitrary`, `Channel`/`Sink`/`Stream`), Stage 5 `HostMode::LiveOs`, pure `flick:sql`, and explicit opt-in counted Host/FFI bridge (`lower_roots_with_foreign_bridge`, `Operation::ForeignCall`, persistent Node `HostBridge` with 1-to-1 handle refcount symmetry and zero-live-handle teardown), owned outcomes, explicit source runners and live corpus inventory (`memory_inventory.rs` `--release` gate: **1,064/1,064** clean profiles across `tests/run`, `tests/rt`, `docs`, `tests/language`, and runnable `examples/`, plus generated `flick_model::generate` programs, with zero live Rust heap slots and zero live host handles) | M1 reference-model corpus gate complete; production backend RC codegen and physical reclamation remain in M2–M5 / Phase N |
| M2: `Arena s` | Public `Arena.make/alloc/get`, by-use checker rules (`T4'`/`SafeUse` retention vs post-close `FLICK-G002`/`G003`), full counted C0–C6 owner close (children -> hooks -> C4 mirrored foreign settle -> LIFO C5 finalizers with late arena allocation -> exact-once detach-all retirement) across success, failure/recovery, cancellation/interruption, nested scopes, persistent contexts (`Context`, `Context.Reference`, dynamic/memo `Layer`), Signals (`tail` failure, `abort`, `control` resume & discontinue, partial layer build abort/discontinue), and HostBridge late async callbacks (`Js.promise_callback`, C4 callbacks); JS/Effect-TS/Go storage retirement after finalizers; Lean multi-phase lifecycle ledger (`Formal/MemoryScopes.lean` pinned in `Formal/Axioms.lean`); independent source (`arena_holding_contexts.fl`, `arena_after_close_captures.fl`), language (`Language.Arenas`), counted fuel-prefix (`memory_m2_arenas.rs`, `memory_m2_host_bridge.rs`, `memory_m2_signals.rs`), and JS/Effect-TS/Go runtime regressions; paired EN/RU user docs (`regions.md`) | M2 reference-model, checker, runtime, Lean ledger, and doc contract complete; production backend RC/arena codegen and physical native reclamation remain in M3–M5 / Phase N |
| M3: FBIP and cycles | Two-stage Perceus FBIP reuse (`DropReuse`, `Reuse`, `ReuseWithDicts`, `ReuseRecord`, in-place unique `Update`), abstract unboxed aggregate values (`ValueRep::{Cell, Aggregate}`, immediate aggregates with zero heap allocs/dups/drops, `BoxAggregate` / `UnboxBorrow` / `UnboxConsume` fallback cells, static + runtime `CellLayout`-checked typed-cell `Reuse` compatibility, automatic `#742`/`#743` integration via `flick_backend_support::{layout::memory, specialize}` and `perceus::{lower_specialized, lower_roots_specialized}` deriving `ValueRep`/`CellLayout` and emitting fallback `BoxAggregate`/`UnboxBorrow`/`UnboxConsume` boundaries without hand-maintained type lists, static + runtime `Error::AggregateReuseCandidate` rejection), saturated constructor uncurrying, tail-branch lowering, `Error::ReuseTokenEscape` enforcement (program VM, standalone `execute(Function)`, and `Heap::dup`), measured 4-class baseline-vs-FBIP allocation/reuse/peak-object/cycle counts (`memory_m3_reuse/measurements.rs`), end-to-end `specialize -> LayoutEngine -> Perceus -> Reference` source & fuel-prefix tests (`memory_aggregates.rs`, `memory_specialize.rs`), explicit `Ref` reference-cycle policy and `cells_detached_on_teardown` accounting (`memory_m3_cycles.rs`, `memory_inventory.rs`), Lean whole-block token-preservation, dynamic alias/cycle-break, and aggregate/fallback-cell proofs (`Formal/MemoryReuse.lean`, `Formal/MemoryAggregate.lean`, pinned in `Formal/Axioms.lean`), and paired EN/RU docs (`spec/05-errors-and-concurrency.md`, `reference/codegen.md`, `reference/regions.md`) | M3 reference-model, Perceus specialization/layout integration, Lean proof, and doc contract complete; full production coverage and physical native reclamation remain in M4–M5 / Phase N |
| M4: Lean | Complete for abstract memory model, full memory-IR operational machine (`#979`), & Lean obligations (`#463`, closing epic `#383`): `Formal/Memory.lean` (local `dup`/`drop` arithmetic), `Formal/MemoryPass.lean` (`checkTokens_sound`, `checkFunction_sound`, `checkFunction_prefix_safe`, `checkSource_live_defined`), `Formal/MemoryInsert.lean` (`annotate_balanced`, `annotate_function_balanced`), `Formal/MemoryReuse.lean` (Stage 2 untyped `pairReuse`/`dropToReuse` + single-step heap/alias/cycle-break lemmas), `Formal/MemoryAggregate.lean` (`MemoryAggregate/{Heap,RepCheck,RepInsert,Pass,RepReuse}.lean`: `#744` immediate-aggregate no-op, nested inline `projectPath` + parent-drop survival, `boxAggregate` transfer/drop/unique-`unboxConsume` round-trips, shared `unboxConsume`, `CellLayout`-checked Stage 1 & Stage 2 typed-cell reuse, static & dynamic aggregate reuse rejection, `annotateRep_function_balanced`, and `#744`-aware Stage 2 `repPairReuse`/`repDropToReuse`), `Formal/MemoryArena.lean` & `Formal/MemoryScopes.lean` (root `Ref` cell arena + M2 C0–C6 LIFO close ledger), `Formal/MemorySoundness.lean` (`MemorySoundness/{Sem,HeapInv,Exec,Unwind}.lean`: operational counted execution over `AggHeap` with recursive drop, `evalMemPrefix_sound`, `evalMem_preserves_balance_and_denote`, `pipeline_source_equiv_and_balanced`, `unwind_frame_and_scope_balanced`, `close_owner_with_late_arenas_balanced`, and `teardown_zero_live_objects`), and `Formal/MemoryMachine.lean` (`MemoryMachine/{Syntax,State,Unwind,UnwindProofs,StepBase,StepIntrinsics,StepOpsData,StepOps,Step,Progress,Properties,Trace}.lean`: `#979` full `flick_ir::memory` operational machine covering all 50 `Operation` variants, `Dup`/`Drop`, `Return`/`Branch`, `Intrinsic` classes, `tail`/`abort`/`control` one-shot handlers & discontinuation, `raise`/`try`/unwind, C0–C6 scopes/arenas, cooperative tasks/fibers, and an explicit host oracle — proving determinism, progress/no-stuck for validated programs, and exactly-once LIFO finalization across all four exit paths, plus exhaustive Reference op-to-rule coverage in `vm/flick-vm/tests/lean_rules_coverage.rs` and Lean trace checking + corrupted-trace rejection in `just model-certs`), and `Formal/Bytecode.lean` (`Bytecode/{Syntax,Step,StepOpt,Translate,Run,Sim,Opt}`: `#980` the Engine's register bytecode with its base translation `translate_correct`, plus `#981` fuel-erased `PassSim` simulation and end-to-end `translate` composition for all six bytecode preparation passes — `poolClosedDicts_sim`, `specializeClosures_sim`, `shortApply_sim`, `ownedProjection_sim`, `scalarHandlers_sim`, `tryUnitArm_sim`, and `optimizeAll_translate_correct`), `Formal/FlatHeap.lean` (`FlatHeap/{Layout,Sim}.lean`: `#1820` 8-byte NaN-boxed `FlatVal` encoding/tag injectivity, zero-string-allocation proofs for `flatConstruct`/`flatMatch`/`flatField`/`flatFieldSlot`, and `FlatSim` simulation/step refinement `flatBytecode_step_refines` / `flatBytecode_run_refines` against Reference `Heap`), alongside `Formal/HotSwap.lean` (`#989` λFlick live-session hot swap and typed state-cell migrations; see [sessions.md](sessions.md)), all pinned in `Formal/Axioms.lean` with zero `sorry` and standard Lean axioms only, plus consolidated counterexample regressions (`flick-ir/src/memory/aggregate_tests.rs`, `flick-model/tests/model/memory_m4_counterexamples.rs`) | Model and Lean obligations complete (see [sessions.md](sessions.md) for the tier matrix and live-session boundary); intra-block Engine peephole fusion, the Engine's Cranelift-compiled integer loops and pure regions, runtime `VmSession` hot-swap and `.fvm` images, native C FFI, verified Rust compiler/VM extraction, machine-counter bounds, target-specific physical ABI layout, and native/Wasm codegen remain outside these proofs (see §6 and [sessions.md](sessions.md)) |
| M5: Native split (2026-11-13) | Backend boundary below | Implementation belongs to phase N, not a replacement for M1–M4 |

The direct Wasm backend implements counted storage for the values accepted by
its code generator. Generated code retains and releases owning heap edges and
checks uniqueness and layout before reusing a record or reconstructing a
compatible variant in place. Raw core calls borrow
arguments. WIT adapters copy between canonical buffers and counted storage,
including nested fields. The execution profile defines the host's obligations
for unmanaged input pointers and returned aliases. These executable backend
checks complement the abstract machine proofs. [Wasm ownership ABI](../backends/wasm-profile.md#values-and-ownership) ·
[Allocation and retained-alias benchmark](../../tools/wasm-perceus/README.md)

`run::run_main` and the existing `tests/run/model.txt` harness still use the
substitution interpreter. Its successful run does **not** establish M1.
The separate `run_main_counted`/`run_file_counted` entry points execute
checked source IR without substitution fallback, explicitly release the
main outcome, and require `Heap::finish` to observe zero occupied slots.
The main runner applies a returned ordinary function to Unit and awaits a
resulting task, at most once each, in the same execution and cell arena.
`flick-model/tests/model/memory_source.rs` runs forty-nine selected corpus cases
against their unchanged expectations in debug and release: the seven
bootstrap cases `hello`, `inline_declarations`, `inline_module`, `inline_nested`, `inline_pack`,
`inline_pack_nominals` and `packed_module`; the codegen cases `call_site`, `stage_order`,
`eval_order`, `effect_sets`, `task_twice`, `given_shadow`, `instance_names`, `interpolation`,
`lift`, `patterns`, `repeated_superclass`, `fail`, `counted_failures` and
`counted_patterns`, `defaults`, `errors`, `exports`, `higher_rank`,
`classes`, `default_signatures`, `derive_default`, `gadt`, `gadt_derive`, `gadt_dicts`,
`handlers`, `partial_handlers`, `prototype_operation`,
`service_dictionary`, `service_place`, `services`, `closures`, `composition`, `enums`,
`generic` and `record_constructor`; `effect/row_without`;
`stdlib/effect/mutable_ref` and `stdlib/effect/optic_parts`; and
`runtime/arena_scope`, `runtime/arena_layer_scope`, `runtime/arena_owner_list`
and `runtime/counted_layer_merge`.
The new counted cases also run in the
semantic oracle, with independently specified stdout. Separate source tests
cover captures/recursion/order, tasks, mutable cells, arenas, matching,
record updates and unbounded BigInt display with its required `n` suffix.
These selected cases do not constitute the full corpus gate.
Separate fold regressions preserve accumulator aliases and escaping closures,
empty-input and cold-partial behavior, left/right callback order and fault
cleanup at every tested fuel prefix. They use closed ordinary Flick-code
templates for exact audited adapters, not host execution or generic foreign
erasure. Materializing list tails remains a quadratic-copy baseline, not a
linear-time or FBIP guarantee.
Task-valued accumulator tests additionally await the same folded tasks under
two different service providers. Distinct expected results pin cold construction,
replay and caller-time service lookup, including nested tasks, while prefix tests
release captures without sweeping external roots. This is not evidence for
lexical-default-owner selection or Arena storage retirement.
`List.length`, `NonEmpty.length`, and exact pure `flick:rt` `listLength`
adapters lower directly to `Intrinsic::List(ListIntrinsic::Length)`, returning
the length of flat `$list`, `Data::ListSlice`, and readonly-array `$tuple`
values in O(1) time with zero allocations. Short-circuiting `List.any` uses a
closed ordinary-code template fed by the explicit shallow `ArrayToList`
intrinsic, which preserves the native readonly-array ABI (lists retain their
identity; tuples retain their fields in a new list). Other representations
reject, including Unit (not an empty tuple); ordinary pattern kinds stay strict.
Regressions cover empty inputs, tuples and opaque tuple aliases, left-to-right
callbacks, skipped defects, cold partial application, function-valued elements,
preserved container/element aliases, and O(1) length instructions/allocations
across Reference, Engine, and native regions. Separate prefix tests retain lists
and tuples of closures that merely hold retired Arena views: neither observer
calls those closures or dereferences their closed storage. This preserves RG4
without permitting a fresh region to escape in the result's type.

The six `Local.Array` operations lower to `Intrinsic::LocalArray`. Reference
and Engine share the counted heap implementation. A non-owning handle
identifies an execution-rooted, fixed-length vector. Construction retains
each initial element. A load retains only the selected element and a store
transfers its operand into the slot, releasing the replaced token. These
operations take constant work in the array length, plus the cost of the
selected value's ownership operations. The byte limit uses the change in
inline size of that slot. `from_list` copies the visible slice, and `to_list`
takes a shallow snapshot. Both conversions and initialization charge fuel
per slot. The Lean memory machine models these values as separate mutable
slots with list contents. Its semantics describe aliases and snapshots,
without proving the Rust representation's complexity.

Dedicated counted tests also execute the existing `codegen/defect`,
`codegen/apply_order` and `codegen/composition_method` cases in both profiles.
They require the specific division-by-zero defect, unchanged preceding stdout
and zero occupied heap slots after fault cleanup. Unsafe Int division/remainder
preserve signed wrapping/truncation, and string length counts UTF-16 units with
fuel charged during traversal. These semantic outcome checks do not render or
verify JavaScript source-stack diagnostics; an arbitrary interpreter fault is
not a successful corpus result.
The memory IR is an additional public representation; it is not yet a field
of the serialized typed `Program`. The separate owner-context expression
extensions use typed IR 0.12, following the upstream module-export additions
in typed IR 0.11. Interface schema 26 adds non-public type support without exposing
those names as source exports. No corpus
case may be declared covered merely because the old interpreter runs it.

Untrusted JavaScript boundary copies now use explicit work stacks, including
native Option/Result and generic bridge conversion. A source fixture checks
20,000 nested ADT/list levels across arguments, results, callbacks, Effect and
Async completion on both JavaScript runtimes. Defensive copies preserve
independent repeated aliases and reject active-path cycles; generic bridge
conversion separately preserves its existing backedge policy. These host
checks establish copy isolation/stack safety for those paths, not explicit RC
reclamation or counted execution of arbitrary FFI. See
[the boundary contract](ts-holes.md#31-flick-data-is-copied-at-the-foreign-boundary).

The additional `Handle`/`Perform` IR forms make the next dynamic boundary
explicit. Installation consumes the delayed body, each operation function,
then optional return/error functions; dispatch consumes dictionaries before
ordinary arguments. Repeated operands require separate tokens. Metadata
rejects duplicate effects/operations and invocation-count overflow, including
Control's extra resume argument, in every function before execution. Source
lowering and counted execution support tail, abort, and one-shot `control`
operation handlers as well as return/error arms. A `control` arm receives an
owned `Data::Continuation` handle; resuming once restores the captured frames
(popping tail-resumed control arm frames in O(1) stack space), resuming twice
raises a structured `ResumeTwice` defect, and exiting a control arm without
resuming discontinues the captured frames through `Destination::Discontinue`
(running inner `Scope` finalizers in LIFO order after the arm completes).

Tail-call optimization reuses the current frame in place when it has no
remaining instructions, locals, frame-owned variables/iterators, or recovery
boundary. List tail patterns (`[x, ...rest]`) and slice intrinsics
(`take`, `drop`, `slice`, `take_right`, `drop_right`) produce O(1)
`Data::ListSlice` views over the flat backing list instead of copying tails,
`List.range` lowers to linear `Intrinsic::ListRange`, `List.sort` /
`List.sort_by` / `List.sort_with` lower to linear `Intrinsic::ListSortBy`
(resumable native merge sort over comparator closures across Reference and
Engine frames), callback list operations (`map`, `map_indexed`, `filter`, `filter_map`,
`flat_map`, `find`, `find_index`, `any`, `all`, `partition`, `fold_left`,
`fold_right`) lower to linear `Intrinsic::ListCallback` (resumable continuation
state machines supporting early exit, algebraic effects, and direct Engine frame
reuse; on the Engine `map` and `map_indexed` move each item out of a uniquely
owned list and put the result in its place), and consuming `++` (`BinOp::ListConcat`) appends in place in amortized
O(1) time when the receiver has a uniquely owned backing while preserving
immutable slice semantics when shared. `flick-model/tests/model/memory_stage2.rs`
pins 89/91 `tests/run/model.txt` cases (all except the two dynamic `Layer.effect`
cases deferred to Stage 4), newly unlocked Stage 2 `tests/run` and `tests/rt`
cases, and fuel-prefix sweeps with external aliases across destructuring,
mutation/loops/finalizers, `Option?`, lazy `Seq`, `control` handlers, `Lazy`,
`Resource`/`Exit`, `Record.*`, and bounded-memory deep recursion. `memory_inventory.rs`
provides a live repeatable inventory across `tests/run`, `tests/rt`, `docs`,
and `tests/language` in both debug and release profiles. The Lean local-token
and whole-pass theorems (`Formal/MemoryPass.lean`, `Formal/MemoryInsert.lean`)
remain unaffected because every added `Operation` uses only consuming operands
with no new `Exit` variant; multi-frame `control` continuations and LIFO
finalizer semantics are mechanized separately in `Formal/MemoryMachine.lean`
(see §6), while the Rust VM implementation itself remains outside the Lean
proofs.

Stage 3 extends the counted path across pure and pure-effect standard-library
modules (`packages/core` and `packages/std`, including `Bytes`, `Chunk`,
`HashMap`, `HashSet`, `Json`, `JsonPointer`, `JsonPatch`, `Decimal`, `RegExp`,
`Duration`, `Exit`, `Cause`, `Path`, `DateTime`, `Cron`, `Graph`, `Schema`,
`Codec`, `Check`, `JsonSchema`, `Route`, `Differ.json_patch`, `Optic`, `Open`,
`ByteSize`, and the deterministic `Test`/`Gen`/`Arbitrary` counted runner).
Lexical `scope` close concatenates failing finalizers (`⧺`) and joins the body
cause with finalizer failures via deduplicating `Cause.combine` (`⊕`) without
electing defects, while `try` and `Resource.bracket` elect typed failures beside
a defect (`elect`). `memory_stage3a.rs`, `memory_stage3b.rs`,
`memory_stage3b_more.rs`, `memory_stage3c.rs`, and `memory_language.rs` pin the
unlocked corpus fixtures, 23/25 `tests/language` suites (leaving `Effects` and
`Concurrency` for Stage 4), and exhaustive fuel-prefix sweeps with zero leaks.
Because Stage 3 only adds consuming `Intrinsic` variants and ordinary lowered
Flick helpers without changing `Operation` or `Exit`, `Formal/MemoryPass.lean`
and `Formal/MemoryInsert.lean` remain unaffected; primitive implementations and
counted heap execution remain tested rather than Lean-proved.

Stage 4 extends the counted path with the cooperative single-threaded async,
fiber, layer, synchronization, STM, observability, configuration, arbitrary,
and streaming runtime (`memory_stage4a.rs`, `memory_stage4b.rs`,
`memory_stage4c.rs`, `memory_stage4d.rs`, `memory_stage4e.rs`, plus all 26/26
`tests/language` suites in `memory_language.rs` and all 91/91 `tests/run/model.txt`
cases in `memory_stage2.rs`). Cooperative fiber scheduling enforces G7g
(interruption skips ordinary `try` error/operation handlers and runs finalizers
in LIFO order before retiring scope arenas), inherits `OpClass::Tail` handler
operations across spawned child fibers, keeps pure `Ref.modify` callbacks
atomic against quantum preemption, and implements shared single-flight `Lazy`
execution (`Pending`/`Running`/`DoneOk`/`DoneCause`) with waiter handoff on
interruption and pure-abort reset. Like Stage 3, Stage 4 adds only consuming
`Intrinsic` variants (`AsyncIntrinsic`, `LayerIntrinsic`, `CryptoIntrinsic`,
`ConfigIntrinsic`, `ArbitraryIntrinsic`, `OutcomeIntrinsic`) and pure lowered
Flick templates without changing `Operation` or `Exit`, so
`Formal/MemoryPass.lean` and `Formal/MemoryInsert.lean` remain unaffected;
cooperative scheduling, concurrency, and primitive semantics remain tested
rather than Lean-proved.

Stage 5 closes M1 across the remaining host, FFI, OS-environment, SQL, UI, and
example corpora without relaxing the closed-world contract. The closed-world
entry points (`perceus::lower`, `perceus::lower_with_declarations`, and
`perceus::lower_roots_with_declarations`) keep `allow_foreign_bridge == false`
and continue to reject arbitrary foreign bindings at lowering time. Callers
that opt into host execution use `perceus::lower_roots_with_foreign_bridge`,
which lowers host/FFI bindings to `Operation::ForeignCall { spec, args }` with
type-derived `WireHint` metadata and single-owner Effect-TS family overrides
(`BridgeFamilies` for `observe`, `config`, `stream`, `queue`, and `schedule`)
so one execution never splits a family across disconnected Rust and Effect-TS
runtimes. `HostMode::LiveOs` supplies live OS `Platform.env`/`Platform.vars`
for `effect/host_services`, pure `flick:sql` lowers to closed IR templates, and
`MainStage::EagerInit` evaluates entry-module top-level value bindings in
declaration order before `main ()`.

Bridged calls execute across a persistent Node worker (`HostBridge`) over
localhost TCP with a dedicated I/O worker thread (`io.mjs`) for re-entrant
synchronous callbacks and an iterative flat-node wire codec (`wire.rs` /
`wire.mjs`) so arbitrarily deep ADTs and lists never overflow the Rust or JS
call stack. Every Rust `Data::ForeignHandle` (or `Data::ForeignCycle`) slot
corresponds 1-to-1 with a refcounted host handle entry in `worker.mjs`;
dropping a Rust slot flushes `release_handles` in FIFO order, teardown closes
mirrored owners and unblocks late synchronous callbacks cleanly under
`OutOfFuel`, and `HostBridge::close_exec` asserts zero live host handles
(`Error::LeakedForeignHandles` otherwise) while resetting shared React context
renderer slots between executions. `memory_stage5.rs`, `memory_stage5_ffi.rs`,
and `memory_stage5_host.rs` pin closed-world rejection, live OS services, SQL,
all `.mjs`/owner FFI fixtures, HTTP, RPC, CLI, FileSystem/`Stream.watch`,
ChildProcess, `Reactivity.Atom`, UI/hydration/SSR, bridged `examples/` suites
(`execute_tests_program_with_bridge`), generated `flick_model::generate`
programs, and fuel-prefix zero-leak sweeps on both heaps. The full `--release`
`memory_inventory::counted_corpus_inventory` gate passes **1,064/1,064**
profiles with zero failures, zero `OutOfFuel`, zero unsupported entries, and
zero Rust or host handle leaks (`734/734` `tests/run`, `20/20` `tests/rt`,
`220/220` `docs`, `52/52` `tests/language`, and `38/38` runnable `examples/`).
Because `Operation::ForeignCall` consumes all operand tokens and introduces one
fresh binding with no new `Exit` variant, the local-token and whole-pass
theorems in `Formal/MemoryPass.lean` and `Formal/MemoryInsert.lean` (`just
lean`, 363 jobs) remain valid for their token projection; the Rust VM, Node
worker, wire marshalling, host libraries, and cross-heap refcount symmetry are
validated by tests rather than proved in Lean.

VM plugins (`vm/flick-vm/src/plugins/`, `flick:vm-plugin@0.1.0`) are the one
exception to closed-world rejection: every VM lowering, closed-world
included, lowers a binding `from "plugin:<id>"` to the same
`Operation::ForeignCall`, so the token contract above and the Lean theorems
cover it unchanged. The Engine translates such a call to `Instr::Plugin` only
when plugins are linked (`engine::prepare_with_plugins`); plain
`engine::prepare` still refuses it as an unsupported `ForeignCall`, and so
does `prepare_base`, so no translation certificate holds a plugin call and
the Lean bytecode model has no instruction for one. Values
cross by copy in the value ABI `flick.vm-plugin`, so a call stages and
releases its operands as any primitive does. A plugin's preparation pass
rewrites bytecode after the translators the Lean proofs map onto, so its
output is checked only structurally (`verify_bytecode`, after the pass runs
twice with equal output); its semantics are the plugin's responsibility, as
a host function's are. A hot intrinsic spliced into a native region has no
memory, table, global or import and runs under a per-call budget.

Native C bindings on `flick/vm` (`spec.native_abi.is_some()`, `flick.c-ffi@0.1.0`
in `vm/flick-vm/src/ffi/`) lower to the same `Operation::ForeignCall` on Reference and
`Instr::NativeFfi` on the Engine while `prepare_base` rejects `native_abi` so Lean
translation certificates remain unchanged. All `unsafe` `dlopen`/`dlsym`,
`libffi` call frames, `FuncRef` closure trampolines, and one-shot C finalizers on
`Data::NativeHandle` are confined to `vm/flick-vm/src/ffi/raw.rs` outside the Lean
proof boundary and validated by tests on Reference and on the Engine, with and
without native code.

Audited `flick:cli` bindings (`CliIntrinsic` — 11 variants: `Command`,
`Description`, `Flag`, `Arg`, `Subcommand`, `Handle`, `Group`, `Required`,
`Optional`, `Many`, `RunVersion`) lower directly to `Intrinsic::Cli` in
`flick-core/src/opt/perceus/source/cli.rs` and execute through the shared
`vm/flick-vm/src/stdlib/cli/` state machine on both Reference and the Engine (`Instr::Cli`)
with leak-free `OutOfFuel`/error unwinding. Like Stage 3 and Stage 4 intrinsics,
`Intrinsic::Cli` only adds consuming operand variants under `Operation::Intrinsic`
with no changes to typing, effects, regions, `Operation`, or `Exit`, so the Lean
proofs in `formal/Formal/Memory*.lean` remain unaffected.

### Tier-neutral shared primitive library (`vm/flick-vm/src/stdlib/`)

All pure stdlib primitives, Stage 4 pure context/layer/cooperative helpers,
Stage 5 `HostMode` implementations, and the persistent Node `HostBridge` live
in the tier-neutral module `flick_vm::stdlib` (`vm/flick-vm/src/stdlib/`), outside
`vm/flick-vm/src/reference/`. Callers invoke `eval_binary`, `eval_binary_slice`,
`eval_not`, `eval_neg`, `eval_string_predicate`, `eval_primitive`,
`eval_intrinsic`, and `eval_host_primitive` with caller-supplied accounting and
host-environment hooks (`Accounting`, `HostEnv`, `VmHooks`):

- `Accounting::charge_fuel` meters all primitive work before execution, and
  `Accounting::record_allocation_delta` observes heap allocation/free deltas
  per call.
- `HostEnv` supplies `HostMode` (`Deterministic` vs `LiveOs`), stdout/stderr
  capture, forwarded CLI program arguments, live [`HostServices`] (open files,
  scoped temp paths, child processes, monotonic clock anchor, OS-seeded PRNG),
  and optional virtual clock (`Clock`/`TestClock`) and seeded RNG
  (`Random.with_seed`) overrides. Native Rust host services (`HostServiceIntrinsic`
  in `vm/flick-vm/src/stdlib/host/`) back `Console`, `Clock`, `Random`,
  `Environment`, `Arguments`, `File`, `FileSystem`, and `ChildProcess` without
  Node `HostBridge`, registering scoped cleanup via `AcquireRelease` so every
  VM tier shares the same implementation and exact `PlatformError` / `File`
  OS error mapping.
- Reference (`flick_vm::reference`) contains no primitive implementations; it delegates every primitive,
  host, and pure Stage 4 context/layer call to `flick_vm::stdlib` through
  `FuelCounter` and `HostContext`, preserving its exact fuel, allocation, reuse,
  and teardown counts unchanged.
- `vm/flick-vm/tests/kernel_primitives.rs` and
  `flick-model/tests/model/memory_kernel.rs` (wired into `just kernel`) execute
  the `#948` primitive kernel conformance suite (`tests/kernel/test/Kernel/*.fl`
  and `tests/kernel/language.txt`) in debug and release against `flick_vm::stdlib`
  as a third verified kernel implementation alongside JS and Go, with zero heap
  leaks.
- The `http` feature's HTTP server (`HttpBind`, `HttpAccept`, `HttpRespond`,
  `HttpClose`, `HttpHandler`, `HttpRouteMatch`) keeps sockets on host threads
  and requests in ordinary VM values: the owner runs a request on a fiber of
  a manual owner (`OwnerNew`/`OwnerClose`) that the listener's
  `AcquireRelease` finalizer drains and closes, and a worker VM runs a
  certified callback on a private heap restored from the image heap snapshot,
  with every object it allocated freed when the worker stops.
- **Lean impact**: extracting the shared primitive library and adding consuming
  `HostServiceIntrinsic` variants introduces no new `Operation` or `Exit` form
  and no typing, effect, region, or ownership-semantics contract change; all
  Lean proofs in `formal/` remain unaffected. The HTTP server's threads and
  worker heaps lie outside the modelled single-heap execution and use only
  existing scope, fiber and finalizer forms on the owner.

### Engine register bytecode executor (`vm/flick-vm/src/engine/`)

`flick_vm::engine` compiles functions reachable from an entry global (and
optional `Σ₀` root service global via `prepare_rooted`) in
`flick_ir::memory::Program` to a flat register bytecode with intra-block
peephole fusion (`Compute`, `CompareBranch`, `ProjectOwned`, `MatchFlag`/
`MatchBranch`, `ReadCell`/`WriteCell`/`UpdateCell`, `ReturnUnit`, and small
static `TailCall`/`TailApply` frame reuse), compact captureless closures, and
one dedicated `translate_*` function per IR operation (`prepare_ops.rs`,
`prepare_ops_data.rs`, `prepare_ops_handlers.rs`, and `prepare_ops_async.rs`),
which the Lean base translation `Flick.Bytecode.translate`
(`formal/Formal/Bytecode/Translate.lean`) mirrors case by case.

- **Shared primitive & heap boundary**: the Engine executes directly over
  `reference::Heap` and delegates all binary operations, unary operations,
  cooperative/context/layer helpers, and standard-library intrinsics to
  `flick_vm::stdlib` without duplicating primitives. `Heap::finish` verifies
  zero live slots on every normal, raised, defect, and `OutOfFuel` outcome
  identically to Reference.
- **Effects, one-shot handlers, sequences, fibers, layers, and C0–C6 scopes**:
  the Engine executes deep one-shot `Handle`/`Perform` handlers (`OpClass::Tail`,
  `OpClass::Abort`, `OpClass::Control`, epoch-invalidated handler lookup cache
  invalidated on provider/context boundaries and fiber switches), strict and
  lazy sequences/generators (`GenerateStrict`, `GenerateLazy`, `Yield`,
  `SeqOpen`, `SeqNext`, `SeqOfList`, `SeqToList` with frame-owned iterator
  cleanup), `Task`/`Await`, single-threaded cooperative fibers with
  instruction-batch preemption (`FIBER_QUANTUM`), `Deferred`, `FiberGroup`,
  `Ref` cells (with atomic `Ref.modify`), shared/local `Lazy`, structured
  concurrency (`race_first`, `race_success`, `timeout*`, `par_map`, `par_zip`,
  `all`, `sleep`, `yield_now`, `TestClock`, `Random.with_seed`), dynamic
  layers/contexts/`MemoMap` and `Host.live` rooted execution, and `Arena` /
  `Within` / `WithOwnerEvidence` / manual scopes closing in exact C0–C6 order
  (children, hooks, LIFO finalizers with captured services, and exact-once
  arena retirement) across success, failure, cancellation, and nested scopes.
- **Explicit unsupported-operation boundary (no silent fallback)**: any
  reachable `ForeignCall` or `Host(ProcessSpawn)` fails `engine::prepare` with
  `PrepareError::Unsupported` naming the operation and its `MemorySpan` from
  `Program::op_spans`. The CLI renders this failure as `FLICK-P012` without
  falling back to Reference.
- **Lean impact**: extending `vm/flick-vm/src/engine/` to execute sequences,
  tasks, cooperative fibers, layers, arenas, and C0–C6 scope closing adds no
  new `Operation` or `Exit` form and does not change typing, effects, regions,
  or the reference memory-IR ownership semantics.
- **Lean bytecode model and recomputation**: `formal/Formal/Bytecode.lean`
  (`Bytecode/{Syntax,Step,Translate,Run}.lean`) models the Engine's instruction
  set, including the eleven fused instructions, at the abstraction of
  `Formal/MemoryMachine.lean`. A bytecode frame is a memory machine frame with
  a function and program counter (`Frame.pc`) whose locals are keyed by slot;
  only a running frame steps differently (`stepCode`), so unwinding, discard,
  owner close, scheduling and every operation's effect on values and the heap
  are the memory machine's own rules. `Bytecode.translate` is the base,
  unfused translation: one instruction per memory IR instruction and exit in
  preorder, a fresh slot per `Let` and `Dup`, and Rust's token stacks for
  locals. `engine::translation_certificate` prepares a program without fusion
  (`prepare_base`) and renders the program with its bytecode; `just
  model-certs` checks by `decide` that Lean recomputes the same bytecode for
  every corpus case above and for generated programs, and that a certificate
  whose first `Return` reads the next slot is rejected. At this abstraction
  every instruction that runs an intrinsic into a slot is one `intrinsic`
  instruction carrying its `IntrinsicKind`: `Show`, which the Engine dispatches as
  a host intrinsic, is the pure intrinsic it is in the memory machine.
- **Lean translation proof**: `formal/Formal/Bytecode/Sim/` proves the base
  translation correct (`Bytecode.translate_correct`): when `translate`
  succeeds, a program started by calling a function runs on the memory
  machine and on its bytecode with the same host requests and responses, and
  halts with the same outcome. The proof is a lock-step simulation
  (`step_rel`): the relation equates everything but frames, continuations and
  fibers, and relates every frame to a bytecode frame at the translation of
  the rest of its block, each local in the slot the translation chose and each
  awaited binding in the slot its caller's instruction writes. `stepOp_rel`
  covers each memory operation, `run_forward` and `run_backward` lift the
  step to runs in both directions, and `start_rel` relates the two machines'
  starts. The theorem covers the Lean `translate`, which the certificates
  above tie to `prepare_base` per program; baseline intra-block fused
  instructions remain outside `translate_correct`.
- **Preparation optimization passes (`#981`)**: `vm/flick-vm/src/engine/` runs six
  toggleable bytecode preparation passes (`PrepareOpts`, disabled in
  `prepare_base` so `just model-certs` continues to certify the exact base
  translation): closed-dictionary pooling and interned dictionary labels
  (`LoadPool`), closure specialization with hoisted dictionary entries
  (`ClosureSpec`), short pure application splicing and tail forwarding
  (`GuardInlined`, `Move`, `Jump`), owned constructor elision and cell
  retagging (`UnpackOwned`), register execution of straight-line scalar integer
  `OpClass::Tail` handlers with installation-folded captures (`PerformScalar`),
  and fused integer calls under `try` plus per-installation scalar memoization
  of pure `Unit` tail arms (`TryCall`, `PerformUnitMemo`), each falling back to
  unspecialized Engine instructions on guard miss. `formal/Formal/Bytecode/Opt/`
  defines fuel-erased bidirectional trace-and-outcome simulation (`PassSim`)
  and proves `poolClosedDicts_sim`, `specializeClosures_sim`, `shortApply_sim`,
  `ownedProjection_sim`, `scalarHandlers_sim`, `tryUnitArm_sim`, and the
  6-pass pipeline theorems `optimizeAll_sim` and
  `optimizeAll_translate_correct` (composing with `Bytecode.translate_correct`
  and pinned in `Formal/Axioms/Bytecode.lean`). As with `translate_correct`,
  these theorems cover the Lean model passes rather than the Rust
  implementation.
- **Memory machine corrections**: building the bytecode model brought
  `Formal/MemoryMachine.lean` in line with both Reference and the Engine where it
  differed. A
  resumed continuation delivers the handled computation's result to the
  resumer's binding (and resuming from anything but a call is a fault);
  `LoopExit` leaves every frame up to the nearest frame of its loop, delivering
  its value to that loop's binding or, without a value, starting the next
  iteration; `?` on `None` returns `None` from the nearest function boundary;
  a scope closed while discarding frames resumes that discard with its
  original continuation; discarding a loop frame releases its saved
  arguments; a spawned fiber or continued loop enters its function only at
  the function's exact arity; and a `perform` that finds no handler unwinds
  from the frame without its consumed operands instead of releasing them a
  second time.

### The Engine's native code: Cranelift integer loops and pure regions (`vm/flick-vm/src/engine/native/`)

`flick_vm::engine::native` accelerates `verify_bytecode`-verified Engine programs on
native builds (`native-regions` Cargo feature) without introducing `unsafe` in
`flick-vm`:

- **Integer `while` loops (`native_loops`)**: eligible 32-bit integer loops
  (including period unrolling for literal divisors `2..=8` and exact
  `numeric-policy` overflow/division semantics) compile to `wasmparser`-validated
  standalone core WebAssembly importing only from `"flick_vm"`, instantiated
  once per prepared program via `wasmtime` + Cranelift. Aliased `Ref`/`Var`
  cells, non-`Int` inputs, active scheduler state, fuel boundaries, or forced
  bailout hooks return cleanly to the interpreted Engine with unmodified inputs and zero leaks
  (`vm/flick-vm/tests/native_loops.rs`).
- **Pure regions (`native_regions`)**: eligible pure call regions compile into
  the same validated core WebAssembly module with native locals, direct calls,
  a typed closure table, curried application devirtualization, closed-record
  slot loads and 1-word nominal wrappers. They run over the words of the
  `FlatHeap` itself: older objects are only read, new ones have exact counts,
  and the heap adopts them when the call returns. Any guard miss, trap or fuel
  boundary forgets the new objects and replays on the interpreted Engine
  (`vm/flick-vm/tests/native_regions.rs`, `flick/tests/cli/vm_native.rs`).
  Performing an operation of class `tail` calls the closure of its arm. For a
  handler of the interpreter the Engine looks the arm up before the call of the
  region, with the lookup of the interpreter; none of these can come or go during
  the call. A region runs only arms from which no `perform` can be reached: in the
  interpreter the handlers inside of the arm's own do not answer there. Such an
  arm has no frame of its own, and what stops it in the middle replays the whole
  call (`vm/flick-vm/tests/native_regions_support/heap_operations.rs`).
  A region installs a handler itself when it is known which closures `handle`
  gets. The handler is a new object, and an operation looks for one of these
  before it asks for the arms above. For an arm of class `abort` or `control` the
  functions up to the handler return one after the other, and each keeps what its
  slots hold in a new object. The list of these objects, with the handler as the
  last one, is the continuation. Going on with it runs, for each object, a copy of
  the function that starts after the call. A continuation has one owner: the arm
  may only call or drop the slot that holds it, or else the interpreter installs
  the handler, as it does when a `try`, a strict generator or a list function can
  be between an operation and its handler. A call that leaves native code turns
  handlers, functions and continuations into those of the interpreter; one with
  more than 64 continuations inside of each other is replayed instead
  (`vm/flick-vm/tests/native_regions_support/heap_control.rs`, which leaves at
  each point and compares with the Reference).
- **Live hot-swap invalidation**: `NativeRegionCache` implements
  `RegionInvalidator`, evicting compiled native regions whenever a referenced
  binding is hot-swapped, rolled back, or unloaded (`vm/flick-vm/tests/hot_swap.rs`).
- **Guarantee status**: native code is **differentially tested, not proved in Lean**;
  see [VM tiers, live sessions, and images](sessions.md#1-execution-tiers-proved-vs-differential-guarantees).

### Per-module VM images and live module unloading (`vm/flick-vm/src/image/`)

`flick_vm::image` serializes a selected set of modules (or an entire live
`VmSession`) into a self-framing binary container (`FLKM` magic, format version,
exact `compiler_hash` and `memory_ir_hash`, explicit non-overlapping section
directory with strict bounds checks) containing closed module interfaces
(`flick_core::iface::Interface`), memory-IR slices (`flick_ir::memory::Program`),
the SHA-256 of the memory-IR bytes, global table entries, a sharing- and cycle-preserving heap snapshot (`HeapSnapshot`), and
the service requirements derived from reachable code. Version 2 requires
this list and rejects version 1. See [module and session images](sessions.md).

- **Version and structural checks**: loading requires both `compiler_hash` and
  `memory_ir_hash` to match exactly (reporting both expected and found digests
  on mismatch, with no cross-version migration), checks that every imported
  external module is already loaded in the target VM with an identical closed
  interface, validates all section bounds, indices, tags, and non-cell
  acyclicity without panicking, and rolls back all allocated slots on any load
  error.
- **Code is checked when it runs**: loading rejects an image whose memory-IR
  bytes do not have the recorded digest, and validates the memory IR. It prepares
  no bytecode. Each run prepares the bytecode of its entry and passes it through
  `verify_bytecode` before the first instruction, and native code is compiled
  only after that check. Bytecode that fails is an error of the run, not of the
  load. The digest finds damage; anyone can compute it, so it authenticates
  nothing.
- **Host resources**: live host and runtime handles (`Data::ForeignHandle`,
  `Data::ForeignCycle`, open file/process tags `$vm_file`, `$vm_fs_file`,
  `$vm_process`, sockets/timers, live fibers/continuations/arenas/vars/iterators)
  are never serialized; saving a global that reaches one fails with the root
  global name and exact field/index path (`App.server.socket`, `App.handles[0]`).
- **Live module unloading (`unload_module`)**: removes a module's exported
  interface and global table entries, reports all currently loaded dependent
  modules, keeps values and code still referenced by live closures alive via
  exact reference counting, and frees retired root-arena cells/lazies and
  retired `CodeId`s once no live closure or root references them so per-module
  heap inventory reaches zero live slots and `Heap::finish` confirms zero leaks.
- **CLI integration**: `flick build --target vm` emits standalone `.fvm` images
  and `flick run --target vm <path/to/image.fvm>` loads and executes them in
  process on Reference or the Engine.
- **Lean impact**: VM image serialization/deserialization and module unloading
  add no new `Operation` or `Exit` form and do not alter typing, effects,
  regions, or ownership-IR semantics; all Lean proofs in `formal/` remain
  unaffected.

### VM sandbox, resource limits, and verifier (`vm/flick-vm/src/sandbox/`)

`flick_vm::sandbox` enforces host-controlled capabilities, execution resource
budgets, and pre-execution structural verification across VM sessions, `.fvm`
images, and Engine register bytecode (`#992`):

- **Capabilities (`Capability`, `CapabilitySet`)**: covers `fs`, `net`,
  `process`, `env`, `clock`, `random`, `ffi`, and `plugins`. Pure computation
  and console output (`Host.Console`, `PrintLine`, `StdoutWrite`, `StderrLine`)
  are always allowed; `CapabilitySet::default_untrusted()` / `pure()` denies
  all eight host capabilities. Linking a `.fvm` image or `VmSession` phrase
  that reaches a denied capability fails before execution with
  `SandboxError::CapabilityDenied { capability, binding, span }` carrying the
  preserved `Program::op_spans` span. Denied operations reached dynamically
  through `HostContext`/`VmHooks` or the host bridge unwind cleanly (running
  LIFO scope finalizers with zero leaks) and surface as typed capability
  denials without corrupting the session.
- **Resource limits (`ResourceLimits`)**: host-owned `fuel`, `heap_bytes`,
  `wall_time_ms` (via a pluggable `WallClock` trait defaulting to
  `std::time::Instant` on native targets and an embedder clock on `wasm32`),
  and `max_stack_depth`. Exceeding any limit triggers an uncatchable unwind
  that runs registered scope finalizers in LIFO order under a bounded cleanup
  grace budget, releases all frame roots with zero leaks, restores the session
  heap baseline, and reports `Error::LimitExceeded(LimitKind)` /
  `EvalOutcome::LimitExceeded` while leaving the `VmSession` intact for
  subsequent evaluations.
- **Verifier security boundary (`verify_bytecode`, `verify_image`)**: `#988`'s
  `compiler_hash` and `memory_ir_hash` header digests are *compatibility*
  checks only, **not** a security boundary. `verify_image` /
  `verify_image_bytes` (with iterative CBOR depth/item budgeting before
  deserialization) and `verify_bytecode` (checking function/code/global/tag/
  dictionary-field/loop/operation indices, register and var slot bounds,
  branch targets, terminators, call/closure/host-service arities, and handler
  frame invariants) form the security boundary. Any future native/JIT region
  compiles exclusively from `verify_bytecode`-verified bytecode, and its
  allocations count toward the heap limit.
- **Fuzzing & native/wasm32 parity**: `vm/flick-vm/tests/fuzz_vm.rs` (wired into
  `just fuzz` alongside `flick-core --test fuzz`) tests a checked-in corpus of
  malformed images and bytecode plus multi-threaded mutation fuzzing
  (`FLICK_FUZZ_ITERATIONS`). All modules under `vm/flick-vm/src/sandbox/` avoid
  OS-only assumptions so browser `flick-vm-wasm` (`#997`) shares the exact
  same capability, limit, and verifier behavior.
- **Lean impact**: sandboxing, resource metering, and pre-execution bytecode/
  image verification introduce no new `Operation` or `Exit` form and do not
  change typing, effects, regions, or ownership-IR semantics; all Lean proofs
  in `formal/` remain unaffected.

## 2. Owned tokens and objects

An immediate value has no heap object. A string, arbitrary-sized integer or constructed value has
an object identity, a positive reference count, and owned fields. Every
owned root token and every owned field contributes exactly one reference.
Two equal values need not have the same identity. Cloning a syntax tree
neither allocates nor duplicates a language object.

The model's owned object tokens are opaque and non-copyable. An observable
object identity is diagnostic data, not a constructor for another owned
token: only a counted duplication or projection may create such an alias.
Comparing operand multiplicities with the total reference count alone is
insufficient, because that count also includes existing internal edges.

Audit result for data identity and record field order (issue #740):

- **Value equality vs. object identity**: `vm/flick-vm/src/stdlib/primitives/operators.rs`
  (`equal`) compares `Data::Record` order-independently, skips GADT held
  dictionary suffixes, compares `Value::Cell` and mutable arrays by identity (a
  cell is equal only to itself, as `Ref.same` observes), and uses `seen.insert((a.id, b.id))` solely as an internal memo/cycle
  guard that cannot alter results on finite Flick data. No counted primitive
  exposes the heap `ObjectId` of a data value, record, or tuple.
- **Canonical structural record order**: `flick-core/src/opt/perceus/source/expression_lowering.rs`
  lowers record literal field expressions into ANF locals in **source order**
  before sorting `Operation::Record { fields }` into canonical UTF-16 label
  order, so permutations of the same evaluated fields allocate the exact same
  canonical `Data::Record` layout. `vm/flick-vm/src/stdlib/primitives/records.rs`
  (`record_extend`, `record_remove`, `record_project`, `record_merge_disjoint`)
  canonicalizes structural records (JS array-index keys ascending, then UTF-16),
  and `schema_data.rs` uses UTF-16 order for sorted record/XML views. `Json`
  and `Record.ReadonlyRecord` retain separate insertion-order maps.
- **Lean proofs**: `Formal/MemoryPass.lean` and `Formal/MemoryInsert.lean` are
  unaffected because `Operation::Record` keeps the same operand-consumption
  shape; core record order-independence and source-order elaboration are proved
  in `Formal/RecordOrder.lean` (recorded in [`core.md`](core.md#structural-records-and-data-values-no-identity-or-observable-field-order)).

The current memory IR has ANF `Let` instructions and `Return`/`Branch`
exits. Each local is single-assignment on a path. Before insertion, a local
can be used any number of times. After insertion:

- each parameter starts with one owned token;
- `Dup x` requires an existing token and produces one additional token;
- `Drop x` consumes a token; a zero object count releases its fields and
  storage, recursively (implemented iteratively in the model);
- `Construct tag fields` consumes one token per field, including repeated
  occurrences, and returns a new owned object;
- `ConstructWithDicts tag fields dicts` also consumes every evidence token.
  Its physical fields are the ordinary prefix followed by the evidence
  suffix, with an explicit ordinary-field count. Projection and destruction
  still include **all** physical fields. Existing `Construct` wire shapes
  remain unchanged and mean that all supplied fields are ordinary;
- `Project object i` borrows its receiver and returns an owned field token.
  The field must be retained **before** the receiver's last token is dropped;
- `Record` consumes its values in written label order; `Field` borrows its
  receiver and returns an owned value by label. A tagged constructor's
  implicit `_tag` yields its full nominal identity string; a record's actual
  `_tag` remains an ordinary field, with no synthetic string allocation. The
  comparison that the compiler writes for two constructors without fields reads
  no `_tag`: it is `Same` or `NotSame` of the values themselves;
- `FieldSlot object label slot` has the same ownership and lookup semantics as
  `Field object label`. The slot hints at the label’s position in VM storage.
  Reference and the Lean model erase the hint. The Engine reads that position when
  the stored label matches. Otherwise it looks up the field by name.
- `Return x` transfers one token to the caller, not to an implicit collector;
- `Branch condition yes no` consumes an immediate Boolean token and runs
  exactly one successor with the remaining tokens. It never duplicates the
  entire environment for both paths.

Returned heap values remain live until the caller explicitly drops them.
The model's `finish` check reports remaining objects; it must not sweep them
away. Invalid tokens, stale identities and double release are errors, not
successful zero-live-object results. Lifetime counters are observed from
explicit operations, never inferred only from allocations minus frees.

The static token validator is independent of insertion and checks both
branches. It proves a property of the annotation stream, not dynamic field
types, reference counts, source translation or all paths of the language.
`Formal/MemoryPass.lean` proves selected-path and prefix safety for its
token projection from fresh function parameters. `Formal/MemoryInsert.lean`
proves whole-block balance of its executable cached insertion algorithm
before output validation. The proof derives the pending-receiver successor
inventory; it does not assume output acceptance or next-state correctness.
Its function-entry corollary requires distinct parameter names, as Rust
does, but permits fresh names to be reused in disjoint branches. Arbitrary
finite local width, repeated operands/evidence and every selected-path
prefix are covered. Pending-reuse operand distinctness concerns local
names, not heap-object aliasing: runtime uniqueness and layout checks
remain necessary. These local-token and insertion theorems (`Formal/MemoryPass.lean`,
`Formal/MemoryInsert.lean`) are not verified extraction from Rust or proofs of
physical reclamation; operational `MemOp`, heap, and exceptional-unwind rules
are mechanized separately in `Formal/MemorySoundness.lean` and
`Formal/MemoryMachine.lean` (§6).

### Calls, captures and execution roots

A memory `Program` contains named zero-argument global initializers and
numbered code functions. Qualified module/binding identities remain
separate through JSON/CBOR; flattening both with a dot would be ambiguous
for generated names. Program validation checks every code body, code/global
reference and direct-call arity before execution, including unselected code.

`Closure code captures` consumes the capture tokens. Its code takes exactly
two parameters, **owned closure self and owned argument**. `Apply` transfers
both into that frame; it does not secretly clone the environment. Capture
reads are ordinary borrowed projections from self. A local recursive name
refers to the outermost closure's self token; later curried stages capture
that token instead of rebinding the name to their own inner self. No closure
owns itself through a stored field. Closure storage is distinct from tagged
constructor storage and cannot be repurposed by `Reuse`.

`Task code captures` has distinct storage and code with the owned task self
and Unit as parameters. `Await` runs its body afresh on every await; it does
not memoize a result. `Apply` rejects a task, and `Await` rejects an ordinary
closure. Task storage is also ineligible for constructor reuse.

Expression-valued conditionals use direct helper `Call`s with the condition
and the union of free branch locals as parameters. Existing `Branch` and
Perceus liveness dispose of unused parameters on the selected edge. The
caller continuation is emitted once, not cloned into both branches. Capture
discovery respects local/pattern/recursive binders and includes dictionary
references that are not ordinary `ExprKind::Local` nodes. Calls retain source
`arg_first` order and short-circuiting.

The program interpreter uses an explicit frame stack and one fuel counter.
Each initialized global has one owned cache root; `Global` retains it, and
teardown drops every initialized cache root. An initializing/ready state
detects initializer cycles. Consumed operands remain explicit scratch roots
until an operation commits. Runtime error or exhausted fuel drains scratch,
pending results, queued arguments, suspended frames and global roots by
ordinary drops, after detaching the root cell arena as specified in §5,
not by sweeping heap storage. External aliases survive.
The older standalone `execute(Function)` deliberately leaves error roots
observable; it is not the program runner's unwinding contract. Both
`Heap::dup` and standalone `execute(Function)` still enforce frame-limited
reuse-token isolation (`Error::ReuseTokenEscape`) on entry arguments,
`Instruction::Dup`, `Exit::Return`, `Exit::Branch`, and ordinary operation
operands.

A successful returned value remains caller-owned. Code IDs are local to an
execution; returned closures are safely inspectable/droppable but cannot be
invoked by a different `execute_program` run. A persistent host runtime is
not implemented by reinterpreting those IDs. Lazy global caching alone is
not a proof of the full compiler's lexical initialization scheduling.

Currently lowered source includes ordinary globals/lambdas, curried/local
recursion, applications, value `if`, short-circuiting, data construction,
tuple/record destructuring, records, explicit/context dictionaries and
scalar primitives, tasks/await, tail/abort and return/error handlers, and
`Ref.make/get/set/modify/same`. The known
read-only `show` and Ref intrinsics discharge their defensive-copy adapters
through immutable owned-value semantics: reads retain, and replacement
changes the cell slot, not an immutable value. No value is exported to an
unmodelled host. Unknown foreign ownership adapters are not silently erased.
BigInt literals, negation, comparison and show are unbounded. The memory IR's six
BigInt arithmetic operators (`+`, `-`, `*`, `/`, `%`, `**`) also use exact signed
arithmetic without a machine-integer domain limit. Division truncates toward
zero; remainder has the dividend's sign; both operators yield zero for a zero
divisor. A negative exponent produces the specific `BigIntNegativeExponent`
defect, not a typed raise or an unsupported-operation result. This does not
assert identical native diagnostic rendering or support for other BigInt FFI.
The program runner charges digit work before performing it and keeps operands
in scratch until result delivery or ordinary error/fuel cleanup. The older
standalone function executor retains its intentionally unfueled diagnostic
contract; it is not a way to bypass the program runner's fuel accounting.

Audited pure global `BigInt` bindings require genuine checked declaration facts
for both a primitive input and a `BigInt` output. Their counted conversion follows
[ECMA-262 2025](https://tc39.es/ecma262/2025/multipage/numbers-and-dates.html#sec-bigint-constructor-number-value):
Int converts exactly, BigInt retains its owned identity, Bool becomes 0 or 1,
and finite integral Float converts its exact binary64 value, including `-0` and
the maximum finite magnitude. String uses the specified whitespace and integer
grammar, not the broader source-literal normalizer: empty trimmed text is zero,
signs apply only to decimal digits, and separators/suffixes/fractions reject.
Non-integral or nonfinite Float, invalid String, and Unit produce distinct
RangeError, SyntaxError and TypeError semantic faults, not typed raises or
unsupported-operation results. The constructor remains cold until application;
every tested fuel prefix releases execution-owned roots while preserving callers.

Input/result defensive-copy bits are discharged only after both type proofs;
metadata alone is not authority. Object/Ref/JsValue coercion still needs its real
`ToPrimitive` behavior and remains a separate lowering obligation, not a source
ban or an assertion that those values cannot convert. Existing lone-surrogate
string-representation limitations are unchanged. Go currently registers the
canonical Int conversions `Numeric.bigint_of` and `Instances.bigint_of_int`, not
arbitrary custom global declarations. These conversions do not establish whole
corpus coverage, native diagnostic rendering, or Rust/Lean correspondence.

### Owned dictionaries and structural views

Counted dictionaries are distinct from records. `Dictionary` consumes eager
values and unary getter closures in written evaluation order. `Method` borrows
its receiver: an eager entry is retained, while a getter is called with the
actual dictionary under the lookup caller's owner/evidence context. Getter
results are not cached. In particular, a returned default function may own its
dictionary without forming a dictionary-to-cached-method-to-dictionary cycle.
Construction closures capture context dictionaries, never unfinished self.
Ordinary field access, projection, record patterns and updates do not force
getters or treat a dictionary as a record.

Explicit instance methods are evaluated eagerly. Defaults and superclass slots
are getters. Default application passes actual self, signature-extra evidence,
then the method's own evidence. A default with no own evidence returns its real
value; it is not eta-expanded over an ordinary argument. Context dictionaries
retain the existing unary-curried ABI. `CallSite` uses all-eager dictionary
entries for its two class members; its source metadata is unchanged. Primitive
row evidence is an owned list of labels, not a method dictionary.

`Structure` borrows a record or exact tuple (Unit for the empty tuple), checks
its expected field count, and returns owned `(is_record, values, labels)`
tuples. Record labels use UTF-16 sort order; tuple labels are Unit. Nominal data,
lists, closures and dictionaries are not structural views. Traversal, sorting
and partial construction are metered with owned intermediates rooted explicitly.
Structural `Eq`, `Ord`, `Hash` and `Show` methods are generated as ordinary
owned closures and calls over these views. Field methods, not raw payload
comparison, determine class dispatch. Equality and lexicographic ordering
short-circuit; structural hashing wraps `h * 31 + field_hash` from seed 11.
Show preserves record labels versus tuple syntax. Ord/Hash superclass
dictionaries are getters over the field dictionaries' `$Eq`, consistently with
ordinary instances and the Go runtime. JS regression tests pin cold
construction and forcing failures at superclass lookup, not at construction.

Derived methods similarly use explicit qualified constructor tags and ordinary
payloads; held evidence, when present in the layout, is an ignored suffix, not
a payload field. Constructor declaration order determines comparison and the
initial hash seed. Field evidence is constructed once per invocation after a
matching non-nullary variant is selected; nullary and constructor-mismatch
paths do not force it. No derived-method cache creates a self-owned dictionary
cycle. An opaque alias without constructors forwards through its representation
dictionary. GADT derivation still follows the checker's existing restrictions:
it does not invent evidence for existential fields or held constraints.
Show parenthesizes a spaced constructor argument unless it already starts with
`[`, `(`, `{` or a quote.

`memory_dictionaries.rs` and `memory_source_dictionaries.rs` cover actual-self
dispatch, separate own/signature-extra evidence, value defaults, context
currying, recomputation, returned methods, caller context, typed faults and fuel
prefixes with external aliases and actual occupied-slot zero. Separate
structural/derived tests cover custom field methods, superclass reads,
short-circuiting, recursive instances, representation forwarding and interrupted
field factories. These do not constitute whole-corpus coverage.

The exact primitive compare/hash/equals adapters preserve their full declared
metadata. Comparison is NaN-last, compares strings by UTF-16, and handles
unbounded BigInts without narrowing. Hashing follows `runtime/src/rt/hash.ts`
and Go, not the older core helper; scalar and exact Ordering representations
are implemented. Other raw structural/nominal foreign hash or comparison values
still need a faithful representation/FFI contract and fail explicitly instead
of producing a dummy result. Most row operations, other foreign bindings and
whole-corpus execution remain full-M1 obligations. The generic Lean token
algebra applies to the operations'
consume/borrow lists; it does not prove getter heap acyclicity or VM execution.

The known pure `listShow` binding is lowered to a closed recursive template
using ordinary closures, matches, calls and concatenation, not an uncounted
host callback or a new VM intrinsic. Its complete callback/copy/stage/shape
adapter is checked against the declared builtin contract. Elements remain
immutable counted values, and callback arguments are independently owned;
this discharges only that known adapter's defensive-copy obligations.
Callbacks run once per element, left to right; empty input never invokes
one, and returned strings are concatenated verbatim. Nested list instances,
custom Show dictionaries, partial application, captures and error/fuel
unwinding use the existing ownership machinery. This is a quadratic-copy
baseline: bound flat-list tails cumulatively copy Θ(n²) elements, and
immutable concatenation can cost O(n × output length). Fuel meters the
existing VM and pattern work, not every copied string byte. This support
is not a linear-time or FBIP performance claim, nor support for arbitrary
foreign callbacks.

The exact pure `listMap`, `listEquals`, `listCompare` and `listHash` contracts
also lower to closed ordinary IR. Mapping invokes each callback once before
recursing, and preserves escaped callback results and captures. Equality checks
the complete lengths before any callback, then short-circuits left to right;
ordering is lexicographic and stops at the first non-EQ result. List hashing
wraps `h * 31 + element_hash` from seed 7. All six live adapter records, including
rank-two and NonEmpty mapping, are pinned with their complete metadata. These
are still quadratic-copy baselines, not general FFI or FBIP support.

`String.join` similarly lowers to a closed recursive template over immutable
counted strings. Empty input returns empty text, a singleton is unchanged,
and the separator occurs only between parts. Its complete pure, two-argument
adapter is checked, including both copy contracts. Partial application keeps
the separator owned; repeated calls and every fuel prefix through success
are checked with an independent external separator alias. It shares the
quadratic-copy limitation above and does not add a new VM intrinsic.

Constructor applications receive dictionaries before ordinary fields through
the existing unary application ABI. At saturation, counted storage places
ordinary fields first and dictionary evidence afterward. Pattern-bound
evidence is available in guards and bodies. This is deliberately not the
substitution interpreter's internal dictionary-first payload layout.
The boundary is stored explicitly, never inferred from a field's record or
function shape. Structural equality compares nominal identity and ordinary
payload only; evidence contents and widths do not participate. An ordinary
record-shaped payload is still compared normally, and ordinary closure
payloads remain unsupported. Primitive identity equality recognizes a
payload-free constructor by its ordinary arity, even when it owns evidence.
This does not add Show or Ord instances for constrained data.

Stages 2–5 (summarized in §1 above) subsequently lowered `Option?`, local
mutation (`let mut`), strict/lazy comprehensions and `Seq.*`, one-shot
`control`/`resume` handlers, dynamic/memoized `Layer`s, scoped LIFO finalizers
and owned work, and opt-in bridged host bindings (`lower_roots_with_foreign_bridge`).
Closed-world lowering (`allow_foreign_bridge == false`) still reports unknown
foreign bindings with their original source spans instead of silently erasing
them, never replaces a task with an ordinary lambda or a nonlocal return with
a helper return, and leaves no corpus-gap manifest weakened.

### Typed failure and exceptional roots

`Try` consumes a body closure and an error-dispatch closure. The body is
called with Unit only after installing the catch. A normal return drops the
unused handler; a raised payload removes the catch before invoking its
handler. Pattern selection, Or bindings and guarded fallthrough use the same
match helpers as ordinary matching, except unmatched error dispatch raises
the original payload instead of producing `NoMatch`. Failures in a guard or
selected handler therefore reach an outer try, not the catch that selected
them. A returned task or closure does not retain that dynamic catch.

The known `fromResult` adapter is checked in full. `Ok` and `Err` must be the
nominal Prelude Result constructors with exactly one ordinary field and no
evidence. The payload is retained before releasing its wrapper. Malformed
Results, evaluator faults and fuel exhaustion are not typed failures and
cannot be caught by an ordinary try. Result's `?` lowers through `from_result`,
and `Option?` early return lowers via Stage 2 counted lowering (§1).

The VM roots the raised value and any pending handler before fallible entry
or frame-pop transitions. Abandoned frame locals and catch-owned handlers
are released by ordinary drops, not by executing skipped annotation streams
or scanning reachable objects. Unwind closes the exact saved Scope owner
and restores its predecessor; Within restores selection without closing the
selected owner. A failed Ref.modify callback does not commit a replacement.
A failed global initializer removes its in-progress cache marker, allowing
a caught attempt to be retried. Unwind consumes ordinary execution fuel;
final root cleanup runs even after fuel exhaustion.

`execute_program_outcome` and `execute_main_program_outcome` report stdout
with `Returned(Value)`, `Raised(Value)` or `Fault(Error)`. The first two
transfer one caller-owned token after execution roots have been released;
a fault retains no language payload. Source counterparts
`run_main_counted_outcome` and `run_file_counted_outcome` take the caller's
heap: compilation/lowering errors remain outer errors, and returned or
raised values must be explicitly dropped before `Heap::finish`. External
aliases survive. Legacy success-only wrappers retain their signatures,
release an uncaught typed payload and return a nonowning `UnhandledFailure`
error; they still do not expose stdout preceding failure.

The existing source calculus defines this error behavior. While the Stage 1
token-checking and insertion theorems (`Formal/MemoryPass.lean`,
`Formal/MemoryInsert.lean`) cover normal-path token balance only, operational
frame unwinding and LIFO finalizer ordering are mechanized in
`Formal/MemorySoundness.lean` and `Formal/MemoryMachine.lean` (§6); Rust
compiler lowering and VM execution remain validated by tests rather than proved.

### Owned operation-handler boundaries

Operation lookup selects the innermost active handler with an arm for the
requested operation, not just its effect. A source partial application owns
its dictionaries and preceding arguments in ordinary counted closures;
lookup happens only at the first runtime stage, in that call's context.
Unmentioned operations pass outward. Complete service providers are not
partial handlers and remain shadowing boundaries. Legal operation names,
including `__proto__`, are ordinary own fields in the JS runtimes.

An activation owns its operation, return and error functions. A tail call
parks its crossed frames as explicit roots and invokes the arm outside that
handler and those frames, with the handler's outer owner and evidence.
Success restores the parked body; an arm failure discontinues it before
propagating outward, bypassing catches in the body and that handler's own
error arms. Abort closes the departed scopes before invoking its arm and
does not apply the handler's return function. Normal body return removes
the activation before calling that function. At the raw memory-IR boundary,
a zero-invocation operation can return its installed owned value without an
invented Unit application. Source effects still require a runtime arrow
(`FLICK-E006`); this does not admit constant effect declarations.

Pending curried invocations, parked segments and targeted discard worklists
remain explicit owned roots. Transfers and frame unwinding consume fuel;
terminal cleanup drains active and parked roots even after exhaustion,
without sweeping heap storage or dropping caller-owned aliases. Source
regressions cover constrained operations, delayed tasks/closures, outer
contexts and independently specified outcomes across both profiles, with
fuel-cut checks after explicitly releasing returned or raised values.
The Lean insertion theorem accounts for the listed operand multiplicities,
not the dynamic correctness of these VM transfers or their physical heap.

### Constant Layers and complete providers

`ServiceTag(key)` allocates an opaque counted nominal tag, not a language
String or record. A heap-local weak index canonicalizes live tags for the
same key; the index owns no language token. Last release retires its exact
key/object entry while freeing the tag. External aliases can preserve its
identity across executions sharing that heap, without a permanent tag root.
`LayerSucceed` consumes a tag and implementation into one counted immutable
Layer allocation; ordinary iterative destruction releases both fields.
Neither tag nor Layer exposes fields or qualifies for constructor reuse.

`LayerMerge` consumes two Layer tokens into an immutable counted graph node.
Shared branches retain independently owned edges. Merge and override use
rightmost service precedence; a selected complete implementation never falls
back to another branch merely because its method is absent. Lookup traverses
right-first with an explicit worklist and charges every visited node to fuel,
including repeated shared-DAG visits. Graph destruction is iterative. Merging
does not invoke methods, build acquisitions or install nested provider owners.
All branches run under the single owner opened by their enclosing `LayerRun`.

`LayerRun` owns its Layer while installing a complete provider, opens a real
owner, and invokes the original callback with Unit. It accepts any otherwise
supported callback body, not a recognized AST template. A matching provider
stops lookup before validating the selected record field: a missing field or
nonrecord implementation faults rather than falling through to an outer
provider. Unlike tail-handler arms, Layer methods keep the caller's frames,
owner and evidence active, including the provider itself for same-service
recursion. Their dictionaries and arguments use the existing rooted unary
invocation queue.

Provider exit removes its dispatch entry, closes the exact saved run owner,
restores the previous selection, and releases the Layer before delivering
the still-owned result or failure. The same boundary is traversed during
abort and tail discontinuation; parked providers remain owned but inactive.
Terminal fault/fuel cleanup drains registrations even when callback entry
failed before installing a frame. Scope/Within restoration, abandoned global
initializers and failed Ref.modify retain their existing unwind contracts.

Only the exact internal `layerSucceed`, `layerMerge`, `layerOverride` and
`layerRun` foreign adapters are
accepted. Their complete modes, stages, callback/copy metadata and nested
shapes are checked against the live builtin declarations. LayerRun's result
copy obligation is discharged by immutable counted values with independently
owned aliases and uniqueness-gated reuse; no value crosses a mutable host
boundary. This is not generic foreign-copy erasure or support for effectful
or memoized builders, parallel build/release, finalizers or cancellation.
The dynamic provider/heap semantics are tested, not proved by the Lean
insertion theorem.

### Root services

The counted main runner first evaluates the global `Host.live` and installs
the Layer it gives as the root provider `Σ₀` of `core.md` (premise G3). No
frame holds it: an operation that no frame's provider or handler answers is
answered by it, under the root owner, keeping the performer's frames, owner
and evidence as a frame provider does. Cleanup releases it with the other
execution roots. A service outside it is still a `MissingHandler` defect.

Its host primitives are intrinsics on a fixed host, the same as the
evaluator's natives: `stdoutLine` and `stdoutWrite` write the captured
stdout, `stderrLine` borrows its text and writes nothing, `platformEnv`
allocates `None`, `platformVars` and `platformArgs` an empty list, the wall clock reads
1 750 000 000 000 ms and the same instant in nanoseconds, the monotonic clock
0 ns, and every `flickNext` draw is 0.5. The host has no processes:
`processSpawn` stops the run as an unsupported operation. `platformEnv`, `platformVars` and `platformArgs` allocate their result
afresh in Flick's representation, which discharges the host result copy and
shape conversion of their bindings; this is not generic foreign-copy erasure.

### Pattern selection and immutable updates

`Match object pattern` borrows its receiver and returns a counted tagged
`$match` result: a Boolean followed, on success only, by independently owned
bindings in sorted common-name order. Shared iterative validation rejects
duplicate binders on one successful path, empty/inconsistent Or patterns,
duplicate record-pattern labels and inconsistent constructor arities, even
in unselected code. It is not a type or exhaustiveness proof.

Matching first selects nonowning locations, including virtual list segments.
Failed alternatives retain no values and allocate no language objects.
Only whole-pattern success commits retained bindings and fresh counted list
tails. Every intermediate owner remains in explicit VM scratch roots until
transferred; fuel exhaustion or error drops those roots normally. Traversal,
retries, normalization and materialization use the execution's existing fuel.
Opaque handle bindings copy metadata without dereferencing closed storage.

Or patterns commit the first successful alternative's bindings; a false
guard proceeds to the next arm, not another alternative. Direct arm-suffix
helpers evaluate the scrutinee once, preserve the original outer environment
for fallthrough, and emit each body and caller continuation once. Float
patterns use numeric equality (signed zeros match, NaN never matches), not
IR literal identity. BigInt patterns use unbounded numerical equality.
`MatchFail` is a zero-argument runtime error for a missing arm, not an
invented successful value. Unsupported parameter/let destructuring remains
an explicit lowering error rather than an assumed successful match.

`Update` consumes the base and every written replacement, evaluates them in
source order, and preserves the original field order. It replaces existing
labels only. When reuse is enabled (`Heap::new()`) and the base record is
uniquely owned (`references == 1` — noting that any alias held by another local,
closure, `Ref`, `Arena`, or replacement operand itself raises `references > 1`),
`Update` charges fuel before mutating, moves the new field values into the
existing `Data::Record` slot in place (incrementing `Stats::reuses`), and
releases overwritten old field values normally. Otherwise (`references > 1` or
`Heap::without_reuse()`), it increments `Stats::reuse_fallbacks` and allocates
a fresh record while preserving shared bases and all external aliases unchanged.
Raw IR duplicates use the last replacement and still release every overwritten
input (checked source rejects duplicate labels). Matching/update retain the
current program-only fuel/cleanup contract; standalone `execute(Function)`
rejects them with `NeedsProgram` rather than running an unmetered variant.

## 3. Insertion and reuse

For an existing local with `u` consuming occurrences in the next operation
and continuation liveness `k ∈ {0,1}`, Stage 1 insertion (`perceus::insert`) emits

```text
copies(u, k) = u - (1 - k)       (saturating natural subtraction)
discarded(u, k) = 1 if u = 0 and k = 0, otherwise 0
1 + copies(u, k) = u + k + discarded(u, k)
```

Copies precede consumption. A last borrowed receiver is released after
projection, not before it. A value live only in one successor is dropped
on the other edge. Liveness is path-sensitive; adding the syntactic uses
of both successors would over-retain it. Stage 1 keeps the immediate-borrow
reuse opportunity (a last borrowed receiver immediately followed by a
constructor) 1-to-1 with `Formal/MemoryInsert.lean`.

Stage 2 (`perceus::optimize_reuse`, enabled by default in `perceus::lower*` and
disabled in the baseline entry points `perceus::lower*_without_reuse` /
`run::counted_main_without_reuse`) performs **frame-limited FBIP reuse** over
token-balanced memory IR:

1. **Direct saturated constructors and tail branches.** Source lowering emits
   saturated constructor applications (`Con` and `Dicts(Con, dicts)`) directly
   with `arg_first` evaluation order instead of curried closure chains, and
   lowers tail-position conditionals (`if`/`Block`/`Lift`) to inline
   `Exit::Branch` without duplicating continuations. Partial constructor
   applications retain their curried closure lowering.
2. **`DropReuse` token detachment.** Whenever a dead `Drop(x)` targets a local
   statically shaped as a tagged constructor/tuple/list or record (excluding
   immediates, closures, tasks, strings, `BigInt`, dictionaries, and synthetic
   `$match` wrappers) and a compatible `Construct`, `ConstructWithDicts`, or
   `Record` allocation is reachable in the same frame, `Drop(x)` is rewritten to
   `r = DropReuse(x)` for a fresh local `r`.
3. **Immediate child drop and uniqueness restoration.** At runtime, when `x` is
   uniquely owned (`references == 1`) and is a `Data::Tagged` or `Data::Record`
   object, `DropReuse(x)` replaces `x`'s payload with an empty 0-child
   `Data::ReuseToken { kind, capacity }` and **immediately drops all old child
   fields** at the original `Drop(x)` position. This preserves observable drop
   and cleanup order and restores child uniqueness (`references == 1`) before
   recursive calls (such as `map`, `reverse`, `filter`, `tree_map`, and
   `bst_insert`). When `x` is shared (`references > 1`), non-reusable, or reuse
   is disabled (`Heap::without_reuse()`), `DropReuse(x)` executes a normal drop
   and returns the immediate sentinel `Value::ReuseNull`, leaving every external
   alias untouched.
4. **Control-flow pairing and escape rejection.** The fresh reuse token `r` is
   paired along every control-flow path with either the first compatible
   allocation — rewritten to `Reuse`, `ReuseWithDicts`, or `ReuseRecord` — or an
   immediate `Drop(r)` at entry of non-allocating branches (including partial
   match arms, dropped filter branches, wildcard/guard arms, and early exits).
   Reuse tokens (`Data::ReuseToken` and `Value::ReuseNull`) are strictly
   frame-limited: returning, duplicating, inspecting, or storing one as an
   ordinary operand faults with `Error::ReuseTokenEscape` and releases all roots
   cleanly. On early typed failure, defect, handler `abort`/`control`
   discontinuation, cancellation, or fuel cut, unwinding drops any live
   `ReuseToken` in the frame cleanly with zero child drops, zero leaks, and zero
   double-frees.

### Uniqueness, layout, and fallback rules

- **`Reuse` / `ReuseWithDicts`** consumes the candidate (either a
  `Data::ReuseToken { kind: Tagged, capacity }` or a live `Data::Tagged`) and
  the new ordinary and dictionary field tokens. Reuse occurs in place iff
  `heap.reuse_enabled && references == 1 && capacity == fields.len() + dicts.len()`.
  Tag equality is not required (cross-tag same-capacity constructors such as
  `Red`/`Black` reuse in place), and `ReuseWithDicts` updates the ordinary vs
  evidence partition metadata together with the tag and fields. Otherwise the
  candidate is dropped, `Stats::reuse_fallbacks` is incremented, and a fresh
  `Data::Tagged` is allocated.
- **`ReuseRecord`** consumes the candidate (either a
  `Data::ReuseToken { kind: Record, capacity }` or a live `Data::Record`) and
  the new `(label, value)` pairs. Reuse occurs in place iff
  `heap.reuse_enabled && references == 1 && capacity == fields.len()`. Otherwise
  the candidate is dropped, `Stats::reuse_fallbacks` is incremented, and a fresh
  `Data::Record` is allocated.
- **In-place `Update`** reuses `Data::Record` in place iff
  `heap.reuse_enabled && references == 1`; otherwise it falls back to fresh
  allocation and increments `Stats::reuse_fallbacks`.
- **Forbidden storage kinds.** Closures, tasks, strings, `BigInt`, dictionaries,
  cells, arenas, list slices, and service tags are never repurposed as
  constructor or record storage.
- **Dynamic fallback is mandatory.** Even when static liveness proves a local is
  dead, another local, closure, `Ref`, `Arena`, or operand may alias its object.
  External aliases always retain their original values bit-for-bit across both
  reused and fallback paths.

### Measured allocation and reuse counts (M3)

`flick-model/tests/model/memory_m3_reuse/measurements.rs`
(`m3_allocation_and_reuse_measurements`) executes identical source workloads
across all four required M3 scenario classes (`unique`, `shared`, `early_exit`,
and `cycle`) in both debug and release profiles under the non-reused baseline
(`counted_main_without_reuse` + `Heap::without_reuse()`) and under FBIP
(`counted_main` + `Heap::new()`), asserting identical independently expected
outputs (including untouched shared aliases, LIFO finalizer order, and cyclic
traversal results) and zero leaked live objects after teardown:

| Class | Workload | Profile | Engine | Static reuse sites | Eligible attempts | Runtime reuses | Fallbacks | Baseline allocs | FBIP allocs | Saved | Base peak objs | FBIP peak objs | Peak bytes | Cells detached |
| - | - | - | - | -: | -: | -: | -: | -: | -: | -: | -: | -: | - | -: |
| `unique` | `list_map (N=100)` | debug / release | `flick-model` counted VM | 2 | 101 | 101 | 0 | 863 | 762 | 101 | 145 | 145 | `unmeasured` | 0 |
| `unique` | `list_reverse (N=100)` | debug / release | `flick-model` counted VM | 1 | 100 | 100 | 0 | 964 | 864 | 100 | 146 | 146 | `unmeasured` | 0 |
| `unique` | `list_filter (N=100, 50% kept)` | debug / release | `flick-model` counted VM | 2 | 51 | 51 | 0 | 663 | 612 | 51 | 145 | 145 | `unmeasured` | 0 |
| `unique` | `tree_map (depth=6, 63 nodes)` | debug / release | `flick-model` counted VM | 2 | 127 | 127 | 0 | 818 | 691 | 127 | 171 | 171 | `unmeasured` | 0 |
| `unique` | `bst_insert (N=40 inserts)` | debug / release | `flick-model` counted VM | 4 | 248 | 248 | 0 | 1252 | 1004 | 248 | 125 | 125 | `unmeasured` | 0 |
| `unique` | `record_update (N=100 steps)` | debug / release | `flick-model` counted VM | 1 | 100 | 100 | 0 | 261 | 161 | 100 | 46 | 46 | `unmeasured` | 0 |
| `unique` | `record_rebuild (N=100 steps)` | debug / release | `flick-model` counted VM | 1 | 100 | 100 | 0 | 261 | 161 | 100 | 46 | 46 | `unmeasured` | 0 |
| `shared` | `list_map_shared (N=50, alias checked)` | debug / release | `flick-model` counted VM | 2 | 51 | 0 | 51 | 621 | 621 | 0 | 147 | 147 | `unmeasured` | 0 |
| `shared` | `record_update_shared (N=50, alias checked)` | debug / release | `flick-model` counted VM | 1 | 50 | 0 | 50 | 218 | 218 | 0 | 49 | 49 | `unmeasured` | 0 |
| `early_exit` | `fallible_map_lifo_finalizers (N=20, fail@10)` | debug / release | `flick-model` counted VM | 2 | 0 | 0 | 0 | 136 | 136 | 0 | 67 | 67 | `unmeasured` | 0 |
| `early_exit` | `fallible_rev_lifo_finalizers (N=20, fail@10)` | debug / release | `flick-model` counted VM | 1 | 9 | 9 | 0 | 156 | 147 | 9 | 68 | 68 | `unmeasured` | 0 |
| `cycle` | `ref_self_and_mutual_teardown (3 cells)` | debug / release | `flick-model` counted VM | 0 | 0 | 0 | 0 | 84 | 84 | 0 | 57 | 57 | `unmeasured` | 3 |

Debug and release profiles produced identical deterministic counts on every row
above (24 measured profile rows total).

#### Measurement provenance, unmeasured metrics, and limits

- **Execution engine per counter:** `Static reuse sites` counts eligible
  `Operation::Reuse`, `ReuseWithDicts`, `ReuseRecord`, and `Update` instructions
  emitted in the `flick-core` Perceus-lowered memory IR. Every runtime column
  (`Eligible attempts = reuses + reuse_fallbacks`, `Runtime reuses`,
  `Fallbacks`, `Baseline allocs`, `FBIP allocs`, `Base peak objs`,
  `FBIP peak objs`, and `Cells detached`) is measured directly by the
  `flick-vm` counted VM (`vm/flick-vm/src/reference/`).
- **Explicitly `unmeasured` metrics:** Physical `Peak live bytes`, target-native
  Wasm/LLVM/Native heap allocation and RSS, wall-clock throughput/latency, and
  JS/Go host-GC runtime comparisons are explicitly `unmeasured` here (JS/Go
  runtime performance and comparison belong under `#503`; formal Lean model
  obligations and their boundaries are summarized in §6 below).
- **Provenance and reproduction method:** Recorded on target
  `aarch64-apple-darwin` (`Darwin arm64`) with `rustc 1.95.0 (59807616e 2026-04-14)`,
  `cargo 1.95.0 (f2d3ce0bd 2026-03-21)`, `Lean 4.29.1` (`formal/lean-toolchain`),
  `Node v24.18.0`, and `go1.27.4` using
  `cargo test -p flick-model --test model -- memory_m3_reuse::measurements::m3_allocation_and_reuse_measurements --nocapture`.
  Exact verified HEAD commit SHA and full suite logs are attached in PR `#883`.
- **Limits:** `flick-model` is an abstract counted reference VM, not a physical
  machine allocator or native codegen backend. `peak_live_objects` counts live
  VM heap slots across the entire run (including `Host.live` root-provider
  initialization and active frame-local `Data::ReuseToken` slots, which occupy
  one slot until reused or dropped). In `fallible_map_lifo_finalizers`, 9 live
  `ReuseToken`s sit on active frames when `h == 10` raises and unwinds cleanly
  before `Reuse` executes (0 dynamic reuse attempts); in
  `fallible_rev_lifo_finalizers`, 9 in-place reuses complete (saving 9
  allocations) before `h == 10` raises and unwinds both the reused accumulator
  and LIFO scope finalizers (`fin-2`, `fin-1`, `caught:10`).

Separate M3 regressions in `flick-model/tests/model/memory_m3_reuse.rs`,
`records_and_matches.rs`, and `effects_and_benchmarks.rs` cover shared-input
fallback with untouched external aliases, cross-tag reuse, mismatched-layout
fallback, constrained GADTs with held dictionaries, partial matches with guards,
wildcards, nested patterns, whole-scrutinee aliases, `Error::ReuseTokenEscape`
(including standalone `execute(Function)` and `Heap::dup`), and early typed
errors, defects, handler `abort`/`control` (resume once, discontinue,
`ResumeTwice`), cancellation/timeout, LIFO finalizer order equivalence, and
exhaustive consecutive fuel-prefix sweeps with zero leaks and zero
double-frees.

`Formal/MemoryReuse.lean` proves whole-block token preservation and prefix
safety for `DropReuse` + `pairReuse` across arbitrary finite local width and
arbitrary branch nesting (`pairReuse_preserves_checkTokens`,
`dropToReuse_preserves_checkTokens`, `dropToReuse_prefix_safe`), plus abstract
counted-heap theorems for unique `dropReuse` child release, shared alias
preservation, unique vs fallback reuse and record update, and clean unused-token
drop (`dropReuseHeap_unique_tagged`, `dropReuseHeap_shared_preserves_aliases`,
`reuseTaggedHeap_unique_in_place`, `reuseTaggedHeap_null_preserves_aliases`,
`updateRecordHeap_shared_preserves_aliases`, `drop_unused_reuseToken_clean`),
all pinned in `Formal/Axioms.lean` with zero `sorry` and standard Lean axioms
only. These are abstract model theorems, not verified Rust extraction or a proof
of physical machine-memory reclamation.

### Unboxed aggregate values and fallback cells (#744)

The shared memory IR (`flick-ir/src/memory/`), Perceus passes
(`flick-core/src/opt/perceus/`), and the counted Reference executor
(`vm/flick-vm/src/reference/`) distinguish boxed heap cells (`ValueRep::Cell`, default
for wire compatibility) from by-value unboxed aggregates (`ValueRep::Aggregate`)
without committing to a target-specific physical ABI layout:

- **Unboxed aggregates (`Value::Aggregate`)**: own their ordinary fields and
  optional dictionary-evidence suffix inline with no heap slot, no `ObjectId`,
  and no reference-count header. `Dup` and `Drop` walk nested aggregates
  iteratively and touch only boxed `Value::Object` descendants. An **immediate
  aggregate** (containing only immediates or nested immediate aggregates)
  performs zero heap allocations, zero heap `dup`s, and zero heap `drop`s.
  `Project` and `Match` borrow an aggregate receiver directly without boxing or
  requiring heap identity; projecting a nested aggregate retains its boxed
  descendants before any parent drop.
- **No aggregate reuse**: unboxed aggregates have no heap cell to recycle.
  Perceus Stage 1 never defers an aggregate receiver for `Reuse`, Stage 2 never
  converts an aggregate `Drop` into `DropReuse`, `memory::validate` rejects
  aggregate reuse candidates statically (`Error::AggregateReuseCandidate`), and
  Reference rejects runtime aggregate candidates in `DropReuse`, `Reuse`,
  `ReuseWithDicts`, and `ReuseRecord` while releasing consumed operands cleanly.
- **Fallback boxing and unboxing**: crossing a uniform or polymorphic cell
  boundary uses three explicit operations:
  - `BoxAggregate { value, layout }` consumes an aggregate and moves it into a
    counted `Data::BoxedAggregate` fallback cell with zero extra descendant
    `dup`s.
  - `UnboxBorrow { object }` borrows a boxed fallback cell and returns an owned
    aggregate copy, retaining its boxed descendants.
  - `UnboxConsume { object }` consumes a boxed fallback cell: when uniquely
    owned (`references == 1`), it moves the aggregate out and frees the cell
    with zero extra descendant `dup`/`drop`; when shared (`references >= 2`), it
    retains boxed descendants first and then decrements the cell's reference
    count, leaving external aliases intact.
- **Typed-cell `Reuse` layout compatibility**: heap cells (`Construct`,
  `ConstructWithDicts`, `Reuse`, `ReuseWithDicts`, `BoxAggregate`) may carry an
  optional target-independent `CellLayout { capacity, align, ownership }`.
  `DropReuse` preserves that layout on `Data::ReuseToken`, and `Reuse*` reuses
  in place only when the candidate is uniquely owned (`references == 1`),
  matches total field capacity, **and** has a compatible `CellLayout`. Two typed
  cells with the same field count and incompatible layouts fall back to dropping
  the candidate and allocating a replacement (`stats.reuse_fallbacks += 1`).
- **C struct cells (`ValueRep::CStruct(i)`, #2178)**: native VM lowering
  lays out every `@c "struct"` whose fields are plain data (fixed-width
  numbers, `Bool`, and such structs nested inline) in the program's table
  `Program::c_structs`: natural C alignment, offsets in declaration order,
  trailing padding, and sizes that are the same on every supported host.
  Positional constructors (`Construct`), the record of a tagged record or
  unboxed record struct (`Record`), and matches on them carry
  `ValueRep::CStruct(i)`, so a target may store the fields as the C bytes of
  layout `i`. A C struct has **cell semantics**, not aggregate semantics: it
  is the same heap object as a `Cell`, because the memory IR has no by-value
  record and two of the three struct forms are records. It is never a reuse
  candidate: `memory::validate` rejects `DropReuse` and `Reuse*` on it, and
  the reuse pass neither takes nor gives tokens for it, since reuse would
  write Flick values into the C bytes. Validation also checks the table, at
  image load time too: a nested struct comes earlier in the table, fields
  are aligned, inside the struct and apart, a tag or type has one layout,
  and each operation matches its layout's tag, labels and field count.
  Structs with counted fields (strings, bytes, handles, pointers, callbacks)
  keep the ordinary cell. The Reference keeps an ordinary tagged object or
  record for a C struct; the Lean machine gives `cStruct` the same steps as
  `cell` (`Formal/MemoryMachine/Syntax.lean`). The Engine stores the C bytes
  (`vm/core/src/flat/c_struct.rs`): a tagged or record header over a cold
  payload holding the self-describing layout, the little-endian bytes, and
  the heap objects of fields a register holds boxed (`Int64`, `UInt64`, a
  `Float` whose NaN bits collide with the value tags, nested structs), which
  the struct owns so that field reads stay borrowed. Reads decode the
  bytes; equality, ordering and display compare fields, never padding;
  export gives the Reference cell; `drop_reuse` gives a null token. Native
  regions do not build C structs and bail out when they meet one. The
  Engine's C FFI lends these bytes to C in place for a `pointer` parameter
  whose C layout they match; C only reads them, so no rule above changes.
  In Lean,
  `FlatPayload.cStruct` models that payload (`Formal/FlatHeap/CStruct.lean`)
  and `SlotSim` relates it to the Reference's tagged cell or record field by
  field, with each boxed `Int64` or nested struct agreeing with its bytes.
  `Formal/FlatHeap/CBytes.lean` proves the little-endian and two's
  complement encodings round-trip for every scalar `CField` (floats as their
  IEEE bits), that writes to disjoint byte ranges do not disturb each other,
  and that writes to padding change no field. `Formal/FlatHeap/CStructSim.lean`
  proves that constructing a C struct (both forms) preserves `FlatSim` and
  that projecting a field gives a value related to the Reference's. The Lean
  value model has no floats or small fixed-width integers, so the
  simulation covers `Bool`, `Int32`, `Int64` and nested fields; the
  encodings of the rest are proved on their own.
- **Flat lists (`vm/core/src/flat/{flat_items,flat_item_edits,list_append}.rs`)**:
  a list of the Engine has one of two layouts. An ordinary one has its length
  and then a pointer to an object for each item. A flat one keeps the fields of
  its items side by side in one block: a header with its length and the number
  of fields `k` of an item, two words with the header an item would have as an
  object of its own, then `k` words for each item, so item `i` is the words
  `[i * k, i * k + k)`. The list owns these values itself, and a drop of the
  list releases each of them once. A list is flat only when all items have the
  same header with one to eight fields: they are records of one shape, tuples of
  one size, or values of a type with one constructor. The first item must have
  no `Ref` in its fields: a flat list would copy the cell's owner into each item
  read and save nothing. The ordinary layout is always allowed, and two lists with the same items are equal whichever layouts
  they have. Building a flat list moves the fields out of items that nothing
  else has and frees those objects; it copies the fields of the others and
  counts each once more. Reading an item makes a new object with copies of its
  fields, so reading it twice gives two objects. An iterator keeps the object
  it made for an item and uses it for the next one, unless something else has
  kept it too. A list with one owner is mapped in place, item by item, and
  grows in place. Native code that uses only fields of an item reads them in the
  list, and replaces them there when the list has one owner. An item with
  another header turns the list into an ordinary one at the same address and
  with the same count, so all other owners keep a valid list with the same
  items. The Reference has ordinary lists only.
  In Lean, `FlatPayload.flatList` models the payload and
  `Formal/FlatHeap/FlatList.lean` the operations. As the Reference has an object
  for each item and a flat list has none, no bijection of objects with equal
  counts relates the two, and `FlatSim` leaves flat lists out. The proofs
  compare what values stand for instead: `view` gives the immutable data of a
  value to any depth, the same for both layouts, and `Means` relates it to a
  Reference value. `Formal/FlatHeap/ItemWords.lean` proves the facts about words:
  an item is where it was put, a put changes no other item, and appended words
  are the items of both lists. `makeList_ok`, `readItem_ok`, `lendItem_ok`,
  `takeItem_ok`, `putItem_ok`, `append_ok` and `boxItems_ok` prove for each
  operation that the result is the right list or item, that every other owner
  of any value sees the same data as before, and that the counts stay exact:
  the count of each object is the number of pointers to it from fields and from
  outside (`Counted`), so no object is left without a pointer to it, and none is
  freed while there is one.
  `takeItem_ok` needs the fields of the spare object to be no pointers, since
  the words of the item replace them without a release; `putItem_ok` hands back
  such an object. `Formal/FlatHeap/FlatListRef.lean` states the results in terms
  of the ordinary lists of the Reference, starting from any heaps that `FlatSim`
  relates (`means_of_flatSim`). Lean says nothing about the Rust code or the
  native code itself; the tests in `flat_items_tests.rs` and the differential
  suites check those. The model also leaves out block sizes and the move to a
  larger block, memory limits, slices of lists, the builder that adds items to
  a list one by one (`ListOut`), and scratch arenas. In an append it looks at the
  count of the first list after it has released the second, and Rust before, so
  the model may change a list in place where Rust copies it, such as one
  appended to itself. It holds the words of a list with
  one owner outside of the heap while they change.
- **Explicit abstract lowering (`AggregatePolicy`)**:
  `perceus::lower_with_aggregates` and `perceus::lower_roots_with_aggregates`
  lower caller-selected types/constructors as `ValueRep::Aggregate` and attach
  optional `CellLayout` descriptors to boxed cells, leaving default
  `perceus::lower*` callers unchanged and independent of automatic polymorphic
  specialization (`#743`).

`Formal/MemoryAggregate.lean` (`Formal/MemoryAggregate/{Heap,RepCheck,RepInsert,Pass,RepReuse}.lean`)
proves the abstract aggregate heap, representation-aware insertion, and Stage 2
FBIP reuse contract: immediate-aggregate zero-heap `dup`/`drop`
(`dupValue_immediate_noop`, `dropValue_immediate_noop`), boxed-descendant
retain and release (`dupValue_adds_boxedTokens`,
`dropValue_subtracts_boxedTokens`), single-step and arbitrarily nested inline
field projection surviving parent drop (`projectAgg_retains_field`,
`projectAgg_survives_parent_drop`, `projectPath_retains_and_survives_parent_drop`),
`boxAggregate` reference conservation and fallback-cell round-trips
(`boxAggregate_conserves_tokens`, `boxAggregate_then_drop_releases_descendants`,
`boxAggregate_then_unboxConsume_unique_identity`), `unboxBorrow` retain
(`unboxBorrow_retains_without_releasing`), unique vs shared `unboxConsume`
(`unboxConsume_unique_transfers`,
`unboxConsume_shared_retains_preserves_aliases`), `CellLayout`-checked typed-cell
reuse for both Stage 2 `reuseToken` and Stage 1 live `tagged` cells
(`reuseTypedCell_incompatible_layout_fallback`,
`reuseTypedCell_compatible_in_place`,
`reuseTypedCellVal_live_tagged_compatible_in_place`), dynamic and static
aggregate reuse rejection (`dropReuseVal_rejects_aggregate`,
`reuseTypedCellVal_rejects_aggregate`,
`checkRepTokens_rejects_explicit_agg_reuse`,
`checkRepTokens_rejects_tracked_agg_reuse`,
`checkRepTokens_rejects_agg_dropReuse`), representation-aware validation and
whole-block/whole-function Perceus insertion (`checkRepTokens_sound`,
`checkRepTokens_prefix_safe`, `annotateRep_balanced`, `annotateRep_prefix_safe`,
`annotateRep_function_balanced`), and Stage 2 `#744`-aware `DropReuse` +
`repPairReuse` skipping `.construct .aggregate`
(`repPairReuse_preserves_checkRepTokens`,
`repDropToReuse_preserves_checkRepTokens`, `repDropToReuse_prefix_safe`), all
pinned in `Formal/Axioms.lean` with zero `sorry` and standard Lean axioms only.
`Formal/MemorySoundness.lean` (`Formal/MemorySoundness/{Sem,HeapInv,Exec,Unwind}.lean`)
lifts these rules into operational counted execution, source equivalence, and
abnormal-exit/scope/arena unwinding (see §6). Target-specific physical struct
layout, polymorphic specialization (`#743`), backend codegen, and physical
reclamation remain outside these abstract proofs.

## 4. Arena lifetime and by-use regions

The public API is `Arena s`, indexed by an existing region `s`, not by a
backend address space. Arena-backed allocations are released as part of
closing that region on success, typed failure, defect and interruption.
Close first waits for owned work and runs the registered finalizers while
their data is live; only then may backing storage be reclaimed. Closing
twice must not release storage twice.

A successful `PoolAcquireZeroed` clears the selected slot and marks that
lease for a second clear. Explicit release and owner close both clear its
elements before making it available again. The mark expires on return.
Unmarked leases retain their elements. This applies to one-slot static
areas as well. The memory machine models numeric zero as `Val.int 0`.
`ArenaBlock.reclaim_zeroed` proves that a marked slot held by the closing
owner becomes free and contains only zeroes. This property concerns the
slot's observable elements and does not cover external copies or physical
memory after process termination.

A host operation may work with a leased slot by itself (*in flight*). The
host starts and ends it between two steps; no step of the program does.
Starting needs a leased slot that is not in flight and gives the operation
the block's next generation, which is never used again. While the slot is
in flight:

- the lease may go back, by release or by the close of its owner, and then
  the slot has no holder, yet it is not free: `PoolFree` does not count it
  and no acquisition returns it;
- the owner of the arena may close, and then the program reaches the block no
  more, but the block stays allocated and charged;
- the program must not resume with the lease, so a host answers the call only
  after the end of the operation.

The end names the VM, the arena, the slot and the generation. When one of
them differs, or the operation ended before, it is refused and changes
nothing. Otherwise the slot leaves flight, and what the host received is
written to it only if the lease is still held. A closed arena drops its block
with the last operation on it.

`MemoryMachine/HostLease.lean` states this for any mix of the block's
transitions with the two of the host: a slot in flight is never leased
(`ArenaBlock.acquire_not_in_flight`), only its own end takes it out of flight
(`Transition.keeps_flight`), an ended operation is refused in every later
state (`ArenaBlock.ended_forever`), as is a lease of another VM or arena
(`ArenaRecord.complete_other`), and after the end of a returned slot the next
acquisition succeeds (`ArenaBlock.complete_then_acquire`). `retire_block` and
`ArenaRecord.complete_closed` cover the block of a closed arena. The reference
model has the same two host transitions (`flick-model/src/eval/host_leases.rs`).
In the implementation the VM is the identity of its heap, which no two heaps
of a process share, and only the embedding API of the Reference starts such
operations. That the host really stopped is the host's promise; pinned memory
and transfers by hardware are outside of this contract.

`packages/std/src/Arena.fl` exposes opaque `Arena s` and `Value s a` with
`make : Unit ->{Scope s} Arena s`,
`alloc : Arena s -> a^c ->{} Value s (a^c)`, and
`get : Value s (a^c) ->{} a^c`. `make` acquires into the owner selected by
`Scope s`; it need not be the innermost scope. `alloc` moves an owned value
into a strong slot and returns nonowning metadata. `get` retains an ordinary
immutable value, not a borrowed pointer to arena backing storage, so a read
result may survive close. Captures of that value remain unchanged.

An arena-backed view must retain sufficient metadata to reject stale use
in the model without reading freed storage. Compiler rules require the
region live at each operation that dereferences its storage. A view which
is retained but never dereferenced after close is checked separately under
RG4: this contract does not restore a blanket `G001` for merely returning
or holding it. Dropping such a retained view must itself be safe and must
not dereference an already freed arena. Any ownership edges from arena
objects to ordinary counted objects are released during arena close.

The counted machine owns real `Data::Arena` slots and private roots per
scope. Normal return detaches all contents before dropping those roots and
resuming the caller; error/fuel cleanup drains those same explicit roots.
An internal stepwise test checks actual reclamation while the caller is
still running, not merely after program teardown. Borrowed handles contain
heap/execution provenance and never reconstruct counted ownership.
`Within` lowers to a lazy direct helper under the selected owner, restoring
the caller's owner afterward; it does not evaluate the acquisition first.
Selection validates the owner identity's heap, execution and index, not whether
its storage has retired. An inert helper may therefore return under a retired
owner, without reopening it or changing lexical evidence. Actual `ArenaMake`
checks that selected owner's admission state; `ArenaAlloc/Get` check their
actual arena handle, so an unrelated live arena stays usable. Model tests pin
both inert selection and real acquisition rejection, default-owner/evidence
restoration, foreign identities and fuel-prefix cleanup with an external alias.
Ordinary `Ref` cells remain root-owned, independently of these scopes.

The implementation separates default work/cancellation owner D from inert
lexical owner evidence C. `ReadOwnerEvidence` reads C; `WithOwnerEvidence`
changes C only around an immediate application/await and restores it on exit.
Its callee/argument/task operands are already-evaluated locals or literals,
spilled outside the bracket in source order. Optimizer substitution must retain
that boundary. Absence is Unit, not the root owner. Transporting a closed handle
does not validate, reopen, retain or register cleanup with its owner.

Source arrow/task entries save their evidence by lexical entry identity; a
fresh scope supplies fresh C. Providers change D without overwriting C. Raw
foreign stages activate D only for Scope explicitly present in the original
declaration, not a widened expected row. This carries evidence through List,
opaque Box and other ordinary containers without reconstructing their values
or changing physical callable arity. Scope-free work keeps provider-default D.
Recursive foreign-result adapters remain under correction: lower-only tests do
not prove emitted native behavior, productive/unproductive alias handling or
returned Sync/Forall calling conventions. Arbitrary host-produced executables
also require an explicit FFI protocol; this is not universal G6 completion.

JS and Go mirrors clear strong payload slots in a private owner phase after
all finalizers, before C6. They do not use an ordinary LIFO resource
finalizer. Runtime tests cover allocation during finalization, failure,
interruption and idempotent retirement; host GC is still not a proof of
counted reclamation. The substitution model separately models strong slots
and their retirement after successful finalizers. Its existing selected-owner
translation and failed-finalizer limitations are not discharged by these tests.

`tests/run/runtime/arena_scope.fl` checks copied-out values and harmless
retention; `arena_finalizers.fl` checks a finalizer registered before arena
creation reading its view through a Ref assigned later. Both use independent
stdout expectations. `tests/check/fail/regions/arena_after_close.fl` pins
`G002` at the invalid read and its inferred scope-result obligation;
`tests/check/pass/regions/arena_holding.fl` separately accepts RG4 retention.
No escape-only `G001` is introduced. `arena_layer_scope.fl` additionally
checks lexical ownership across literal/named callbacks, generic record and
tuple consumers, named tasks, callback/task results, pipes and higher-rank
scope entry. `memory_lexical_owners.rs` sweeps fuel cuts in both profiles,
retaining an independent caller root and checking actual heap/arena balance.
`arena_layer_finalizers.fl` requires the caller's finalizer to run after
the provider returns, while its arena is still readable; the counted runner
executes the full C0–C6 close sequence (hooks, child-fiber cancellation and
watchers, C4 mirrored foreign settling before transitioning to `Finalizing`,
LIFO C5 scope finalizers with late arena allocations, and post-C5 exact-once
arena retirement) across success, typed failure/recovery, defects,
cancellation/interruption, persistent contexts, Signals (`tail` failure,
`abort`, `control` resume/discontinue, and partial layer-build unwind), and
`HostBridge` late async callbacks (`Js.promise_callback` closed-owner rejection
and tracked C4 settling). `flick-model/tests/model/memory_m2_arenas.rs`,
`flick-model/tests/model/memory_m2_host_bridge.rs`, and
`flick-model/tests/model/memory_m2_signals.rs` exercise every fuel prefix
with independent external aliases and assert zero live arena-owned heap objects
and zero leaked host handles on every prefix;
`tests/check/pass/regions/arena_holding_contexts.fl` and
`tests/check/fail/regions/arena_after_close_captures.fl` pin `T4'`/`SafeUse`
retention vs post-close `FLICK-G002`/`G003` codes and spans;
`tests/language/test/Language/Arenas.fl` pins independent portable behavior on
JS, Go, and RT; and `runtime/test/rt-arena.test.ts`,
`packages/effect-ts/test/arena.test.ts`, and `runtime-go/flickrt/arena_test.go`
pin runtime-level Signal, context, and late async callback behavior
independently.

`Formal/MemoryScopes.lean` models one private storage-object owner per arena
and arbitrarily many strong slots together with the M2 multi-phase owner close
lifecycle (`open_` -> `closing` -> `finalizing` -> `closed`, `ExitKind` =
`success`/`failure`/`cancelled`). It proves exact per-object multiplicities for
make/alloc/get, detach-all, LIFO finalizer execution strictly after child
completion and strictly before arena retirement (`closeLifecycle_lifo_order`),
exact accounting of initial plus late-C5 arena allocations in arbitrary
multi-owner and external-root contexts (`closeLifecycle_selected`), idempotent
re-close (`closeLifecycle_idempotent`), and closed-owner/arena admission
refusal (`closed_rejects_make/alloc/get`). These theorems are pinned in
`Formal/Axioms.lean` with `#guard_msgs` (standard axioms `propext`,
`Quot.sound` only; zero `sorry`). Lean proves this abstract token-ledger and
phase-order model; it does NOT prove Rust compiler/checker soundness,
source-to-memory lowering correspondence, runtime handle freshness/provenance
validation, counted heap acyclicity, host-bridge wire marshalling, or physical
memory reclamation, which are covered independently by the Rust, runtime, and
language test suites.

## 5. Cycles through `Ref`

Plain counted constructor/closure edges form an acyclic ownership graph.
Recursive code uses lexical code/self references, not strong self-owning
closure fields; its lowering must preserve that invariant.
Reference counting alone cannot reclaim `Ref → closure → Ref` cycles.
The execution's **root cell arena** owns the cells created by `Ref.make`.
A cell can outlive the innermost `scope`. Its slot strongly owns its current
contents. Reads retain the value, and updates install the replacement before
releasing the previous value. The invariant capture-capacity and `Live` rules
still apply.

### Selective collection in the VM

At allocation safepoints, Reference and the Engine (including execution with
native code enabled) periodically check which `Ref` cells can be retired.
The check uses **trial deletion**. It works on a candidate graph without
modifying any live counts during the trial.

1. Start with candidate cells and follow their contents through objects,
   including closures and containers. Count each physical edge once, even
   when several fields point to the same target. Traverse each object's
   outgoing edges only once when computing the counts.
2. For each node, subtract incoming edges within the graph and any private
   cell owner in the trial from its count. Reference counts copies of
   `CellHandle` separately from owned object tokens. The shared counter
   contains no payload. The Engine already counts flat pointers to cells.
3. Mark nodes with a positive remainder, explicitly pinned roots and all
   their descendants.
   For example, a closure shared with a running task keeps the whole cycle
   reachable through its captures. An extra external reference can delay
   collection. Missing a live external reference would be unsound.
4. Detach the contents of all unmarked candidate cells before releasing
   their values and owner tokens through ordinary drops. Marked cells retain
   their identities and contents. Recycled slots still obey generation and
   execution checks.

This pass retires only `Ref` cells. Frame locals, `Lazy` cells and explicit
arenas keep their own lifetimes. After work and finalizers stop, teardown
detaches all remaining slots before releasing their values and storage.
As the number of survivors grows, the VM spaces scans farther apart.
Heap pressure can bring a scan forward. The language does not specify a
collection deadline or a pause bound.
The source evaluator models observable reads, updates and identity and
abstracts away the timing of physical reclamation.

### Supported vs. unsupported cycle policy matrix (M3)

| Graph class | Policy | Reclamation boundary & diagnostic / reporting behavior |
| - | - | - |
| Plain immutable values (ADTs, records, tuples, lists, strings, `BigInt`, closures, tasks, dictionaries, layers) | Supported (acyclic by construction) | Prompt deterministic RC reclamation (`dup`/`drop` + FBIP); `cells_detached_on_teardown == 0`. Any remaining slot is a hard `Heap::finish` error (`Error::LiveObjects`). |
| Direct `Ref` self-cycles, mutual `Ref ↔ Ref` cycles, and `Ref → closure / ADT / record → Ref` cycles | Supported | Accepted without a diagnostic. Every reachable cycle preserves its values and identity. |
| Broken cycles via overwrite (`Ref.set` / `Ref.modify`) before drop | Supported | Installing the replacement releases the old payload through ordinary RC. Other aliases remain valid. |
| Frame-scoped `let mut` cycles | Supported (frame-scoped cell) | Owned by the enclosing frame (`Data::Var`); detached and released on frame exit or unwind without touching the root `Ref` arena (`cells_allocated == 0`). |
| `Lazy` cell cycles | Supported with self-force defect | Root-arena owned and detached at teardown; re-entrant self-forcing raises a structured `LazyCycle` defect. |
| Unreachable `Ref` cells, cyclic or acyclic | Periodic VM collection | Selective detach during execution, then detach-all at shutdown. Use `Arena s`, `ScopedRef` or `let mut` for scoped lifetimes. |
| Strong reference cycles across FFI / host boundaries | Unsupported without explicit host release contract | Defensive JS boundary copies reject active-path cycles; host retention requires an explicit `Scope`/`Resource`/dispose boundary. |

**Diagnostic and measurement separation.** `memory_m3_cycles.rs` tests direct
self-cycles, mutual `Ref` cycles, `Ref`-through-closure/ADT/record cycles,
immediate old-payload reclamation when a cycle is broken via overwrite before
drop, frame-scoped `let mut` reclamation, preserved external aliases across
cyclic teardown, and the separate pure-acyclic reclamation boundary
(`cells_allocated == 0`, `cells_detached_on_teardown == 0`).
`memory_inventory.rs` separately counts acyclic-reclaimed profiles
(`cells_detached_on_teardown == 0`) versus profiles using root-cell teardown
(`cells_detached_on_teardown > 0`), without weakening the strict
`live_objects == 0 && allocations == frees` gate on any profile.

A zero-live-object gate must close the root cell
arena and release the program outcome and other runtime roots. It must
also demonstrate closure/cell cycles and replacement of old contents;
freeing every object unconditionally at shutdown is not that evidence.
The counted program runner implements this root-arena slice. Each cell is
an occupied `Data::Cell` heap slot with one private owner in `Machine.cells`;
the returned handle is nonowning and guarded by heap/execution identity.
`Ref.modify` calls its unary pure callback and commits the tuple
`(result, new contents)`, not the reverse. Teardown first takes every remaining slot's
contents (incrementing `Stats::cells_detached_on_teardown` for each detached
heap object), then ordinarily drops the detached values and private owner
tokens. It does not scan the heap to dispose of unreachable objects.
Tests cover self/mutual cell-closure cycles, strong aliases, replacement,
callback errors and fuel exhaustion, replayed tasks and main's same-arena
function/task stages. Cell allocation/free counters and independently
checked occupied slots include the cells themselves.

`Formal/MemoryArena.lean` proves exact per-object token multiplicities for
make, strong reads, replacement in an arbitrary arena context, and close
composed with other roots; `Formal/MemoryReuse.lean` (`cycle_break_vs_teardown`)
packages the immediate replacement release vs detach-all close corollary.
Detaching all slots preserves owners and leaves every slot empty; close emits
precisely the old owner/slot inventory. Handles, including self/mutual handles,
contribute no counted edge in this ledger.

`MemoryArena.collect_preserves_lookup` shows that every externally reachable
cell has the same lookup after collection, assuming the counts cover internal
and external references, the graph includes the live paths, and marks cover
positive remainders and propagate along edges. `MemoryArena.collect_balance`
partitions each object's original token count between survivors and the batch
handed to drop for any choice of marks. These results do not prove that the
Rust implementation enumerates every edge correctly, chooses fresh identities
or physically reclaims memory.

### Request-loop retention measurement

Run `cargo test -p flick-vm --test stats_json ref_retention -- --nocapture`
to compare 1,000 and 10,000 requests per execution on Reference and on the
Engine with native code disabled and enabled. The tests check every response
and bound growth in peak live objects and accounted bytes. The workloads
allocate one fresh cell per request, reuse one cell, use frame-local
`let mut`, or abandon self-cycles, mutual cycles and recursive closures while
keeping other cycles accessible. The last case also checks identity and
values after many collections.

Under a 64 KiB heap budget the request-local string workload must complete
10,000 requests. A growing, reachable chain must still hit `HeapMemory`.
Both outcomes require balanced object and cell counts after cleanup.
`cells_detached_on_teardown` counts cells holding heap objects at shutdown
only. The companion `stepped_refs` test samples the session heap across
cooperative yields and checks that a live self-cycle survives. These
measurements cover the VM's accounted heap. Process RSS also includes
allocator capacity and other host allocations.

## 6. M4 proof summary, assumptions, unsupported constructs, and implementation-proof boundary

> **Explicit implementation-proof boundary:** The Lean theorems below prove
> properties of the **abstract memory model**, ownership-insertion and reuse
> projections, aggregate heap rules, operational counted execution,
> scope/arena/unwind ledgers, Engine bytecode translation and preparation
> passes, and the λFlick live-session hot-swap calculus in
> `formal/Formal/Memory*.lean`, `formal/Formal/Bytecode*.lean`,
> `formal/Formal/FlatHeap*.lean`, and `formal/Formal/HotSwap.lean`. A Lean model theorem is **NOT** a formal
> certification of the Rust compiler (`flick-core`), the Rust VM (`flick-vm`, both
> Reference and the Engine), the JS / Effect-TS / Go runtimes, or future Wasm/native
> backends. Correspondence between the Rust implementation and this abstract
> contract is validated independently by the executable test suites (`flick-ir`,
> `flick-vm`, `flick-model`, `tests/language`, and `runtime*`).

### 6.1 Pinned Lean theorems and exact quantified scope

Every theorem below is pinned in `formal/Formal/Axioms.lean` via `#guard_msgs`
and checked by `just lean` (`lake build --wfail`, zero `sorry`, standard Lean
axioms `propext`, `Classical.choice`, `Quot.sound` only):

| Module | Pinned theorems (`Formal/Axioms.lean`) | Exact quantified scope & premises |
| - | - | - |
| `Formal/MemoryPass.lean` | `checkFunction_sound`, `checkFunction_prefix_safe` | Arbitrary finite `width`, arbitrary branch nesting, repeated/evidence operands; any `checkFunction`-accepted block executes every selected branch path and every event prefix from fresh `parameters` without underflow and ends with zero local tokens after `Return`. |
| `Formal/MemoryInsert.lean` | `annotate_function_balanced` | Arbitrary finite `width`, unique `parameters` (`parameters.Nodup`), and source-valid `Block`; Stage 1 cached insertion produces output accepted by `checkFunction` (without assuming output validation). |
| `Formal/MemoryReuse.lean` | `pairReuse_preserves_checkTokens`, `dropToReuse_preserves_checkTokens`, `dropToReuse_prefix_safe`, `dropReuseHeap_unique_tagged`, `dropReuseHeap_shared_preserves_aliases`, `reuseTaggedHeap_unique_in_place`, `reuseTaggedHeap_null_preserves_aliases`, `updateRecordHeap_shared_preserves_aliases`, `drop_unused_reuseToken_clean`, `cycle_break_vs_teardown` | Arbitrary finite `width` and branch nesting for Stage 2 frame-limited `DropReuse` + `pairReuse` on untyped `Pass.Block` (requiring fresh unused reuse local `r`); single-step untyped heap uniqueness, alias preservation, unused-token release, and `Ref` overwrite vs detach-all teardown. |
| `Formal/MemoryAggregate.lean` (`Heap`, `RepCheck`, `RepInsert`, `Pass`, `RepReuse`) | `dupValue_adds_boxedTokens`, `dupValue_immediate_noop`, `dropValue_subtracts_boxedTokens`, `dropValue_immediate_noop`, `projectAgg_retains_field`, `projectAgg_survives_parent_drop`, `projectPath_retains_and_survives_parent_drop`, `boxAggregate_conserves_tokens`, `boxAggregate_then_drop_releases_descendants`, `boxAggregate_then_unboxConsume_unique_identity`, `unboxBorrow_retains_without_releasing`, `unboxConsume_unique_transfers`, `unboxConsume_shared_retains_preserves_aliases`, `reuseTypedCell_incompatible_layout_fallback`, `reuseTypedCell_compatible_in_place`, `reuseTypedCellVal_live_tagged_compatible_in_place`, `dropReuseVal_rejects_aggregate`, `reuseTypedCellVal_rejects_aggregate`, `checkRepTokens_rejects_{explicit_agg_reuse,tracked_agg_reuse,agg_dropReuse}`, `checkRepTokens_{sound,prefix_safe}`, `annotateRep_{balanced,prefix_safe,function_balanced}`, `repPairReuse_preserves_checkRepTokens`, `repDropToReuse_preserves_checkRepTokens`, `repDropToReuse_prefix_safe` | Target-independent `ValueRep` / `CellLayout` and arbitrarily nested `Value` trees: immediate-aggregate zero-heap `dup`/`drop`, arbitrarily deep inline field projection (`projectPath`) surviving parent drop, fallback-cell `boxAggregate`/`unboxBorrow`/`unboxConsume` conservation & round-trips, Stage 1 & Stage 2 `CellLayout`-checked typed-cell reuse, static + dynamic aggregate reuse rejection, `parameters.Nodup` function-entry balance, and Stage 2 `#744`-aware `DropReuse` + `repPairReuse` skipping `.construct .aggregate` over arbitrary finite `width` and branches. |
| `Formal/MemoryArena.lean` & `Formal/MemoryScopes.lean` | `MemoryArena.collect_preserves_lookup`, `MemoryArena.collect_balance`, `MemoryArena.close_balance`, `MemoryScopes.close_selected`, `MemoryScopes.closeLifecycle_lifo_order`, `MemoryScopes.closeLifecycle_selected`, `MemoryScopes.closeLifecycle_idempotent` | Preservation of reachable cells under the accounting and marking premises in §5, token balance for selective collection, arbitrary-size root `Ref` arenas (including self/mutual nonowning handle cycles) and multi-owner `Arena s` C0–C6 lifecycle (`open_` -> `closing` -> `finalizing` -> `closed`) across `success`/`failure`/`cancelled` exits: exact per-object multiplicity, LIFO finalizer ordering with late-C5 arenas, idempotent re-close, and closed-owner refusal. |
| `Formal/MemorySoundness.lean` (`Sem`, `HeapInv`, `Exec`, `Unwind`) | `zero_roots_empty_heap`, `evalMemPrefix_sound`, `evalMem_preserves_balance_and_denote`, `pipeline_source_equiv_and_balanced`, `unwind_frame_and_scope_balanced`, `close_owner_with_late_arenas_balanced`, `teardown_zero_live_objects` | Operational `MemBlock` execution (`lit`, `project` cell/agg, nested inline `projectPath`, `construct .cell`/`.aggregate`, `boxAggregate`, `unboxBorrow`, `unboxConsume`, `dropReuse`, Stage 1 & Stage 2 `CellLayout`-checked `reuse`, `dup`, recursive rank-bounded `drop`, `branch`, `ret`) over `AggHeap` under `HeapBalanced` (bounded live IDs, positive RCs, acyclicity rank, exact global RC conservation across frame + heap internal edges + external roots + `LifecycleOwner`s + root `Ref` arena): proves normal-return semantic equivalence to erased `evalSource`, zero leaked frame locals, external-alias `DenotesList` preservation, Stage 2 reuse pipeline equivalence, abnormal-exit unwind at ANY step prefix `steps` + `ExitKind` composed with M2 LIFO `closeLifecycle`, and zero live objects (`∀ id, h id = none`) after `MemoryArena.close`. |
| `Formal/MemoryMachine.lean` (`Syntax`, `State`, `Unwind`, `UnwindProofs`, `StepBase`, `StepIntrinsics`, `StepOpsData`, `StepOps`, `Step`, `HostLease`, `Progress`, `Properties`, `Trace`) | `step_deterministic`, `multiStep_deterministic`, `progress_validated`, `closeOwner_c0_c6_lifo`, `finalization_lifo_exact_once_all_exits`, `control_resume_twice_defects`, `control_discontinue_triggers_discard`, `every_memOp_has_rule`, `every_instr_has_rule`, `checkMachineTrace_sound`, `corrupted_non_lifo_trace_rejected`, `corrupted_premature_retire_rejected`, `corrupted_dropped_step_rejected`, `corrupted_wrong_rule_rejected` | Full `flick_ir::memory` operational semantics (`#979`): all 50 `MemOp` variants (calls, closures, constructors, records, matches, cells, reuse, aggregates, handlers, tasks/fibers, scopes/arenas, foreign calls), `Dup`/`Drop`, `Return`/`Branch`, `Intrinsic` classes, one-shot `tail`/`abort`/`control` effect handlers (with `ResumeTwice` defect and discontinuation), `raise`/`try`/unwind, C0–C6 owner/arena closing, cooperative scheduler, and explicit `HostOracle` relation. Proves single- and multi-step determinism given a deterministic host oracle, progress/no-stuck for `Validated` programs outside defined errors/defects/faults, exactly-once LIFO finalization strictly before arena retirement across all four exit paths (`normalReturn`, `raiseUnwind`, `abortDiscontinue`, `cancellation`), exhaustive op-to-rule coverage (cross-checked in Rust by `vm/flick-vm/tests/lean_rules_coverage.rs`), sound trace replay (`checkMachineTrace_sound`), and zero-axiom rejection of corrupted traces; `just model-certs` additionally checks emitted Reference traces across all 50 `memory_source.rs` corpus cases, LIFO/unwind cases, generated programs, and corrupted negative traces in Lean. |
| `Formal/Bytecode.lean` (`Syntax`, `Step`, `Translate`, `Run`, `Sim/*`) | `translate_correct`, `run_forward`, `run_backward`, `step_rel`, `stepOp_rel`, `start_rel` | Every memory program `p` with `translate p = .ok bp` (the base, unfused Engine translation), every state relation `StateRel p bp s b`, every host oracle, and every run: one step of `stepPure p` and one of `stepByte bp` are both stuck, both pure to related states, or the same host request with related continuations for every response (`step_rel`, over all 50 `MemOp` variants in `stepOp_rel`, `Dup`/`Drop`, `Return`/`Branch` and all non-running modes); runs of either machine are matched by runs of the other with the same host trace to related states (`run_forward`, `run_backward`); a call of any function from a state without frames, continuations or fibers starts both machines in related states (`start_rel`), so they halt with the same outcome after the same host trace (`translate_correct`). Intra-block peephole fusion, Rust's `prepare` itself (checked per program by `just model-certs`), and the Rust Engine executor are outside. |
| `Formal/Bytecode/Opt/*` (`Sim/*`, `ClosedDict`, `ClosureSpec`, `ShortApply/*`, `OwnedProj`, `ScalarHandlers/*`, `TryUnitArm/*`, `Pipeline`) | `PassSim.compose_translate`, `poolClosedDicts_{sim,translate_correct}`, `specializeClosures_{sim,translate_correct}`, `shortApply_{sim,translate_correct}`, `ownedProjection_{sim,translate_correct}`, `scalarHandlers_{sim,translate_correct}`, `tryUnitArm_{sim,translate_correct}`, `optimizeAll_{sim,translate_correct}` (pinned in `Formal/Axioms/Bytecode.lean`) | Fuel-erased bidirectional trace-and-outcome simulation (`PassSim`) for all six Engine preparation optimization passes (`#981`) and their full 6-pass pipeline `optimizeAll`, composing directly with `translate_correct` from `#980` so any translated program and its optimized bytecode emit identical host traces and halt with the same outcome. Covers the Lean model passes; the Rust preparation passes, runtime guard implementations, and executor are validated by `vm/flick-vm/tests/engine_opt_benches.rs` and differential suites. |
| `Formal/FlatHeap.lean` (`FlatHeap/{Layout,Sim}.lean`) | `FlatVal.taggedWord_tag_inj`, `flat{Construct,Match,Field,FieldSlot}_zero_string_allocs`, `{alloc,constructTagged,allocRecordShaped,allocClosure,flatDup}_preserves_flatSim`, `flatBytecode_{step,run}_refines` (pinned in `Formal/Axioms/Memory.lean`) | `#1820` Engine flat value/heap refinement: injective 8-byte NaN-boxed `FlatVal` encoding (`taggedWord_tag_inj`), zero heap string allocations for interned construct/match/field/field-slot operations, and a `FlatSim` simulation relation between `FlatHeap` and Reference `MemoryMachine.Heap` preserved by allocation, tagged construction, shaped records, closures, duplication, and bytecode execution (`flatBytecode_run_refines`). Covers the Lean model of flat layout and simulation; the Rust `FlatVal`/`FlatHeap` in `vm/core/src/flat/` and Engine executor are checked by unit and differential suites. |
| `Formal/FlatHeap.lean` (`FlatHeap/{ItemWords,Counts,CountSteps,Data}.lean`, `FlatHeap/FlatList*.lean`) | `chunks_flatten`, `flatten_chunks`, `chunks_getElem?`, `chunks_putAt`, `chunks_append`, `itemAt_putAt_{self,ne}`, `box_in_place_reads`, `{release,takeApart}_counted`, `Counted.same_view`, `{makeList,readItem,lendItem,takeItem,putItem,append,boxItems}_ok`, `dropVal_flatList`, `means_of_flatSim`, `{makeList,readItem,lendItem,takeItem,putItem,mapItem,append,boxItems}_means`, `{makeList,readItem,lendItem,takeItem,putItem,append,boxItems}_zero_string_allocs` (pinned in `Formal/Axioms/FlatLists.lean`) | Lists that keep the fields of their items side by side: for every heap whose counts are exact and every set of other roots, each operation gives the list or item that the ordinary layout would, leaves the data of all other roots alone, keeps the count of every object equal to the number of pointers to it, and allocates no string. `takeItem_ok` and `putItem_ok` assume that the list has one owner, that the index is in range, and that the spare object holds no pointers. Covers the Lean model of the operations; the Rust in `vm/core/src/flat/` and the native code are checked by unit and differential suites. |
| `Formal/HotSwap.lean` (`HotSwap/{Compat,Transfer,Migrate,Session}.lean`) | `subsumes_generalize_mono`, `not_subsumes_{narrow_poly,widen_effect,narrow_param_cap}`, `swap_preserves_cfgTy`, `swap_old_frame_and_new_call`, `migration_preserves_cfgTy`, `migration_in_place_preserves_cfgTy`, `migration_rollback_atomic`, `SessionOk.{exec,swap,migrate}`, `old_frame_well_typed_under_extended_store`, `hotSwap_progress_unaffected` | λFlick live-session calculus (`#989`): scheme-subsumption compatibility, two-version execution of suspended frames vs. new calls, typing preservation across compatible swaps and pure `Old -> New` state-cell migrations, and atomic rollback on migration failure or divergence. Covers the λFlick session model; Rust `VmSession` hot swap, cache invalidation, and `.fvm` images are checked differentially (see [sessions.md](sessions.md#3-live-hot-swap-and-typed-state-cell-migrations)). |

### 6.2 Translation & implementation assumptions, unsupported constructs, and executable counterexample regressions

The table below lists every boundary assumption and construct outside the Lean
quantification alongside the executable counterexample and regression tests
that guard it in Rust (`flick-ir/src/memory/aggregate_tests.rs`,
`flick-model/tests/model/memory_m4_counterexamples.rs`, and the M2/M3 suites):

| Assumption / unproved gap | Why outside the Lean theorem | Executable regression / counterexample anchor |
| - | - | - |
| **Rust compiler & VM correspondence** (`flick-core::opt::perceus`, `flick-ir::memory::validate`, `flick-vm::reference`) | No verified extraction from Lean to Rust; Lean models the abstract IR passes and full `flick_ir::memory` machine (`Formal/MemoryMachine.lean`), and `just model-certs` checks per-execution Reference step traces in Lean (validating transition continuity, rule names, LIFO finalizer order, arena retirement, and final teardown), not universal equivalence of all Rust executions. | `vm/flick-vm/tests/lean_rules_coverage.rs`, `flick-model/tests/memory_certs.rs` (`just model-certs`), `flick-ir/src/memory/aggregate_tests.rs`, `memory_aggregates.rs`, `memory_specialize.rs`, `memory_m3_reuse.rs`, `memory_inventory.rs` (1,064/1,064 profiles). |
| **Engine `prepare`, `FlatVal`/`FlatHeap` and executor correspondence, intra-block fusion, the Engine's Cranelift native regions, runtime `VmSession` hot-swap, native C FFI, and `.fvm` images** | `translate_correct` (`#980`), `optimizeAll_translate_correct` (`#981`), and `flatBytecode_run_refines` (`#1820`) prove the Lean base translation, preparation passes, and `FlatHeap` simulation against the memory machine, and `Formal/HotSwap.lean` (`#989`) proves typing preservation and atomic migration rollback for the λFlick live-session calculus. `just model-certs` checks per program (not universally) that Rust's `prepare_base` matches Lean's `translate`; the Rust Engine `FlatVal`/`FlatHeap` (`vm/core/src/flat/`), preparation passes and executor, boundary marshaling to/from cold `Heap`/`Value`, intra-block peephole fusion, the Engine's native Cranelift integer loops and pure regions, runtime `VmSession` hot-swap and cache invalidation, native C FFI (`#987`), and `.fvm` image save/load lie outside Lean. | `just model-certs` (`flick-model/tests/bytecode_certs.rs`), `vm/flick-vm/src/engine/lean_cert_tests.rs`, `vm/flick-vm/tests/engine_opt_benches.rs`, `vm/flick-vm/tests/native_{loops,regions}.rs`, `flick-model/tests/model/{memory_tier1_diff.rs,hotswap_vm_diff/mod.rs,memory_image_roundtrip.rs}`, `vm/flick-vm/tests/{hot_swap.rs,hot_swap_migrations.rs,c_ffi.rs,c_ffi_callbacks.rs,c_ffi_safety.rs}`, `just language-vm`, `just vm-cases` (see [sessions.md](sessions.md)). |
| **Premise violations (`parameters.Nodup`, token balance, reuse-token isolation, aggregate reuse rejection, `CellLayout` mismatch)** | Theorems quantify over `checkRepTokens`-accepted inputs with distinct parameters and valid operations; broken premises must fail loudly. | `memory_m4_counterexamples::m4_counterexample_{duplicate_param_unbalanced_dup_and_stale_read_rejected,reuse_token_escape_rejected,runtime_aggregate_rejected_in_reuse_ops,equal_capacity_incompatible_cell_layout_forces_fallback}`; `flick-ir` `rejects_duplicate_parameters_even_with_balanced_body` & `rejects_aggregate_reuse_in_nested_unselected_branch`. |
| **Dynamic runtime type soundness inside `evalMemPrefix`** | `evalMemPrefix_sound` is a partial-correctness/preservation theorem (`evalMemPrefix = some out → ...`); dynamic type-tag errors (`project` on `.imm`, `unbox*` on non-`boxedAgg`) return `none` rather than being ruled out by a full λFlick-to-`MemBlock` type-preserving compiler proof. | `memory_aggregates.rs`, `memory_m4_counterexamples::m4_aggregate_*`, `memory_m3_reuse.rs`. |
| **Counted heap acyclicity outside `Ref` / `Arena` handles** | `HeapBalanced` assumes an acyclicity `rank` over counted heap edges; Rust lowering must never construct strong self-owning closure/dictionary cycles, and `Ref` cycles rely on selective detach or root-arena teardown. | `memory_m3_cycles.rs`, `memory_m4_counterexamples::m4_boundary_ref_cycle_root_arena_retention_vs_prompt_acyclic_release`. |
| **Non-reusable storage kinds (`Closure`, `Task`, `String`, `BigInt`, `Dictionary`, `ListSlice`, `Arena`, `Cell`)** | Modeled uniformly as `AggSlot.opaque` fallback in Lean; exact per-kind runtime checks live in `vm/flick-vm/src/reference/reuse.rs`. | `memory_m4_counterexamples::m4_boundary_non_reusable_storage_kinds_fall_back_cleanly`, `memory_m3_reuse.rs`. |
| **Full multi-frame calls, closures, `control` continuations, cooperative fibers, STM, and async interleavings vs. erased source equivalence** | `Formal/MemoryMachine.lean` (`#979`) mechanizes multi-frame calls, closures, one-shot `tail`/`abort`/`control` handlers, `raise`/unwind, C0–C6 scopes/arenas, cooperative fibers, and host calls for determinism, progress, and exact-once LIFO finalization; erased-source semantic equivalence (`Formal/MemorySoundness.lean`) remains scoped to single-frame `MemBlock` + prefix/scope unwind, and STM/host-library internals remain modeled via explicit intrinsics and the `HostOracle` relation. | `flick-model/tests/memory_certs.rs`, `memory_m4_counterexamples::m4_unwind_live_reuse_token_nested_aggregate_and_arena_lifo_on_failure_and_abort`, `memory_m2_signals.rs`, `memory_stage4*.rs`, `tests/language`. |
| **Generational handle provenance, stale-handle rejection, and machine integer / refcount overflow** | Lean uses unbounded `Nat` IDs and refcounts (`ObjId := Nat`) and does not model `usize` saturation or execution/generation tags on `Arena`/`Ref` handles. | `memory_arena_defects.rs`, `memory_retired_owner.rs`, `memory_m2_arenas.rs`, `flick-ir` `validation_tests.rs`. |
| **Host/FFI `HostBridge` wire marshalling & cross-heap handle symmetry** | Foreign calls and localhost-TCP Node worker handle tables are outside Lean. | `memory_stage5_ffi.rs`, `memory_stage5_host.rs`, `memory_m2_host_bridge.rs`. |
| **Target-specific physical ABI layout, niche packing, native/Wasm codegen, and OS allocator reclamation** | `CellLayout` is target-independent (`{ capacity, align, ownership }`); physical byte offsets, LLVM/Wasm lowering, and OS heap freeing belong to Phase W/N. | `flick-backend-support::layout` unit tests; Wasm/native codegen remains Phase W/N. |
| **Ownership, loan, and storage-exclusivity evidence (`#1678`)** | `OwnershipEvidence`, `OwnershipSummary`, and `ModuleOwnershipPlan` carry checked non-duplicable moves (`NonDuplicableMove`), exclusive writable allocations (`ExclusiveAllocation` at `SubobjectPath`), and bounded read-only loans (`ReadOnlyLoan`, valid even when the parent is shared) across `.iface`, specialization, portable IR, and memory IR (`Program.op_ownership`). Lean's `Formal/MemoryReuse.lean` and `Formal/MemoryMachine.lean` prove token balance and dynamic uniqueness/alias preservation of `DropReuse`/`ReuseRecord` and `Update` in the abstract machine, while the Rust IR validator (`flick-ir/src/validate/ownership.rs`), `flick-backend` capability preflight (`P012`), `flick-backend-support::ownership`, and per-backend lowerings (JS, Go, direct Wasm, VM) lie outside Lean and are validated fail-closed by executable tests and `flick-model`. | `flick-ir` `validate::typed_tests::ownership`, `flick-backend-support::ownership::tests`, `flick-core/tests/ownership_evidence.rs`, `tests/run/codegen/record_update_alias.fl`, `flick-backend/tests/contract/storage.rs`, `flick-model` ownership checks. |

### 6.3 Checked moves, read-only loans, and storage-exclusivity boundary (`#1678`)

Release lowering distinguishes three validated ownership facts independently of
target representation (`flick-ir/src/ownership.rs`,
`flick-backend-support/src/ownership/`):

1. **`NonDuplicableMove`** — the source cannot duplicate the handle (`!Dup`,
   `Owned`, `Local`, `Once`), preserving move transfer across module interfaces
   and polymorphic specialization without introducing a runtime ownership box.
   It does **not** by itself authorize destructive in-place writes.
2. **`ExclusiveAllocation { path }`** — an exact writable allocation or
   subobject path (`SubobjectPath`) is provably unaliased and dead after update
   or confined to a private aggregate scratch slot across a loop. Any shared
   subtree, retained slice (`List.slice`/`take`/`drop`/`tail`, `Bytes.slice`,
   `[h, ...rest]`), captured closure/task/generator, pending `defer`/`errdefer`
   cleanup, retaining foreign call (`retention != Call`), unknown callback, or
   live old version invalidates exclusivity fail-closed. So does any place that
   keeps a value whose tail is the binding (a stored or updated field, an
   assignment, a branch), a function that keeps or gives back its argument, and
   another operand of the same expression that names the binding: a backend may
   read a pure operand after a later one ran.
3. **`ReadOnlyLoan { path, parent_may_be_shared }`** — a field or handle may be
   read for a bounded synchronous lifetime (`borrow_read` or non-escaping field
   projection) even when its parent is shared, without authorizing writes.

Validation is fail-closed at every boundary: `.iface` import (`iface::read`),
portable IR validation (`flick-ir/src/validate/ownership.rs`), backend request
preflight (`flick-backend::check_storage`, rejecting unsupported required
`ownership.*` capabilities with `P012`), direct Wasm `Generator::build`, and
memory-IR validation (`flick_ir::memory::Program::validate_evidence` over
`op_ownership`). An optional optimization may always fall back to ordinary
persistent storage; a mandatory capability (`required_capability: Some(...)`)
that a backend cannot honor fails capability preflight rather than silently
degrading.

## 7. Platform and completion gates

M owns the common RC/arena contract and its model/Lean obligations.
Platform-independent portions of W2/W3 reuse this machinery. LLVM IR
lowering lives in the backend component; native code generation and linking
are host stages of N (revision 2026-11-13). Neither a native compiler nor
host garbage collection can discharge M1–M4.

Completion requires evidence on the full requested scope: all corpus
programs on counted execution with zero live objects after explicit
teardown; M2 release/use/retention tests; FBIP fallback and cell-cycle
tests; and the corresponding Lean build without extra axioms or `sorry`.
The implementation table is intentionally narrower than these gates and
must not be used to redefine them.
