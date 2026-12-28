# Bounded Auto-Arena Inference (`#2564`)

Flick automatically infers bounded, scope-local bump arenas for short-lived,
non-escaping request and parsing temporaries without requiring explicit `Arena`
annotations in user source. The optimization lowers ordinary heap allocations
(ADTs, records, strings, and intermediate parse buffers) into bounded bump slabs
that skip reference-counting traffic in `O(1)` and reclaim memory in bulk at
function or loop-iteration boundaries.

## Architecture

Auto-arena inference spans four layers, keeping pure-scalar modules free of
arena overhead and preserving Flick's memory, region, and effect contracts:

| Layer | Location | Responsibility |
| --- | --- | --- |
| Shared escape & scope analyzer | `flick-backend-support/src/specialize/arena_infer.rs` + `arena_infer/` | Conservative intra-procedural escape analysis over `SpecializedProgram`, fixpoint callee parameter-borrow summaries, small-slice promotion detection, mixed RC-child finalizer classification, and `ArenaPlan` / `ArenaReport` emission. |
| Freestanding C99 bump runtime | `backends/native/runtime/include/flick_native_arena.h`, `src/bump_arena.c`, `src/rc.c`, `src/arena.c` | Bounded slab bump allocator (`flick_bump_arena_t`) with `FLICK_FLAG_ARENA` O(1) RC bypass, LIFO finalizer registration, geometric growth up to a `256 KiB` retained cap, immediate oversized spike-slab reclamation, and zero libc/WASI imports on `__wasm__`. |
| LLVM native codegen | `backends/native/src/codegen/arena_alloc.rs`, `arena_prune.rs`, `component/mod.rs` | `EmitOptions::auto_arenas` (`--auto-arenas true\|false`, enabled by default in release builds, disabled in debug), lazy `RuntimeUsage::mark_arena()` linking, unboxed-site pruning, loop-local arena reset, guaranteed exit-path teardown, and small-slice RC promotion. |
| Engine VM scratch arena | `vm/core/src/flat/scratch_arena.rs`, `vm/engine/src/opt_auto_arena.rs`, `opt_auto_arena_scan.rs` | Pure `#![forbid(unsafe_code)]`, `wasm32`-clean bounded scratch arena inside `FlatHeap` with `OBJ_FLAG_SCRATCH_ARENA`, `PrepareOpts::auto_arenas` (`true` in `PrepareOpts::all()`, `false` in `PrepareOpts::base()`), side-table `VmArenaPlan` (zero new opcodes), and `ColdEnd::Loop` / tail-call scope recycling. |

## Escape Analysis and Explicit Decline Reasons

Both analyzers are intentionally conservative and pay near-zero compile cost on
irrelevant functions via an O(1) fast bail-out (skipping pure-scalar functions,
functions with no eligible allocations, or effectful/suspending functions before
building dataflow maps).

When an allocation site cannot be proven to stay strictly within its enclosing
function or loop iteration, inference declines it explicitly under
`ArenaSkipReason` and keeps ordinary RC:

| `ArenaSkipReason` | Trigger | Fallback behavior |
| --- | --- | --- |
| `EscapesReturn` | Allocation (or alias/field projection) reaches a return value or outliving outer scope. | Ordinary RC allocation. |
| `EscapesSlice` | A returned slice/view borrows directly from a large temporary buffer and promotion is not admitted or not beneficial. | Either keep the input buffer on ordinary RC or promote only the returned small slice (see below). |
| `EscapesCapture` | Allocation is captured by an escaping closure environment. | Ordinary RC allocation. |
| `EscapesForeign` | Allocation is passed to an FFI/foreign callback or external host boundary. | Ordinary RC allocation. |
| `SuspendingOrEffectful` | Enclosing function performs effects (`Perform`, `Handle`, `Task`, `Await`, `Scope`, `Yield`, or `Try`) where continuations or concurrent tasks could observe or extend lifetimes. | Entire function stays on ordinary RC. |
| `EscapesMutableStore` | Allocation is written into a `Ref`, mutable cell, or non-local mutable storage. | Ordinary RC allocation. |
| `UnboundedGrowth` | Loop-carried accumulator or recursive TCO cycle (`target_reaches_self`) where temporary memory could grow without bound across iterations. | Ordinary RC allocation (recursively tail-called functions still admit iteration-local temporaries that die before the self-tail jump). |
| `MixedChildNotFinalizable` | Arena-allocated node holds an ordinary RC child whose drop callback cannot be registered safely on the arena finalizer list. | Ordinary RC allocation. |

The Engine VM reads an instruction it does not know as one that lets every
operand escape (`Flows` in `opt_auto_arena_scan.rs`): an object stays in the
arena only when each instruction that reads it is named there as harmless.

### Small-Slice Promotion

When a request/parser function allocates a large temporary buffer (for example a
JSON or header payload) and returns only a small `String.slice` / `Bytes.slice`
derived from it, keeping the large input buffer alive would pin memory
unnecessarily. When the slice is the sole escaping reference to an otherwise
non-escaping buffer, LLVM codegen emits `flick_string_promote_rc` /
`flick_bytes_promote_rc` to copy only the small returned slice onto ordinary RC
while reclaiming the large input buffer and parse AST immediately with the
arena.

### Mixed RC-Child Finalization Rule

An arena-allocated object is allowed to hold pointers to ordinary RC-managed
heap values (for example a caller-owned `String` header embedded inside a
request-local parse tree node). To guarantee zero leaks:

1. **Native C99 (`flick_bump_arena_t`)**: every admitted arena node whose fields
   may reference ordinary RC values registers a lightweight `(ptr, drop_fn)`
   entry on the arena's finalizer list. Both `flick_bump_arena_reset` (per loop
   iteration) and `flick_bump_arena_destroy` (normal return, early error, or
   abort) execute registered finalizers in strict LIFO order before resetting or
   freeing slabs. Arena-local children carry `FLICK_FLAG_ARENA`, so their
   `flick_rc_retain` / `flick_rc_release` calls exit in O(1) without touching
   refcounts.
2. **Engine VM (`FlatHeap`)**: every scratch-allocated object stamps
   `OBJ_FLAG_SCRATCH_ARENA` alongside an immortal refcount sentinel
   `rc = u32::MAX`. Because every `rc == 1` uniqueness guard (`UnpackOwned`,
   `record_update`, `list_append`, `DropReuse`) checks `rc == 1`, scratch values
   are automatically treated as non-unique without modifying existing flat-heap
   operations, while `dup_ptr`, `release_ref`, and `drop_reuse` bypass RC in
   O(1). An object with a field outside the arena registers on the scope's LIFO
   `finalizable_ptrs` vector so ordinary RC children are released deterministically
   on `reset_scratch_scope` and `pop_scratch_scope` (including unwind, error,
   and cancellation paths).

## Bounded Slabs and Spike Reclamation

To prevent a single oversized request from permanently inflating steady-state
memory across subsequent small requests:

- **Native C99 (`bump_arena.c`)**: starts at `8 KiB` (`FLICK_BUMP_INIT_SLAB`),
  grows geometrically up to a retained cap of `256 KiB`
  (`FLICK_BUMP_MAX_RETAINED_BYTES`). Any slab exceeding the cap (or pushing
  retained capacity past the cap) is marked as a spike slab and freed back to
  the OS immediately on `flick_bump_arena_reset` (and all slabs are freed on
  `flick_bump_arena_destroy`).
- **Engine VM (`scratch_arena.rs`)**: allocates slabs lazily on first use
  starting at `1 KiB` (`128` words), with the same `256 KiB` (`32,768` words)
  retained cap (`SCRATCH_MAX_RETAINED_WORDS`). On `reset_scratch_scope`, any
  oversized spike slab is immediately returned to `FlatHeap`, dropping
  `live_scratch_bytes` back below the retained cap before the next iteration.
  Debug builds also invalidate slab generations (`word_gens`) on reset and pop
  so any dangling reference traps immediately as `Error::InvalidObject`.

## Formal Model and Lean Contract Impact

Auto-arena inference is a purely semantics-preserving backend and runtime
optimization:

- **Source syntax, typing, effects, and explicit regions (`docs/formal/memory.md`,
  `docs/formal/regions.md`)**: unchanged. Explicit `Arena` APIs and region
  lifetimes retain their exact contract.
- **VM Lean bytecode certification (`formal/Formal/Bytecode/Syntax.lean`)**:
  unchanged. `PrepareOpts::base().auto_arenas` is `false`, `VmArenaPlan` is
  stored as side metadata on `Prepared` with zero new `Instr` opcodes, and
  `lean_cert_tests::every_instruction_has_a_lean_bytecode_constructor` remains
  green without modification.
- **Native freestanding Wasm**: modules that do not admit any inferred arena do
  not call `RuntimeUsage::mark_arena()` and link zero bump-arena code; modules
  that do admit arenas link freestanding `bump_arena.c` with `0` libc/WASI
  imports (`6,523 B` wasm for the standalone `bump-arena` probe).

## A/B Measurements

Recorded on `2026-12-27` (`x86_64-unknown-linux-gnu`, Linux, `--release`).

### 1. Native LLVM Backend

Harness: `cargo test -p flick-backend-native --release -- --ignored --nocapture measure_native_auto_arenas_before_after`
Workload: JSON-like request parser batch (`parse_batch(50_000)`) plus mixed-size
spike recovery (`parse_with_spike(200, 50)`).

| Metric | Auto-Arenas Disabled | Auto-Arenas Enabled | Delta |
| --- | ---: | ---: | ---: |
| Codegen / emit time (`emit_us`) | `975 µs` | `932 µs` | `-4.4%` (noise-level overhead) |
| Admitted functions / alloc sites | `0 / 0` | `4 / 30` | `+4 fns / +30 sites` |
| Statically omitted RC ops | `0` | `60` | `+60` |
| Small-slice RC promotions | `0` | `1` | `+1` |
| Wall time (`wall_us`) | `4,832 µs` | `3,391 µs` | **`-29.8%` (`1.43×` faster)** |
| Ordinary RC allocations (`rc_allocs`) | `350,000` | `0` | **`-100%` (`350k -> 0`)** |
| Peak ordinary RC bytes (`peak_rc_bytes`) | `274 B` | `0 B` | **`-100%`** |
| Bump arena allocations / resets | `0 / 0` | `350,000 / 50,000` | `7` bump allocs/iter |
| Peak retained arena bytes (`peak_arena`) | `0 B` | `8,192 B` | Bounded single `8 KiB` slab |
| Spike slabs freed on reset (`spike_freed`) | `0` | `3` | Immediate spike recovery |
| Live RC allocations at exit (`rc_live`) | `0` | `0` | Zero leaks |
| Peak RSS (`peak_rss_kb`) | `8,704 KiB` | `8,704 KiB` | `0%` RSS growth |
| Parity (`result` / `spike_res`) | `1251963890` / `263627` | `1251963890` / `263627` | Exact match |

### 2. Engine Register VM

Harness: `cargo test -p flick-vm --release --test auto_arenas -- --ignored --nocapture measure_vm_auto_arenas_before_after`
Workload: `parse_batch_rec(10_000)` (tail-recursive), `parse_batch_while(10_000)`
(`while` loop via `ColdEnd::Loop`), and `parse_with_spike(200, 50)` (mixed-size
requests with an 800-node spike at iteration 50).

| Workload | Mode | `prep_us` | `run_us` | Admitted Fns / Sites | Ordinary Heap Allocs | Scratch Allocs / Resets | Skipped RC Ops | LIFO Finalizers | Peak Scratch | `VmHWM` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `parse_batch_rec(10k)` | Disabled | `1,126 µs` | `27,879 µs` | `0 / 0` | `100,001` | `0 / 0` | `0` | `0` | `0 B` | `284,312 KiB` |
| `parse_batch_rec(10k)` | Enabled | `1,068 µs` | `30,335 µs` | `2 / 6` | `70,001` (`-30%`) | `30,000 / 10,000` | `70,000` | `30,000` | `1,024 B` | `284,312 KiB` |
| `parse_batch_while(10k)` | Disabled | `731 µs` | `27,334 µs` | `0 / 0` | `100,003` | `0 / 0` | `0` | `0` | `0 B` | `284,568 KiB` |
| `parse_batch_while(10k)` | Enabled | `825 µs` | `28,471 µs` | `1 / 3` | `70,003` (`-30%`) | `30,000 / 10,000` | `70,000` | `30,000` | `1,024 B` | `284,568 KiB` |
| `parse_with_spike(200,50)` | Disabled | `2,050 µs` | `2,523 µs` | `0 / 0` | `4,810` | `0 / 0` | `0` | `0` | `0 B` | `284,568 KiB` |
| `parse_with_spike(200,50)` | Enabled | `1,772 µs` | `2,572 µs` | `3 / 27` | `4,206` (`-12.6%`) | `604 / 200` | `1,412` | `604` | `1,024 B` | `284,568 KiB` |

Every VM run produced exact Reference parity and zero leaks (`Heap::finish().is_ok()`).
In `parse_with_spike`, `10` sites in the recursive accumulator builder
`build_spike_depth` were explicitly declined as escaping (`skipped_esc=10`) while
the loop-local temporaries were admitted (`admitted_sites=27`, `scratch_resets=200`).
Direct unit verification (`flat_heap_scratch_spike_slab_frees_immediately_on_reset`)
confirms oversized spike slabs (`> 256 KiB`) are freed back to `FlatHeap`
immediately on `reset_scratch_scope`.

### Missed Opportunities and Known Trade-Offs

- **VM string temporaries & `UnpackOwned` mixed-child trade-off**: in the Engine
  VM, `Construct` and `Record` sites are scratch-allocated while `String`
  concatenations remain ordinary `FlatHeap` allocations. Because scratch nodes
  carry the non-unique `rc = u32::MAX` sentinel, `UnpackOwned` takes the shared
  projection path on scratch nodes containing ordinary RC `String` children,
  trading `30,000` avoided ordinary ADT allocations and `70,000` skipped scratch
  RC operations against `30,000` additional field dups/finalizer drops — leaving
  VM wall time roughly flat (`+4–8%`) on string-heavy parses while cutting
  ordinary heap allocations by `30%`. Extending VM scratch placement to
  non-escaping string temporaries (as LLVM native already does, yielding `-29.8%`
  wall time and `350,000 -> 0` RC allocs) is the highest-leverage follow-up.
- **Cross-function tail calls on VM**: Engine `reuse_frame` pops the caller's
  scratch scope before entering a different callee, so cross-function
  `TailCall`/`TailCallDirect` arguments are conservatively declined on VM. On
  LLVM native, non-recursive tail calls execute before `flick_bump_arena_destroy`
  and can safely borrow arena-allocated arguments, while recursive TCO cycles
  (`target_reaches_self`) remain conservatively guarded.
- **Intra-procedural scope & effects**: allocations that cross `Perform`,
  `Handle`, `Task`, `Ref`, or closure capture boundaries stay on ordinary RC by
  design.

## Verification Coverage

- **C99 Runtime (`node backends/native/runtime/tests/run.mjs`)**: `arena_consumer.c`
  verifies bump allocation, zero RC traffic on `FLICK_FLAG_ARENA`, mixed RC-child
  LIFO finalization (`live_allocations == 0`), per-loop reset, oversized spike
  reclamation (`live_arena_bytes <= 256 KiB` after reset), and error/abort
  teardown across `-O0`/`-O2`, 32/64-bit, and freestanding `wasm32` (`0` imports).
- **Analyzer (`cargo test -p flick-backend-support --features specialize arena`)**:
  unit tests for O(1) fast skip, borrow fixpoint, escape reasons, small-slice
  promotion, mixed-child finalizer classification, and recursive TCO safety.
- **Native Codegen (`cargo test -p flick-backend-native`)**: `tests_arena.rs`
  verifies A/B parity, `--auto-arenas` toggle, zero leaks across errors at every
  stage, small-slice promotion, mixed-child finalization, spike slab reclamation,
  and freestanding `wasm32` zero-import linking.
- **VM (`cargo test -p flick-vm --test auto_arenas`)**: verifies Reference vs
  Engine (disabled, enabled, and `ForceFail` guard fallback) parity and zero
  leaks across tail-recursive and `while` loops, small-slice extraction, mixed
  RC-child LIFO finalization, errors at every allocation stage, suspension and
  cancellation (`Perform` / `Scope.run`), `Effect.Concurrency.race_all`, escaping
  closures and `Ref` storage, and spike-slab reclamation.
