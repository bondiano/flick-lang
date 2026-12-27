# Bounded Closure-Family Defunctionalization (`#2560`)

Flick eliminates per-call heap closure allocations and indirect function-pointer
dispatch when a local function-typed value or parameter flows from a small,
statically bounded family of known callees (`2..=4`). Single-callee bindings
(`size == 1`) remain on the existing direct-call and non-escaping closure
scalar-replacement paths (`#2534`, `#981`), and any unsafe or unbounded call
site falls back unchanged to generic closures.

## Architecture

Defunctionalization runs in two coordinated layers sharing the same bounded
family limit (`MAX_FAMILY_SIZE = 4`) and explicit fallback discipline:

1. **Shared specialized-IR pass (`flick-backend-support/src/specialize/defunc.rs`)**
   - Runs over `SpecializedProgram` immediately after whole-program
     monomorphization (`specialize_for_target` + `join_lambdas`) and before
     signature construction, CGU partitioning, and LLVM lowering in
     `backends/native/src/codegen/mod.rs`.
   - Any `SpecializedProgram` consumer can invoke
     `defunc::defunctionalize(&mut specialized, &DefuncConfig::default().with_lang(&program.lang))`
     and inspect the structured `DefuncReport`.
   - Emits only existing `SpecExprKind` constructs (lifted `SpecializedDef`
     helpers with `InlineHint::Prefer`, `If`/`Match`/`Block`/`Let`, unboxed
     `Tuple`/`SpecPat::Tuple`, and `CallDirect`), requiring zero IR schema
     changes across backends.
   - Prunes top-level specialized definitions that become unreachable from
     `program.roots` and `program.instances` after rewriting factories and
     higher-order workers, removing dead closure allocation helpers and
     unneeded C99 runtime slices.

2. **Engine register-VM pass (`vm/engine/src/opt_defunc.rs`)**
   - Runs in `apply_prepare_opts` (`vm/engine/src/prepare.rs`) immediately after
     `optimize_join_calls`, gated by `PrepareOpts::defunc_closures` (enabled in
     `PrepareOpts::all()`, disabled in `PrepareOpts::base()` and
     `PrepareOpts::fused_only()`).
   - Computes bounded semi-lattice `ClosureSet` facts (`Bottom | Finite(1..=4) |
     TooLarge | Top`) across hot-reachable functions: intra-procedural CFG joins
     (`Branch`, `CompareBranch`, `MatchBranch`, `SwitchTag`, `Jump`),
     inter-procedural `Return` summaries (closure factories), direct/`Loop`
     parameter propagation, and closure-capture propagation (`Closure` ->
     `Project`/`ProjectOwned`, covering `Try`/`Handle` body thunks).
   - Rewrites admitted non-fallback `Apply` / `TailApply` sites (`2..=4` known
     2-parameter single-return closure codes) into chained existing opcodes:
     `GuardInlined { callee: Some((f, c_i)), miss_pc: next_arm }` followed by
     either a spliced short pure leaf body (`opt_short_body::build_spliced_chunk`)
     or a direct `Call` / `TailCall` arm, terminating in the original generic
     `Apply` / `TailApply` fallback.
   - Uses zero new bytecode opcodes, preserving Lean bytecode certification
     (`lean_cert_tests`), `verify_bytecode`, Wasm native-region lowering, forced
     guard fallbacks, debugger hooks, fuel limits, exceptions, and effect
     suspension.
   - Chained `GuardInlined` arms testing the same `fn_slot` under
     `GuardMode::Normal` (with no debugger or stack-depth limit) step between
     arms without incrementing `EngineMetrics::guard_fallbacks`; missing the
     final arm into generic `Apply` (or running under `ForceFail`, debug, or a
     stack limit) still records a fallback.

## Admission Criteria and Budgets

### Shared Specialized-IR Pass (`flick-backend-support`)

| Parameter | Default | Source |
| --- | ---: | --- |
| `max_family_size` | `4` | `MAX_FAMILY_SIZE` |
| `max_captures` (packed branch-local slots) | `3` | `MAX_PACKED_CAPTURES` (fits 4-field unboxed `%flick_agg_`) |
| `max_site_growth_nodes` | `64` | `DEFAULT_MAX_SITE_GROWTH` / `InlineBudget::max_call_growth` |
| `max_program_growth_nodes` | `1,024` | `DEFAULT_MAX_PROGRAM_GROWTH` / `InlineBudget::max_module_growth` |

Two lowering strategies are selected per site (`DispatchStrategy::Auto`, or
overridden via `EmitOptions::with_defunc_strategy`):

- **`DispatchOutsideLoop`**: Sinks the continuation (including loops and
  specialized higher-order workers such as tail-recursive `fold_n`) into each
  branch of the closure-producing `If`/`Match` tree. Branch-local captures stay
  local to their branch; outer captures are snapshotted once before the
  decision tree so capture evaluation count is exact-once.
- **`TagSwitch`**: Packs `(tag: Int, branch_local_captures...)` into an unboxed
  tuple (`%flick_agg_` on LLVM native, zero heap allocation; neutral zero/empty
  static literals fill inactive slots) and rewrites each call site into a
  compact `if tag == i then direct_call_i(...)` chain. Preferred when the
  continuation is large or not loop-bearing and within `max_captures`.

### Explicit Skip Reasons

Every declined site is recorded in `DefuncReport::skipped` / `DefuncReport::sites`
(and `VmDefuncReport::skipped` in the VM pass):

| Reason | Meaning | Fallback |
| --- | --- | --- |
| `SingleCalleeDirect` | Family size is `1` | Kept on `#2534` SROA / `#981` direct-call / short-apply paths |
| `OpaqueCallee` | Branch includes an unknown parameter, dynamic value, or outer `var` | Generic heap closure + indirect call |
| `FamilyTooLarge` | Distinct callees exceed `max_family_size` (`4`) | Generic heap closure + indirect call |
| `EscapingValue` | Binding is returned, captured by another closure, stored, or assigned | Generic Perceus RC closure |
| `RecursiveCycle` | Local `fun rec` or cyclic closure factory | Generic closure / existing direct recursion |
| `BudgetExceeded` | Estimated IR node or bytecode growth exceeds site/program cap | Generic closure / baseline `Apply` |
| `PartialAppMismatch` | Branch arities disagree or call site partially/over-applies binding | Generic partial-application closure |
| `EffectfulOrSuspending` | Closure body, condition, or enclosing continuation uses `Perform`/`Handle`/`Task`/`Await`/`Yield`/runtime dicts | Generic closure / selective CPS (`#2532`) |

### VM Engine Budgets (`vm/engine/src/opt_defunc.rs`)

- `MAX_VM_FAMILY_SIZE = 4`
- `MAX_DEFUNC_CALLER_INSTRS = 512`
- `MAX_DEFUNC_CALLER_SLOTS = 1,024`
- `MAX_DEFUNC_PROGRAM_GROWTH = 1,024` instructions per prepared image
- `MAX_INTERPROC_ROUNDS = 6` fixed-point iterations

## Semantic Guarantees Preserved

- **Exact-once capture evaluation**: Outer captures are snapshotted before the
  decision tree and branch-local expressions (`"ab" ++ "c!"`, stateful `Ref`
  setup) run once when selecting the branch, never per loop iteration.
- **Perceus RC ownership & zero leaks**: Managed captures (`String`, ADTs)
  inside unboxed `%flick_agg_` tuples and lifted helpers follow exact retain/
  release balance; neutral empty strings in `TagSwitch` use `FLICK_FLAG_STATIC`
  constants (zero malloc, no-op release). Native tests assert
  `live_allocations == 0` and VM tests assert `Heap::finish().is_ok()`.
- **Exceptions, effects, suspension, fuel, and debugging**: Effectful/suspending
  closures on native decline to selective CPS (`live_frames == 0`). In the VM,
  non-pure family members lower to guarded direct `Call` / `TailCall` arms so
  `Fail.fail`/`try`, `control`/`resume`, `OutOfFuel`, debugger stepping, and
  `GuardMode::ForceFail` behave identically to the reference interpreter.

## Measurements

Recorded on `2026-12-27` (`x86_64-unknown-linux-gnu`, Linux) from the
reproducible opt-in measurement harnesses in
`backends/native/src/codegen/tests_defunc.rs` (`measure_native_defunc_before_after`)
and `vm/flick-vm/tests/defunc_closures.rs` (`measure_vm_defunc_before_after`,
`--release` build).

### LLVM Native (`backends/native`)

| Workload & Mode | LLVM IR Size | `TAG_CLOSURE` Alloc Sites | Indirect Call Sites | Runtime Allocs (1,000 iters, `cond=false` / `cond=true`) | Runtime Slices | Growth Nodes | Emit Time |
| --- | ---: | ---: | ---: | --- | --- | ---: | ---: |
| `run_branch` baseline (`defunc=false`) | 6,768 B (161 lines) | 2 | 1 | closure + string | RC + UTF-16 | 0 | 2,234 µs |
| `run_branch` `DispatchOutsideLoop` (default) | **5,959 B** (151 lines) | **0** | **0** | **0 / 1** (`live=0`) | RC + UTF-16 | 17 | 10,935 µs |
| `run_branch` `TagSwitch` (`%flick_agg_`) | **6,209 B** (150 lines) | **0** | **0** | **0 / 1** (`live=0`) | RC + UTF-16 | 9 | 9,608 µs |
| `run_fold` baseline (`defunc=false`) | 4,695 B (133 lines) | >0 | >0 | closure alloc | RC required | 0 | 1,710 µs |
| `run_fold` defunctionalized (`defunc=true`) | **2,565 B** (73 lines) | **0** | **0** | **0 / 0** (10k tail iters) | **none (empty)** | 43 | 4,567 µs |

Key takeaways on LLVM native:
- Eliminating closure objects, closure drop helpers, and unreachable generic
  factory/worker bodies **reduces** final emitted LLVM IR size by **11.9%** on
  `run_branch` (`DispatchOutsideLoop`), **8.3%** on `run_branch` (`TagSwitch`),
  and **45.4%** on `run_fold`.
- `run_branch` executes with `0` heap allocations on the scalar branch and
  exactly `1` heap allocation (`"ab" ++ "c!"`) on the managed branch across
  1,000 iterations, ending at `live_allocations == 0`.
- `run_fold` drops its entire C99 runtime dependency (`runtime_usage.is_empty()`).

### VM Engine (`vm/engine`, `--release`, instrumented counters)

| Workload (10,000 iters) | Mode | Prepared Instrs | `GuardInlined` | Indirect `Apply` Executed | Frames Pushed | `guard_fallbacks` | Prepare Time | Measured Run Time |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `run_branch_loop` (`cond=false`, pure leaf) | `defunc=false` | 154 | 0 | 10,004 | 10,009 | 0 | 963 µs | 6,962 µs |
| `run_branch_loop` (`cond=false`, spliced arm) | `defunc=true` | 162 (+8) | 2 | **4** (-10,000) | **9** (-99.9%) | **0** | 853 µs | **5,706 µs** (-18.0%) |
| `run_branch_loop` (`cond=true`, `String.length`) | `defunc=false` | 154 | 0 | 10,005 | 20,010 | 0 | 963 µs | 7,101 µs |
| `run_branch_loop` (`cond=true`, direct `Call`) | `defunc=true` | 162 (+8) | 2 | **5** (-10,000) | 20,010 | **0** | 853 µs | 7,461 µs |
| `run_factory_worker` (`cond=true`, arm 0 spliced) | `defunc=false` | 91 | 0 | 10,000 | 10,002 | 0 | 472 µs | 3,675 µs |
| `run_factory_worker` (`cond=true`, arm 0 spliced) | `defunc=true` | 99 (+8) | 2 | **0** (-100%) | **2** (-99.98%) | **0** | 371 µs | **3,109 µs** (-15.4%) |
| `run_factory_worker` (`cond=false`, arm 1 spliced) | `defunc=false` | 91 | 0 | 10,000 | 10,002 | 0 | 472 µs | 2,994 µs |
| `run_factory_worker` (`cond=false`, arm 1 spliced) | `defunc=true` | 99 (+8) | 2 | **0** (-100%) | **2** (-99.98%) | **0** | 371 µs | 3,064 µs |

*Note:* Measured run times above were recorded through
`execute_prepared_outcome_measured` (the instrumented interpreter loop) to
report exact `indirect_applies`, `frames`, and `guard_fallbacks` counters.
Spliced pure leaf arms eliminate both indirect dispatch and per-iteration frame
pushes (`10,009 -> 9` and `10,002 -> 2`), cutting instrumented wall time by
`15–18%` with only `+8` bytecode instructions per 2-way site. Non-leaf arms
(such as `cond=true` calling `String.length`, or `run_exc_and_suspend` calling
`Fail.fail` / `Tick.bump`) still eliminate all per-iteration indirect `Apply`
ops via guarded direct `Call` / `TailCall`.

## Reproduction Commands

```bash
# Shared specialized-IR pass tests
cargo test -p flick-backend-support --features specialize defunc

# Native LLVM IR & executable runtime tests + opt-in native measurement table
cargo test -p flick-backend-native defunc
cargo test -p flick-backend-native measure_native_defunc_before_after -- --ignored --nocapture

# VM Engine pass tests + opt-in release measurement table
cargo test -p flick-vm-engine opt_defunc
cargo test -p flick-vm --test defunc_closures
cargo test --release -p flick-vm --test defunc_closures measure_vm_defunc_before_after -- --ignored --nocapture
```
