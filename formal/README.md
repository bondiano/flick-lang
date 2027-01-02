# λFlick in Lean 4

A mechanization of the core calculus in [`docs/formal/core.md`](../docs/formal/core.md),
extended in place with the regions and typing by use of
[`docs/formal/regions.md`](../docs/formal/regions.md); separately, of the runtime
contract λRT in [`docs/formal/runtime.md`](../docs/formal/runtime.md)
(`Formal/RT/`, see [λRT and T5](#λrt-and-t5)); and of the elaboration of classes into
dictionaries in [`docs/formal/elaboration.md`](../docs/formal/elaboration.md)
(`Formal/Elab/`, see [Elaboration and T6](#elaboration-and-t6)). Lean 4.35.0
(`lean-toolchain`), no Mathlib.

The module layer (`type module`, parameterized modules, `Module Sig`, and existential
module witnesses) is checked before this core. [`Formal/Modules.lean`](Formal/Modules.lean)
models named result identities, manifest class/service requirements, and scoped
existential elimination; its rules and limits are in the [module boundary
model](../docs/formal/modules.md). [`Formal/HigherModules.lean`](Formal/HigherModules.lean)
adds grouped static application, returned lexical closures, signature shape
variance and local dictionary precedence; the independent executable counterpart
is `flick-model/src/modules.rs`. The core theorems still do not establish
source-level module soundness or correctness of the Rust lowering. The reference
model checks dictionary records and executes the lowered module examples;
source typing remains a compiler obligation.

## Building

```sh
cd formal
lake build --wfail      # or: nix shell nixpkgs#lean4 -c lake build --wfail
```

`--wfail` makes a `sorry` (reported as a warning) fail the build. CI runs the same build
in the `lean` job (`leanprover/lean-action` with `build-args: --wfail`).

`Formal/Elab/PreludeSchemes.lean` (the language package's schemes) and
`Formal/Elab/StdSchemes.lean` (`std`'s) are generated from the checker, with their
elision in `Formal/Live/ElideSchemes.lean` and `Formal/Live/ElideStdSchemes.lean`:
`just formal-schemes` rewrites them, and the golden tests of `cargo test -p flick-model`
(`flick-model/src/translate/lean/`) fail when one is stale.

The second library, `FormalCert`, holds certificates: theorems that the programs of the
model's generator type in this core, with the rules and tactics they need
([certificates](../docs/formal/certificates.md)). `just formal-certs` regenerates its
signature and golden certificates.

## What is proved

- **Unified pure/empty-row effects and `Alloc ⊆ State ⊆ IO`**
  (`Formal/UnifiedEffects.lean`,
  `Formal/UnifiedEffects/{Rows,Calculus,Lemmas,Inversions,Context,Preservation,Progress,Soundness,Witnesses}.lean`,
  [`core.md`](../docs/formal/core.md#6-unified-pure-and-empty-row-stages-2275--ergo-05)).
  Mechanizes the `#2275` (`ERGO-05`) contract where pure and empty-row arrows
  are definitionally identical (`Stage.rt_empty_eq_pure`,
  `arrow_empty_eq_pure`), `Stage.use` commutes unconditionally with row
  substitution (`Stage.use_subst`), and ambient impurity is tracked explicitly
  in `ServiceRow` via the sealed hierarchy `Alloc ⊆ State ⊆ IO`
  (`alloc_sub_state`, `state_sub_io`, `alloc_sub_io`, `norm_alloc_state`,
  `norm_state_io`, `norm_alloc_io`). Proves `T1_progress`, `T1_preservation`,
  and `T1_soundness` (multi-step type and store safety under `RootsOk` and
  `RootsCovered`); `T2a_purity` (every term at `Stage.pure = Stage.rt none none`
  takes only `.pure` steps, never mutates the store, and never raises or hits
  lazy cycles, even with pure `await`/`try`/`provide`); `T2b_rows`,
  `no_state_in_alloc`, and `no_io_in_state` (row and hierarchy isolation);
  `T3_value_restriction` and `T3_store_safety` (`Ref.make`/`lazy` require
  `Alloc` and cannot generalize in `letGen`); and the contract witnesses
  `poly_apply_pure_and_effectful` (polymorphic `apply` instantiated at both
  `Stage.pure` and `{State; E}`), `pure_provide_and_try`,
  `layer_succeed_no_io_leak` (`Layer.succeed` with `ri ⊆ IO` cannot leak `IO`
  into pure or `{State}` stages), and `local_state_passes_unified` (unified
  `mut s` and `passes r` algebra without an opaque `runtime` atom). Pinned in
  `Formal/Axioms/UnifiedEffects.lean` (imported from `Formal/Axioms.lean`)
  under standard Lean axioms only (zero `sorry`). Legacy `Formal/Rows.lean`
  remains intact until `#2279` (`ERGO-06`) switches the compiler and stdlib;
  these proofs cover the calculus, not the Rust compiler or runtimes.

- **Local state** (`Formal/LocalState.lean`). `mem_discharge` characterizes
  exactly which effects survive a block. `export_safe` characterizes a
  footprint check for handles inside aggregates, closure environments and
  polymorphic values. `counter_fresh` shows that two increments return the
  initial value plus two and preserve every older cell. With typed errors,
  `discharge_handle_comm` shows that catching inside or around a block
  agrees, `mem_discharge_error` and `runtime_survives_discharge` that errors
  and `->{}` steps outlive it, `local_block_pure` that a block of a pure
  function whose errors are all handled leaves nothing, and
  `error_exit_safe` that an escaping error passes the export test.
  `passes_local` shows that a function passing its row through, instantiated
  with local state alone, runs only local steps and raises, and
  `own_step_survives` that a step of its own stays whatever the row becomes.
  For callback loans, `nested_loan_local` and `nested_loans_close` show that
  an exclusive loan nested in another's callback is a local step there and
  that a closed nest leaves nothing; `shared_loan_local`,
  `shared_loan_reads_only` and `shared_loan_alone_pure` that a shared loan's
  callback only reads the views around it; and `field_loan_freezes_view` and
  `field_loan_local` that a loan of a view's field never steps the view's
  region and is a local step of the enclosing callback.
  Local arrays (`Formal/LocalArray.lean`): `set_outside` and `first_invalid`
  show that an index outside the array fails and leaves it as it was,
  `get_set_same` and `get_set_other` that a write changes its own slot alone,
  `make_shares` why elements are unrestricted, and `summed_fresh` and
  `summed_independent` that each call writes an array of its own. See [the boundary conditions](../docs/formal/regions.md#local-state).

- **Source ownership, loans, and handoff** (`Formal/Ownership.lean`,
  [`ownership.md`](../docs/formal/ownership.md)). Models source-level
  `Dup`/`Discard` permissions, `Once` cardinality, bounded synchronous loans,
  and atomic resource-authority handoff separately from Phase M RC tokens.
  `Step.preserves_wellFormed` and `Steps.preserves_wellFormed` preserve
  exclusive-loan mutual exclusion and caller-only loans; `no_double_move_non_dup`
  and `once_callable_blocks_reusable` enforce non-duplication and one-shot
  capture cardinality; `obligation_accounting_scope_exit` and
  `unconsumed_linear_fails_exit` enforce scope-exit obligation discharge for
  linear values; `loan_blocks_move_and_discharge`,
  `exclusive_loan_blocks_nested_borrow`,
  `shared_loan_allows_nested_shared_blocks_exclusive`,
  `field_loan_freezes_binding`,
  `shared_field_loan_keeps_binding_readable`, and
  `loan_confined_excludes_handle` enforce bounded loan confinement;
  `channel_handoff_atomic_no_competing_cleanup` and
  `errdefer_blocks_competing_defer` establish atomic transfer and absence of
  competing cleanup authorities. Pinned in `Formal/Axioms.lean` under `propext`
  only (zero `sorry`); compiler, FFI, and runtime correspondences remain
  outside these proofs.

- **Sealed storage capabilities** (`Formal/Capabilities.lean`,
  `Formal/CapabilitiesSound.lean`,
  [`capabilities.md`](../docs/formal/capabilities.md)). Models how the
  checker derives `Send`, `Share` and `DeepImmutable` from fields,
  constructor payloads and the arguments of named types, with recursive
  types assumed while they unfold and opaque types read through the contracts
  their modules publish. `sound` and `closed_sound` show that a derived class
  holds of every value of the type, read as a property of what the value
  reaches, whenever every contract was derived from its representation;
  `Shareable.sendable`, `Frozen.sendable` and `Frozen.shareable_of_dup` give
  the implications used for givens; `forged_contract_unsound` shows that a
  contract the module did not derive breaks soundness. Pinned in
  `Formal/Axioms.lean` (zero `sorry`); the checker correspondence remains
  outside these proofs. Code under `^{}` (`closed`) holds `Send` and `Share`
  when what it captures does and is never `DeepImmutable`
  (`Frozen.not_code`), as in the checker and `flick-model` (`Ty::Closed`);
  any other function or computation holds no class. The core calculus has
  the owner element of capture rows (#1280) as the atom `Atom.o`: a cell
  reaches it, `Ref.set ℓ` holds it in its qualifier, data that holds a cell
  shows it in a capture-row argument, and no substitution moves it.
  **Gap:** nothing yet shows that code under `^{}` captures no storage only
  its owner may use. A follow-up adds a premise on `lam`, `fix` and `task`
  that code capturing such storage holds `o` in its qualifier, the E1 and B'
  readings of qualifiers, and the theorem that a value whose type does not
  reach `o` holds no cell.

- **Record field visitors** (`Formal/RecordFields.lean`). Looking up a field
  after mapping its type gives the mapped lookup. Given one dictionary for
  each selected field's type, `visit_exact` pairs it with the projected value
  and label in the supplied order. `visit_congr` preserves the result under
  field-equivalent storage orders. Compiler tests cover evidence synthesis,
  open tails and the choice of canonical UTF-16 label order.

- **Type-level numbers and symbols** (`Formal/TypeLiterals.lean`).
  `uncons_cons` and `cons_of_uncons` make `Symbol.Uncons` and `Symbol.Cons`
  undo each other, and `rebuild_id` takes a symbol apart and back whole.
  `exact` keeps a number within 128 bits and gives nothing past them, the
  resource limit. `natSub_below` leaves `Nat` subtraction below `0`
  undefined. `divRem_law` makes `/` and `%` Euclidean, with a remainder
  from `0` up to the divisor's magnitude, and `divRem_zero` leaves a zero
  divisor undefined. The checker and the reference model test the same
  laws on their own; these theorems do not prove either of them.

- **Higher-order index reduction and checked conversion**
  (`Formal/TypeIndex.lean`, `Formal/TypeIndex/{Syntax,Positivity,Kinding,Reduce,Cert,Examples,Replicate}.lean`,
  [`type-level.md`](../docs/formal/type-level.md)): mechanizes the higher-order
  static index calculus admitted by `type let` without modifying `Formal/TyBase.lean`
  or `Formal/Rules.lean`. `Syntax.lean` proves parallel substitution composition
  (`Term.subst_comp`), α-equivalence as binder-erased syntactic equality
  (`eraseNames_alpha_eq`), and substitution stability of ordered apartness
  (`apart_subst_stable`). `Positivity.lean` proves `Symbol.Uncons` measure decrease
  (`symbolUncons_length_lt` via `Flick.TypeLiterals.uncons`), soundness of strict
  positivity checking on `kind` groups (`checkKindDecls_sound`, rejecting direct
  `bad_roll_rejected` and indirect `contra_bad_rejected`), and soundness of
  structural-descent recursion admission including local `let` aliases
  (`admitsRec_sound`). `Kinding.lean` and `Reduce.lean` prove matchability
  subkinding (`arrow_sub_fun`, `not_fun_sub_arrow_type`, `subkind_iff`),
  substitution and α-invariant kinding (`HasKind.subst`, `AlphaEquiv.preserves_kind`),
  small-step kind preservation (`Step.preserves_kind`), call-by-need NbE and
  neutral quotation into declarative conversion (`quoteNeutral_isNeutral`,
  `evalTraced_quote_conv`, `normTraced_conv`), and fuel/α-determinism
  (`normTraced_fuel_det`, `normTraced_alpha_det`). `Cert.lean` proves soundness
  of independent conversion certificate replay (`checkConv_sound`), keeping
  domain errors, budget exhaustion, invalid digests/traces, disproved closed
  data and waiting neutrals distinct from `.proved`. `Examples.lean` and
  `Replicate.lean` prove closed `Map Not [Yes, No] = [No, Yes]` (`map_not_yes_no`)
  and `Add 1 2 = 3` (`add_one_two_eq_three`) by `rfl`, blocked `Map Id xs`
  (`map_id_blocked`), inductive `Map Id xs = xs` (`map_id_law_conv`,
  `map_id_law_eval`) and `Add n 0 = n` (`add_zero_right_conv`), counterexamples
  for noninjective inversion (`noninjective_app_counterexample`), unselected
  versus selected domain errors (`unselected_record_obligation_lazy`,
  `domain_stop_not_reflexive`), and forged witnesses (`forged_witness_digest_rejected`,
  `forged_witness_step_rejected`), and type `replicate : ∀ n a. SNat n ->P a ->P
  Vec n a` in `Flick.Typ` (`replicateBody_typed`, `replicate_typed`,
  `replicateRoots_typed`) with canonical `Nat` conversion onto `Vec`
  (`vec_conv_of_cert`, `replicate_three_add_one_two_typed`). Pinned in
  `Formal/Axioms/TypeIndex.lean` (`Formal/Axioms.lean`) under standard Lean
  axioms only; covers closed `Row.{Labels,HasKey,Lookup,MapTypes}` and exact
  `TypeLiterals`, excludes runtime value binders, $\Pi$, $\Sigma$ and dependent
  erasure, and does not prove `flick-core`, interface loading or backends.

- **Explicit induction over a static index, an experiment**
  (`Formal/TypeIndex/Induction/{Scoped,SubstStep,Rule,Sound}.lean`,
  [`index-induction.md`](../docs/formal/index-induction.md)): `Conv.subst` carries
  conversion of open terms to every instance, `checkProof` checks a proof tree
  with induction on a natural or a list, and `replay_sound` proves that replayed
  evidence holds at every value of its parameters. `FormalCert/Gen/Induction.lean`
  replays the evidence the compiler's tests export, and
  `FormalCert/Induction.lean` reads it as `Add n 0 = n`, the equal lengths of a
  `Vec`, `Down n = 0`, `Map Id xs = xs` and `Add n m = Add m n`. No checker of
  programs uses the rule.

- **Record spread** (`Formal/RecordSpread.lean`): finite field-map overlay
  selects the right input at every overlapping label, preserves field-map
  equivalence and unique labels, and associates by lookup. Its pointwise
  relation theorem preserves each winning field's type; `overlay_record_typ`
  constructs a well-typed closed core record from the merged fields, allowing
  field types to change. `elabOverwritten_result` proves that source-order
  staging evaluates an overwritten field before its replacement and returns
  the replacement without changing the store. These theorems concern finite
  closed records and the staging calculus; they do not prove the compiler's
  open-row constraint inference or its Rust/runtime implementation.

- **Ownership tokens, phase M** (`Formal/Memory.lean`): exact
  `dup`/`drop` balance for arbitrary consuming-use counts and continuation
  liveness, and partial execution of the generated local token plan (every
  prefix succeeds). `Formal/MemoryPass.lean` independently checks the
  ownership projection of annotated ANF. From a function's fresh parameter
  bindings, acceptance proves that every selected branch path and event
  prefix succeeds and leaves no local tokens after transferring the return
  token; evidence operands retain their multiplicity. It does not prove
  that the Rust insertion pass produces accepted output. Its projected
  source-binding checker and cached backward analysis additionally prove
  that every computed live-in local is defined in accepted source ANF.
  `Formal/MemoryInsert.lean` proves whole-function balance of the executable
  cached insertion projection before validation: source acceptance and
  computed liveness/ownership availability entail token-valid output.
  Its pending-aware induction derives successor inventories rather than
  assuming them. The function-entry corollary requires unique parameters;
  sibling branches may reuse fresh local names. Selected-path and prefix
  corollaries cover arbitrary finite width and repeated/evidence operands.
  Pending-reuse lemmas establish local-name distinctness, not heap-object
  nonaliasing or dynamic reuse eligibility.
  `Formal/MemoryReuse.lean` formalizes the M3 frame-limited FBIP reuse pass
  (`DropReuse`, `Reuse`, `ReuseRecord`, and `Update`) and the dynamic
  uniqueness/alias and cycle-boundary invariants: replacing a dead `Drop x`
  with `r = DropReuse x` paired via `pairReuse` across sequential instructions
  and branches preserves independent token validation and prefix safety
  (`pairReuse_preserves_checkTokens`, `dropToReuse_preserves_checkTokens`,
  `dropToReuse_prefix_safe`); on the idealized counted heap, unique `DropReuse`
  releases old children immediately and leaves a 0-child `reuseToken`
  (`dropReuseHeap_unique_tagged`), shared `DropReuse` / fallback `Reuse` /
  shared `Update` preserve every external alias bit-for-bit
  (`dropReuseHeap_shared_preserves_aliases`, `reuseTaggedHeap_null_preserves_aliases`,
  `updateRecordHeap_shared_preserves_aliases`), unique compatible `Reuse`
  reuses storage in place with zero allocation (`reuseTaggedHeap_unique_in_place`),
  dropping an unused `reuseToken` releases the exact slot cleanly
  (`drop_unused_reuseToken_clean`), and `cycle_break_vs_teardown` pins prompt
  old-payload release on `Ref` overwrite versus detach-all teardown retention.
  `Formal/MemoryAggregate.lean` (`MemoryAggregate/Heap.lean`,
  `MemoryAggregate/RepCheck.lean`, `MemoryAggregate/RepInsert.lean`,
  `MemoryAggregate/Pass.lean`, `MemoryAggregate/RepReuse.lean`) formalizes
  target-independent unboxed aggregates (`ValueRep`, `CellLayout`, nested
  aggregate value trees, and `boxedTokens`):
  `dupValue_adds_boxedTokens` / `dupValue_immediate_noop` and
  `dropValue_subtracts_boxedTokens` / `dropValue_immediate_noop` prove that
  aggregate `dup`/`drop` add/subtract `boxedTokens` and are exact no-ops on
  immediate aggregates; `projectAgg_retains_field`,
  `projectAgg_survives_parent_drop`, and
  `projectPath_retains_and_survives_parent_drop` prove single-step and
  arbitrarily deep inline field projection retain descendant tokens and survive
  dropping the parent aggregate; `boxAggregate_conserves_tokens`,
  `boxAggregate_then_drop_releases_descendants`,
  `boxAggregate_then_unboxConsume_unique_identity`,
  `unboxBorrow_retains_without_releasing`, `unboxConsume_unique_transfers`, and
  `unboxConsume_shared_retains_preserves_aliases` prove fallback-cell token
  conservation, direct-drop descendant release, unique round-trip identity, and
  shared alias preservation; `reuseTypedCell_incompatible_layout_fallback`,
  `reuseTypedCell_compatible_in_place`,
  `reuseTypedCellVal_live_tagged_compatible_in_place`,
  `dropReuseVal_rejects_aggregate`, and `reuseTypedCellVal_rejects_aggregate`
  prove `CellLayout`-checked Stage 1 and Stage 2 typed-cell reuse and dynamic
  aggregate reuse rejection;
  `checkRepTokens_rejects_{explicit_agg_reuse,tracked_agg_reuse,agg_dropReuse}`,
  `checkRepTokens_{sound,prefix_safe}`, and
  `annotateRep_{balanced,prefix_safe,function_balanced}` prove
  representation-aware validation and whole-block/whole-function (`parameters.Nodup`)
  insertion; and `repPairReuse_preserves_checkRepTokens`,
  `repDropToReuse_preserves_checkRepTokens`, and `repDropToReuse_prefix_safe`
  prove Stage 2 `#744`-aware `DropReuse` + `repPairReuse` (never rewriting
  `.construct .aggregate`) preserve token balance and prefix safety.
  `Formal/MemorySoundness.lean` (`MemorySoundness/{Sem,HeapInv,Exec,Unwind}.lean`)
  completes M4 (`#463`) by connecting operational counted execution over
  `AggHeap` (including recursive rank-bounded `dropValFuel`, unboxed aggregates,
  nested inline `projectPath`, `BoxAggregate`/`Unbox*`, `DropReuse`, and Stage 1
  & Stage 2 `CellLayout`-checked `Reuse`) to pure erased source evaluation
  (`evalSource`) and global reference-count conservation (`HeapBalanced`):
  `evalMemPrefix_sound` and `evalMem_preserves_balance_and_denote` prove normal
  execution computes the exact `evalSource` denotation with zero leaked frame
  locals and untouched external aliases (`DenotesList`);
  `pipeline_source_equiv_and_balanced` composes Stage 2 representation-aware
  FBIP reuse with counted execution and source equivalence;
  `unwind_frame_and_scope_balanced` and `close_owner_with_late_arenas_balanced`
  connect arbitrary abnormal-exit prefixes (`ExitKind = failure | cancelled | success`)
  to frame-local draining (`unwindFrame`, covering live `reuseToken`, nested
  aggregates, and `boxedAgg` cells) and M2 LIFO `MemoryScopes.closeLifecycle`;
  and `zero_roots_empty_heap` / `teardown_zero_live_objects` prove root
  `MemoryArena.close` drains all live objects (including cyclic `Ref` handles)
  to an empty heap (`∀ id, h id = none`).
  `Formal/MemoryArena.lean` additionally proves exact
  per-object owner/slot inventories for root-cell allocation, strong reads,
  replacement and detach-all close, including aliases and independent
  machine roots. For selective collection, `collect_preserves_lookup` proves
  that every cell reachable from external support keeps its original lookup
  and slot, including along cyclic paths. It assumes the supplied graph covers
  the paths in question, subtracting arena owners and internal edges leaves
  at least the external support, and marks include every positive residual
  and are closed under outgoing edges. `collect_balance` proves that surviving
  cells and the detached batch together preserve each object's multiplicity
  for any marks. These results do not verify the Rust graph traversal,
  completeness of reclamation, collection frequency or a memory bound.
  `Formal/MemoryScopes.lean` covers multi-slot storage with
  one private owner per arena, allocation/read, selected-owner close
  preserving arbitrary other owners and external roots, and the M2 multi-phase
  owner close lifecycle (`open_` -> `closing` -> `finalizing` -> `closed`):
  children finish before LIFO finalizers run, late arena allocations during
  finalization are accounted for and retired together with initial arenas
  exactly once after all finalizers (`closeLifecycle_lifo_order`,
  `closeLifecycle_selected`), re-closing a closed owner is idempotent
  (`closeLifecycle_idempotent`), and closed owners/arenas reject admission
  (`closed_rejects_make/alloc/get`) across success, failure, and cancellation
  outcomes. `Formal/MemoryMachine.lean` (`MemoryMachine/{Syntax,State,Unwind,
  UnwindProofs,StepBase,StepIntrinsics,StepOpsData,StepOps,Step,HostLease,
  Progress,Properties,Trace}.lean`) mechanizes the full operational semantics of
  `flick_ir::memory` (`#979`): all 50 `Operation` variants, `Dup`/`Drop`,
  `Return`/`Branch`, `Intrinsic` classes, one-shot `tail`/`abort`/`control`
  effect handlers (with `ResumeTwice` defect and discontinuation),
  `raise`/`try`/unwind, C0–C6 owner/arena close, cooperative task/fiber
  scheduling, and an explicit `HostOracle` relation. It proves single- and
  multi-step determinism given a deterministic host oracle (`step_deterministic`,
  `multiStep_deterministic`), progress/no-stuck for `Validated` programs outside
  defined errors/defects/faults (`progress_validated`), exactly-once LIFO
  finalization strictly before arena retirement across all four exit paths
  (`closeOwner_c0_c6_lifo`, `finalization_lifo_exact_once_all_exits`),
  clearing marked buffer slots on owner close (`ArenaBlock.reclaim_zeroed`),
  keeping a pool slot a host operation works with from being leased until that
  operation ends, once (`ArenaBlock.acquire_not_in_flight`,
  `ArenaBlock.ended_forever`, `retire_block`),
  one-shot continuation defect/discontinuation (`control_resume_twice_defects`,
  `control_discontinue_triggers_discard`), exhaustive op/instruction rule
  coverage (`every_memOp_has_rule`, `every_instr_has_rule`, cross-checked in
  Rust by `vm/flick-vm/tests/lean_rules_coverage.rs`), sound trace replay
  (`checkMachineTrace_sound`), and zero-axiom rejection of corrupted traces
  (`corrupted_*_rejected`); `just model-certs` checks emitted Tier 0 traces
  across all 50 `memory_source.rs` corpus cases, LIFO/unwind cases, generated
  programs, and corrupted negative traces in Lean. `Formal/Bytecode.lean`
  (`Bytecode/{Syntax,Step,Translate,Run}.lean`) models `flick-vm`'s tier 1
  register bytecode on that machine: its instruction set with the eleven fused
  instructions, a bytecode frame as a memory machine frame with a function
  and program counter whose locals are keyed by slot, and a step relation in
  which only the running frame differs (`stepCode`); `Bytecode.translate` is
  the base, unfused translation of `vm/flick-vm/src/engine/prepare.rs`, and `Run`
  records a run's host-call trace. `just model-certs` checks by `decide` that
  `translate` recomputes the bytecode Rust emits without fusion for every
  corpus case and a batch of generated programs, and rejects a certificate
  with one instruction changed. Building this model aligned the memory
  machine with both VM tiers: a resumed continuation returns to the
  resumer's binding, `LoopExit` and `?` on `None` leave every frame up to
  their loop or function boundary, and a scope closed while discarding resumes
  that discard. `Bytecode/Sim/*.lean` proves the translation correct
  (`translate_correct`): when `translate` succeeds, a program started by
  calling a function runs on the memory machine and on its bytecode with the
  same host-call traces and halts with the same outcome. The proof is a
  lock-step simulation (`step_rel`): one memory step and one bytecode step take
  related states to related states, where the relation (`StateRel`) equates
  everything but frames, continuations and fibers, and relates each frame to a
  bytecode frame at the translation of the rest of its block with every local
  in the slot the translation chose. `stepOp_rel` covers each of the 50 memory
  operations, and `run_forward`/`run_backward` carry the simulation over runs
  in both directions. Fused instructions are modelled but not covered by the
  theorem; the theorem is about the model of `prepare` that the certificates
  check, not about `prepare` itself. `Bytecode/Contract.lean` joins it with
  the contracts of `Formal/Contract` for functions of `Bool`
  (`contract_reaches_bytecode`), and `FormalCert/Gate.lean` carries one function of
  a source file down to its emitted bytecode
  (`docs/formal/contract-to-bytecode.md`). `Bytecode/Opt/*.lean` (`#981` + `#1819` + `#1855` + `#1858` + `#1849` + `#2111` + `#2112` + `#2250`)
  models the fourteen bytecode preparation optimization passes (`poolClosedDicts`,
  `specializeClosures`, `inlineShortApplies`, `optimizeOwnedProj`,
  `optimizeScalarHandlers`, `optimizeTryUnitArm`, `optimizeDirectCalls`,
  `optimizeScalarizeCalls`, `optimizeJoinCalls`, `optimizeListGet`, `optimizeCompareOrd`, `optimizeCharCodeAt`, `optimizeSeqNext`, and `optimizeSwitchTag`, chained in `optimizeAll`) over fuel-erased
  bidirectional trace-and-outcome simulation (`PassSim`), proving each pass
  sound (`poolClosedDicts_sim`, `specializeClosures_sim`, `shortApply_sim`,
  `ownedProjection_sim`, `scalarHandlers_sim`, `tryUnitArm_sim`,
  `directCall_sim`, `scalarizeCall_sim`, `joinCalls_sim`, `listGet_sim`, `compareOrd_sim`, `charCodeAt_sim`, `seqNext_sim`, `switchTag_sim`, and `optimizeAll_sim`) and composing
  end to end with `translate_correct` (`PassSim.compose_translate`,
  `directCall_translate_correct`, `scalarizeCall_translate_correct`,
  `joinCalls_translate_correct`, `listGet_translate_correct`, `compareOrd_translate_correct`, `charCodeAt_translate_correct`, `seqNext_translate_correct`, `switchTag_translate_correct`, and `optimizeAll_translate_correct`). `Formal/FlatHeap.lean`
  (`FlatHeap/{Layout,Sim}.lean`, `#1820`) models the Engine's 8-byte NaN-boxed
  `FlatVal` representation and `FlatHeap` compact inline headers/slots with
  interned `TagId`/`FieldId`/`ShapeId` tables, proving encoding tag injectivity
  (`FlatVal.taggedWord_tag_inj`), zero string allocations on hot construct/match/
  field operations (`flat{Construct,Match,Field,FieldSlot}_zero_string_allocs`),
  and simulation/bytecode refinement against Reference `MemoryMachine.Heap`
  (`flatBytecode_step_refines`, `flatBytecode_run_refines`).
  `Formal/FlatHeap/FlatList*.lean` add lists that keep the fields of their items
  side by side in one block. Building one, reading, lending, taking and putting
  an item, appending, and turning one into an ordinary list with an object for
  each item give the list or item the ordinary layout would, change nothing for
  the owners of other values, and keep the count of every object equal to the
  number of pointers to it (`{makeList,readItem,lendItem,takeItem,putItem,append,boxItems}_ok`);
  `FlatListRef.lean` states the same in terms of the lists of the Reference
  (`means_of_flatSim`, `{makeList,readItem,lendItem,takeItem,putItem,mapItem,append,boxItems}_means`),
  and `ItemWords.lean` has the facts about the words alone. `Formal/Axioms.lean`
  (and `Formal/Axioms/{Memory,FlatLists}.lean`) pins
  all main `MemoryPass`, `MemoryInsert`, `MemoryReuse`, `MemoryAggregate`,
  `MemoryArena`, `MemoryScopes`, `MemorySoundness`, `MemoryMachine`,
  `FlatHeap`, and `Bytecode` theorems using `#guard_msgs` (standard Lean axioms
  `propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`).
  **Implementation-proof boundary:** these are abstract model theorems; they do
  NOT certify the Rust compiler (`flick-core`), the Rust VM (`flick-vm`, all
  three tiers), or the JS/Effect-TS/Go/future native runtimes, nor
  machine-counter overflow, handle freshness/provenance checks, counted
  heap-graph acyclicity by construction, multi-frame continuations/fiber
  interleavings, host-bridge wire marshalling, target-specific physical ABI
  layout, or physical OS memory reclamation. See the
  [memory contract](../docs/formal/memory.md) (§6) and
  [VM tiers, live sessions, and images](../docs/formal/sessions.md) for the
  complete theorem-to-scope table, tier matrix, assumption list, and executable
  counterexample regressions.
- **The module boundary** (`Formal/Modules.lean`): separate named application
  sites have separate nominal result types, repeated imports preserve identity,
  manifest class/service requirements match exactly, abstract identities cannot
  cross `Module Sig`, and packed witness introduction follows the scoped
  elimination equations. These are model properties, not a compiler soundness
  theorem. `Formal/HigherModules.lean` proves reflexive/transitive higher-order
  shape matching, invariant atomic groups, captured closure evaluation,
  public-member projection and explicit/local/global dictionary precedence;
  see the [module boundary model](../docs/formal/modules.md).
- **One model in two representations** (`Formal/Representation.lean`, `Formal/Representation/`,
  [`cubical.md`](../docs/formal/cubical.md)): the control of the experiments in Cubical Agda.
  `Preserves.holds` moves each law of what can be seen from one protocol to another along a map
  that keeps the operations and reaches every state; `Preserves.holds_of_runs` needs no such reach
  and speaks of the states of a run. `Upload.lean` applies them to 25 states with names and with
  numbers, and refutes six wrong tables; `Bags.lean` has bags as a relation, as a quotient and as
  counts. `Chart.lean` relates a chart with a queue to its flat table on the theory of
  `Formal/Simulation.lean`: the same runs between two turns, progress by a weight of the raised
  events, and weak fairness of the table only from strong fairness of the chart; `Editor.lean` is
  an example with its wrong tables and a chart that raises for ever. These are theorems about the
  models, not about the compiler.
- **Hot swap and typed migrations** (`Formal/HotSwap.lean`, [`hot-swap.md`](../docs/formal/hot-swap.md), [`sessions.md`](../docs/formal/sessions.md#3-live-hot-swap-and-typed-state-cell-migrations)):
  models a live session with global cells, compatible swaps (`SchemeSubsumes`:
  generalizing schemes accepted, narrowing schemes, widening effect rows, and
  narrowing contravariant capture/region qualifiers rejected; witnessed by
  `subsumes_generalize_mono`, `not_subsumes_narrow_poly`,
  `not_subsumes_widen_effect`, and `not_subsumes_narrow_param_cap`), two-version
  dispatch (`swap_old_frame_and_new_call`), and atomic pure `Old -> New`
  state-cell migrations (`MigrateStep`, `CellMigrationOk`). Proves preservation
  of configuration typing under compatible swaps (`swap_preserves_cfgTy`,
  `SessionOk.swap`), preservation under well-typed migrations extending the
  store typing with both old and new versions plus atomicity on failure or
  divergence (`migration_preserves_cfgTy`, `migration_rollback_atomic`,
  `migration_in_place_preserves_cfgTy`, `SessionOk.migrate`), and that progress
  is unaffected with old frames remaining well typed against the extended store
  typing (`old_frame_well_typed_under_extended_store`,
  `hotSwap_progress_unaffected`). All theorems are pinned in
  `Formal/Axioms.lean` with `#guard_msgs` (standard Lean axioms only; zero
  `sorry`). Separate from the Rust VM implementation (checked differentially;
  see [`sessions.md`](../docs/formal/sessions.md#3-live-hot-swap-and-typed-state-cell-migrations))
  and does not cover migrations outside declared state cells or differential
  `.fvm` image save/load ([`sessions.md`](../docs/formal/sessions.md#4-module-and-session-images-fvm--flkm)).
- **The core** (`Formal/`, the top-level modules), with rows of services and errors that
  take variables, generalized and instantiated as variables of the other kinds, and arms on
  the constructors of a GADT typed under every unifier of what the constructor builds with
  the matched type, and handlers of declared effects whose operations are `tail`, `abort` or
  `control`, with `resume` at most once: type soundness `T1` (Progress and
  Preservation over every reachable configuration), `T2a` (a pure computation makes only
  pure steps) and `T2b` (a runtime computation reaches the root only for the effects and raises
  only the errors of its row, both by name: the name of the raised error type is in the row at
  some argument and what the value reaches is in it too, as renaming out the regions not yet
  created may change an argument), `lemma_3_1` and `T3` (generalization and the store typing),
  `lemma_6` (the types of old cells), `T4'` (T4′, below) and `T1_regions` (`T1` with
  `op_H`, without the blocked outcome of a step that needs a region that is not live, which
  `T4'` rules out).
- **Lazy cells** (`Formal/Lazy.lean`, [`lazy.md`](../docs/formal/lazy.md) §3): `Lazy ρ ε τ`
  (`Ty.lazy`), `lazy e`, `force e` and the run-time frame `settle ℓ e` are part of the core
  above, so `T1`, `T2a`, `T2b`, `T3`, `T4'` and `T1_regions` cover them. `Lazy.L1`: on any
  path the starts and the resets of a cell alternate, so between two resets the initializer
  starts at most once (`Lazy.L1_once`, `StartsN`, `Starts`, `Resets`); a reset is a signal that
  leaves the frame of the running cell (`Step.pending`). `Lazy.L2`: on any
  path from a typed configuration a settled cell keeps its outcome, and a later force of it
  steps to the term of that outcome without changing the store (`Step.done_stays`,
  `Step.force_done`).
- **The logic of `T.prove` and proven loop reads** (`Formal/Refine.lean`, `Formal/Refine/Numbers.lean`, `Formal/Refine/Bounds.lean`, `Formal/Refine/Order.lean`, `Formal/Refine/Store.lean`, `Formal/Refine/Arith.lean`, `Formal/Refine/LoopBounds.lean`, [`refinements.md`](../docs/formal/refinements.md)
  §4–§5, §10): formulas run left to right with three-valued evaluation (`eval`: true, false, or a
  call that never returns). `sound`: in a world where every fact ran to its result, what
  `holds` decides from the learned knowledge (`assume`, `learn`, any budget) is what the
  formula gives there, for any theory of atoms sound in that world. `numbers_sound`: atoms
  with their results together with an interval per compared subject (`Num.learn_sound`,
  `Num.decide_sound`) are such a theory, over any total preorder with a NaN point every
  ordered comparison finds false; `intNum` and `Interval.int_side` cover `Int`'s closed ends.
  `unobserved_or_true` and `or_true_decides_neither` pin definedness.
  `Store.lean` proves immutable snapshot stability across store updates (`snapshot_stable_across_update`)
  and that `break_`/`continue_` in an assignment RHS does not apply the write (`assignL_*_no_write`).
  `Arith.lean` proves difference transitivity, exactness of signed 32-bit `wrap`/`safeDiv` on
  representable inputs, overflow-safe midpoint and successor bounds (`safeMidpoint_bounds`,
  `safe_midpoint_at_int_max`), and the wrapping counterexample for `(low + high) / 2`
  (`wrapping_midpoint_counterexample`). `LoopBounds.lean` proves inductive header-invariant
  preservation over normal and matching `continue_` back-edges (`reachable_header_preserves`,
  `reachable_proven_read`), Binary Search read safety and absence of out-of-reach failures
  for arbitrary lists and comparison oracles (`binary_search_reads_proven`,
  `binary_search_never_out_of_reach`, under `(xs.length : Int) ≤ maxVal 32 true`), and
  counterexamples for non-strict guards (`non_strict_guard_counterexample`) and broken
  `continue` edges (`broken_continue_counterexample`). All theorems are pinned in
  `Formal/Axioms/Refine.lean` under standard Lean axioms only (zero `sorry`). Separate from
  the core: these theorems prove the abstract logic, fixed-width arithmetic, and loop
  invariant model — not the Rust checker (`flick-core`) or JS, Go, or VM runtimes.
- **Fixed-width numeric specification** (`Formal/FixedWidth.lean`, [`numeric-policy.md`](../docs/backends/numeric-policy.md)):
  models two's-complement wrapping (`wrap_inRange`, `wrap_id`, `wrap_mod_equiv`,
  `wrap_neg_add_cancel`), total `/` and `%` with zero-divisor returning `0` and signed
  `min / -1 = min`, `min % -1 = 0` (`safeDiv_inRange`, `safeDiv_min_neg_one`,
  `safeRem_min_neg_one`, `checkedDiv_sound`), shift count masking modulo bit-width
  (`maskShift_lt`, `maskShift_periodic`), checked/saturating/lossless widening conversions
  (`checkedConv_sound`, `saturatingConv_inRange`, `lossless_widening_*`, `lossless_wrap_eq`),
  and total preorder instances for fixed-width intervals (`fixedIntNum`) and `Ord` with
  `NaN` greatest (`ordNaNLast`, `ordNaNLast_greatest`). Pinned in `Formal/Axioms.lean`
  with zero `sorry` and no extra axioms. Separate from the core: it proves the numeric
  specification contract, not the Rust compiler or JS/Go runtime implementations.
  The policy's definitions (`wrap`, `safeDiv`, `safeRem`, `maskShift`) live in the
  module `Formal/NumericPolicy.lean`, which the Aeneas specification of
  `flick-scalar` imports, so the Rust verified there and this model state one policy
  ([`aeneas.md`](../docs/formal/aeneas.md)).
- **The logic of `proof`** (`Formal/Proofs/`, [`proofs.md`](../docs/formal/proofs.md)): λPT,
  the total calculus a statement is about, has rigid type variables, `unit`, products, sums,
  functions, finite lists with their recursor, `let`, `case` and the globals of an acyclic
  environment, with by-value big-step evaluation (`Typing.lean`). A data type that does not contain itself is a sum of products of
  its fields. The logical equality `R` relates functions that take related arguments to related
  results (funext), and is a partial equivalence (`Rel.lean`). `fundamental`: a typed term is
  related to itself under every instance of its type variables and every related
  substitutions, so every typed term terminates (`terminates`). Each reduction step, under
  binders too, is an equality (`Step.sound`, `Reduce.lean`), as erasing annotations is
  (`same_normal_form`, `Normal.lean`).
  `check_sound`: every statement the certificate checker accepts, with `refl` by erased
  normal forms, `symm`, `trans`, `cong`, `funext`, splits of a unit, a pair, a sum or a list,
  premises, lemmas and induction on a list, holds; a lemma's premises are facts of the
  statement with the same erased normal forms (`lemmaF`); `checkAll_sound` for a list checked
  in order (`CheckSound.lean`). Inside an induction the statement is a lemma (`ih`) at any
  values of its variables whose list is shorter: the rest a split of that list gave, or of
  such a rest. The proof is by strong induction on the length, for every value of the other
  variables at once (`Ind.Ok`).
  `bundle_sound` (`Bundles.lean`): a dictionary is a record, a chain of pairs whose fields are
  its methods and the dictionaries of its superclasses, and a method call projects its field.
  A law is a statement over its parameters and a variable for each method it names, which at a
  dictionary `d` is the projection of `d` along that method's path (`Law.atDict`). The checker
  reads the law at the fields instead: `head` follows `d` through a global, an application
  with its argument in place, a `let` and a projection, to the pair that builds it, as the
  compiler reads a named dictionary (`ir/lower/proofs/named.rs`) and a canonical instance's
  superclass. Each of those is a reduction step, so a law that `checkLaw` accepts at the
  fields, by a lemma whose premises are the law's facts, holds at the dictionary.
  `BundleExamples.lean` certifies `mk equality constant_hash` and an alias of it by `decide`,
  and refuses `mk equality identity` and a superclass whose equality never holds. A method
  whose type has variables of its own, as `map` of `Functor`, would need a record field over
  a scheme, which λPT's products do not have: its law is read at the instance's global as a
  call resolves it, and that reading stays in the translation. `Examples.lean` replays the identity law of `map` at `Option` by
  `decide`. `FormalCert/Gen/Proofs.lean`, which `just formal-proofs` writes from the compiler's
  kernel, replays all twelve laws of `packages/core/proofs/Laws/Option.fl` over the five
  definitions they unfold (`Flick.PT.Gen.Option.sound`); a test of `flick-core` fails when the
  proofs or the definitions change and the file is not written again, and a broken `map2`
  makes `decide` refute the replay. `FormalCert/Gen/Lists.lean` replays the inductive proofs of
  `tests/check/pass/proofs/lists.fl` over functions that call themselves at the rest of a list,
  each read as the recursor `rec_` (`Flick.PT.Gen.Lists.sound`). It proves the calculus and its checker, not the Rust kernel
  or the translation of Flick's terms into λPT.
- **The arithmetic certificates of contracts** (`Formal/Omega/`,
  [`proofs.md` §12](../docs/formal/proofs.md#12-the-contracts-of-puretotalv2)): the checker of
  `flick-core/src/logic/omega/mod.rs`, whole, over linear forms with `Int` coefficients
  (`Check.lean`). `check_sound` (`Sound.lean`): a certificate that `check` accepts, of positive
  combinations, divisions with the constant rounded down, fresh variables, splits and a
  negative constant, leaves its hypotheses no integer point. It has no premise but the
  acceptance. An operation that is checked in Rust gives `none` outside `i128`, and a fresh
  variable past `maxIndex`, the host's largest `usize`, is refused, so a limit yields no proof;
  `i128_ediv` covers the division Rust leaves unchecked. `Range.lean` relates the integers to
  the wrap of `Formal/NumericPolicy.lean`: with an accepted pair of certificates per operation
  (`range_sound`), every intermediate result of an expression of literals, names, `+`, `-` and
  negation is in range (`verify_sound`), and the program computes the value over the integers
  for every `Int` arguments its contract allows (`body_wrapped`). `never_accepted`: where an
  allowed argument takes an intermediate result out of range, no certificate is accepted, also
  for `x + 1 - 1`, whose last result is right at every `x` (`looks_right`).
  `FormalCert/Gen/Omega.lean`, which `just formal-proofs` writes from the compiler's search,
  prover and checkers, replays accepted and altered certificates with the answers the Rust
  checkers gave; a test of `flick-core` fails when it is stale. The search and its budget are
  not modeled, and it proves the model, not the Rust code.
- **The contracts of functions** (`Formal/Contract/`,
  [`proofs.md` §12](../docs/formal/proofs.md#12-the-contracts-of-puretotalv2)): the checker of
  `flick-core/src/logic/contract/verify/`, whole, over the terms the compiler extracts from the
  IR (`Term.lean`, `Check.lean`): `let`, functions, data and tuples with nested patterns,
  branches, dead paths, unfolded definitions, calls by contract, `require` and `ensure`.
  `Run.lean` gives the terms their values: the body wraps, a clause computes over the integers,
  and a third reading has a value only where each result is an `Int`. A function or a method
  that a clause names wraps as the program does; only the operators of `Int` are the clause's
  own arithmetic. `Meets` is what a contract promises. `checkFn_sound` (`Sound.lean`): a
  function with an accepted certificate meets its contract if the functions it calls meet
  theirs. `session_sound` (`Session.lean`): checked one after another in any order, each
  accepted function meets its contract with no premise left, since a call of a function that is
  not accepted yet is refused (`no_own_contract`). `vacuous_sound`: the answer `vacuous` means
  that no arguments satisfy the `require` clauses. `HoldsOf.wrapped` (`Ranged.lean`): where an
  `ensure` clause has a value in the third reading, it is true as the program computes it.
  `session_never` with `breaks_sound` (`Compute.lean`): a contract that one call breaks is never
  accepted. `FormalCert/Gen/Contract.lean`, which `just formal-proofs` writes from a project the
  compiler checks and lowers, replays accepted certificates, altered ones with the obligation
  each fails, a circle of two contracts, a class method with arithmetic in a clause, and the old
  certificates on changed sources; a test of `flick-core` fails when it is stale. Fuel stands
  for the budgets of steps and depth, and a value that does not have the type of the contract is
  refused where Rust relies on the type checker. The type checker, the lowering, the extraction
  and the match of the Rust code with the model are trusted.
- The conditions of a machine ([docs/formal/proofs.md](../docs/formal/proofs.md) §13):
  `Contract/Machine.lean` has the two contracts that `flick spec verify --backend proof` asks of
  a machine, one of its first state and one of a step. `reached_holds`: where both are met, each
  condition on a state is true of every state that the machine comes to, after any number of
  steps. `step_holds`: and each condition on a step of every input that it accepts there. Which
  values a name outside the condition has does not matter (`RunWith.agree`, `Contract/Scoped.lean`).
  `FormalCert/Gen/Machine.lean` replays an upload with a budget, and four changes of it that no
  certificate can prove. `FormalCert/Machine.lean` reads the result as laws of numbers (`budget`,
  `stays_done`). The reading of a machine from its source is trusted.
- **A program that follows a machine** (`Formal/Simulation.lean`,
  `Formal/Simulation/Upload.lean`,
  [`adapter-simulation.md`](../docs/formal/adapter-simulation.md)): steps that others see and
  steps that nobody sees. `Simulates.always`: what holds in every state of a machine holds of a
  program that follows it. `Simulates.leads_to` takes a promise over too, where each hidden step
  makes a number smaller and the program is as fair as the promise asks; `silent_simulates` is a
  program that follows every machine and shows nothing. `Upload.follows` is the uploader of
  `examples/traced-upload`, with any number of bytes and renames. `Upload/Faults.lean` has six
  that no relation makes follow (`no_relation`), and a retry that hides for ever. Both sides were
  written by hand from Flick code, and nothing here is about what a compiler makes of it.
- **Two revisions of a program** (`Formal/Revision/`,
  [`revision-comparison.md` §8](../docs/formal/revision-comparison.md#8-trust-boundary)): what a
  comparison may conclude, over the terms and programs of `Formal/Contract/`. `Run.alike`
  (`Same.lean`): programs whose definitions match pair by pair, up to the names they bind,
  compute the same, recursion included. `unchanged_sound` (`Decide.lean`) with
  `Unchanged.returns`, `Unchanged.allows` and `Unchanged.promises` (`Unchanged.lean`): a function
  that the search finds unchanged with all it reaches gives the same values under the same
  contract. `preserved` and `still_promised` (`Obligations.lean`): what the obligations of a
  pair give together, and what is left without equal bodies. `Run.kept` (`Context.lean`): a
  term that calls each changed function inside its old contract keeps its value. `Run.unfolded`
  and `Own.unfolded` (`Unfolded.lean`): a callee may be unfolded for the one obligation and known
  by its contract for the other. `Den.unique` (`Symbolic.lean`): the same symbolic result is the
  same value. `Examples.lean` has pairs that fail one obligation alone, found by evaluation, and
  `Bools.lean` compares two bodies at every `Bool`. The arithmetic of a clause is a parameter of
  these statements, so none depends on how a clause is read.
  `compared` (`Compared.lean`) starts from certificates and leaves no obligation to assume. The
  checker of `Formal/Contract/` accepts the contract of the function in each revision and three
  statements: that the new clauses allow what the old ones did, that they promise what the old
  ones did of any result, and that both bodies give the same value. Then at all arguments the old
  contract allows, the new one allows them, both bodies have one value, and it has what both
  contracts promise. Clauses are read over the integers, as in `flick prove`. The parts are
  `domain_of_statement` (`Contracts.lean`), `guarantee_of_statement` (`Guarantee.lean`) and
  `sameBody_of_statement` (`Body.lean`), with `domain_of_same` (`SameContract.lean`) for clauses
  that did not change. The model makes the statements as the compiler does: definitions put in
  place, types that are not shared named apart, each type parameter taken as `Int`, and the
  parameters and data types of the revision that the compiler takes them from (`Close.lean`,
  `Claim.lean`, `Statement.lean`). `RunWith.carry` (`Carry.lean`) shows that this keeps a run and
  `Image.same` (`Apart.lean`) that `Int`s are enough. A clause means the same with its definitions
  in place only where the checker admits it: `session_admitted` (`Formal/Contract/Strict.lean`)
  for a contract alone, `Admitted.decided` (`Premise.lean`) for a clause under those of the other
  revision. `BodyExamples.lean` and `ContractExamples.lean` have accepted and refused pairs, and
  two that show why the clauses have to be admitted. That the functions have one type, that names
  do not clash and that types not shared get names of their own are hypotheses (`Comparable`,
  `Separate`), which the compiler checks or brings about itself. `Pair.compared` (`Replayed.lean`)
  has no such hypothesis: it is about a pair as the compiler has it, for which `Pair.check`
  decides them (`Replay.lean`) and `Pair.accepts` runs the checker on the certificates that the
  compiler found. `Pair.asks_sound`: the seven questions of the model are then those that the
  compiler asked, up to the names that a term binds itself.
  `FormalCert/Gen/Revision.lean`, which `just formal-proofs` writes from five pairs that the
  compiler lowers and compares, has this of each, and refuses a statement with the sides swapped,
  one without a clause, and a certificate of another obligation; a test of `flick-core` fails when
  it is stale. Whether the old contract allows any arguments is asked apart, for of one that allows
  none `compared` says nothing (`says_nothing`, `Inhabited.lean`): `Inhabited.of_allowed` shows
  that it does from arguments that meet the clauses, as `FormalCert/Revision.lean` has them for the
  five pairs, and `not_inhabited_of_never` and `not_inhabited_of_vacuous` that it does not, from an
  accepted certificate. Nothing is said of the other witnesses. A term does not carry the types of
  its parts, which the compiler compares too. There is one body for each name: the clauses of
  `@native`, and which of them a target takes, are outside the model, and in the standard
  library the compiler compares them all, so more than the model and never less. Host files,
  modules with parameters, the shared standard library, that `canonical_body` forgets only
  names, places and what changes no value, as `@inline`, and the match of the Rust code with the
  model are trusted.
- **Early return from a Result function** (`Formal/Elab/Conversions.lean`).
  `typ_returnResult` types the two-arm core match after a pure error method
  has been selected, or with equal error types. `returnResult_ok` and
  `returnResult_err` show which arm a value enters by pure reduction.
  This covers the expression after elaboration. Selection of the dictionary
  and compilation of the lexical exit are outside this lemma.
- **T7, local mutation** (`Formal/LetMut.lean`): the straight-line block
  fragment with assignments, branches and scope translates to a typed core
  term. `T7_pure` derives purity from T2a; `T7_regions` derives safety by
  use from T4′. It does not claim the old holding-based region guarantee.
  `let lazy` (`Formal/LetMut/Lazy.lean`, `lazy.md` §4) is a `let` of the task
  of its initializer and a `var` of its state, `None`; an `await` is a `br` on
  the state whose other arm runs the task and `set`s the state to `Some o`:
  `MutOk.lzDecl`, `MutOk.lzAwait` and `MutOk.lzWrite` are derived rules, with
  `LzSig.typ_run` for the task, over the Prelude's `Option` and `Result`
  (`LzSig`, which the witness has), so T7 covers them.
- **Local control** (`Formal/LocalControl.lean`): completion carries state
  through normal return, break, continue and typed error. Assignment commits
  only a successful RHS, handlers see the current store, and finite iteration
  preserves an invariant preserved by its body (`iterate_preserves`). These
  are laws of the local control algebra, not compiler/backend equivalence.
- **Typing by use.** There is one judgment, `Typ` (`Rules.lean`): a region is needed alive
  only where it is used. The qualifier `C` of an arrow or an `Eff` is what a call or an
  await needs live, so the call runs at `Stage.use ψ C` (`Live/Mode.lean`) and a qualified
  body is checked at that stage; no rule bounds what a value holds by its type, and (Lam),
  (Fix), (Letrec), (Task) and (Drec) have no premise on it. Subtyping `LeLive` compares use
  stages, so it cannot erase a qualifier by hiding it in an argument or a result
  (`LeLive.arrow_use`, `LeLive.eff_use`). `op` needs `Scope s` (`Const.ty`), work an owner
  keeps needs every region atom of its row to outlive the owner (`Row.Outlives`), and
  `Scope.run`, `spawn` and `addFin` declare the qualifier of what they run in their row
  (`Const.ok`). A frame provides the atom of its own region to its hole
  (`Frame.provides`), so `resume` and the step that closes a handler's region
  (`hwithCatch`) use that region where it is live. `LiveRules.lean` checks holding without
  use, scope discharge, qualifier-preserving subtyping and owner bounds; `Live.lean` lists
  the four rules that close the proofs. That the roots name no run-time region is part of
  `RootTy` (`svcBelow`), since it cannot be read off a typing by use.
- **T4′** (`Formal/Live.lean`, `Formal/Live/`): `SafeUse`, T4.1 and T4.3, the safety typing
  by use promises, and `T4'` (`Live/T4Live.lean`) proves it of `Typ`. T4.2 (nothing that can
  still step reaches a closed region) is given up: a closure or a task that holds a
  capability and never uses it may outlive its region. The proof rests on an invariant of
  run-time forms (`LNest`: the ancestors of the regions, the `inside` forms and handlers of
  each thread, and handler cells that name only ancestors of their region) and of the stages
  of child work (`LCfgTy`), with every region atom of the stage of a hole live
  (`hole_atm`, `LNest.atm_live`). A handler of an effect that a region indexes, as
  `Setup s`, is installed only where that region is live (`hdl_err_live`,
  `Live/Install.lean`). `Live/Elide.lean` gives signature elision
  (`Ty.elide`) and proves that the elided reading of each constant is a supertype of its
  type (`Const.ty_le_elide`, `Typ.const_elided`), for instance types that elision leaves
  alone. Elision also reads the hidden row of data with hidden storage that a signature
  writes bare (`Ty.bare`, regions.md §1.4): in a parameter a fresh binder of kind `CaptureRow`
  that `Scheme.elide` adds, in a result what the parameters before it reach, and `∅` inside a
  type argument or in a constant; it never shrinks a reach (`Ty.reach_le_elide`), and changes
  none of a type without `bare` (`Ty.reach_elide`); `Live/ElideRows.lean` reads `compose` and
  stops `leak6` at its `scope`. `Ty.elide K` counts the atoms of `K`; at the binders of kind `Region` and `CaptureRow`
  it reads as the model's `elide` on each Prelude scheme the core can write
  (`Ty.Reads`, each row and stage compared by what it stands for, as the model keeps a row as
  a set; `Live/ElideSchemes.lean`, generated by `just formal-schemes`); a scheme with value bounds,
  `Some`, `Ok`, `Err`, `fold` and `pure`, is read with its facts (`Scheme.elide`). User
  signatures are not proved.
- **Leases** (`LeaseCanon.lean`, `LeaseStep.lean`, `LeaseSafe.lean`, regions.md §2.1):
  `useLease v f` models `ScopedRef.use`, `Resource.use` and `ScopedCache.use`. It opens a
  region and lends `f` a lease of it, `leaseOf {own; val}` (`Ty.lease`, see
  [Leases](#leases)). `leaseGet` reads the value lent while the region is live. The callback's
  `∀` binds the region, so the region bound of the value lent is never discharged.
  - `canonical_lease` (L1 for leases): a value of a type headed by `Lease` is `leaseOf`
    applied once to a spine of fields that holds an owner and a value.
  - `useLease_preservation`: the step of `useLease` keeps the type of the program.
  - `lease_no_use_after_close`: in a run of a typed program, a thread at a `leaseGet`
    finds the lease's region live. It is T4′, with the read of a lease as one more `DeadUse`.
  - `lease_result_free` and `lease_not_result`: nothing that reaches the lease's region
    fits the callback's result, so the callback returns neither the lease nor data that
    holds it.
- **T5, the runtime contract** (`Formal/RT/`, `RT/T5.lean`): for any core and any
  interleaving, every reachable configuration of λRT satisfies R1–R4, R6 and R7, and R5 and
  R8 hold of the cause algebra, under the hypotheses on the libraries (`Hyp`) and `G11`.
- **R9, single flight** (`Formal/RT/LazyCell.lean`, `lazy.md` §5): in every interleaving of
  the atomic steps of a lazy cell (`LStep`, `LReach`), at most one attempt runs, a settled cell
  stays settled and every later force gets its outcome, the interruption of a waiter removes
  only it, the interruption of the owner or the unwind of its handler makes the cell pending
  for attempt `n + 1` without caching anything, and a force by the owner is a defect (`R9`).
  Once a force got an outcome, every later step of the cell is a force, by any fiber, that gets
  it (`R9_again`): O2a of `lazy.md` §6 for the protocol (and proved of every run of the core as
  `Equiv.o2a_all` below). A cell that only one fiber forces never has a waiter (`R9_owner`): O3
  for the protocol.
- **O1 and O2a, lazy cells a program need not make or force twice** (`Formal/Equiv/`, `lazy.md` §6): contextual
  equivalence of the core (`CtxEquiv`, `Equiv/Context.lean`): every two typed programs one
  context of the source language, with holes anywhere, builds around two terms may end with
  the same literals. Typing keeps a term that makes or forces a lazy cell away from where a pattern reads
  (`Typ.noLzTop`, `Equiv/TopTyped.lean`), and a dead arm of a GADT, which typing does not
  reach, is related whatever its bodies (`Sim.aconsD`).
  `Equiv.o1a` (a cell nothing names), `Equiv.o1b` (`lazy v` and a cell born done) and
  `Equiv.o1c` (`force (lazy e)` and `e`) are proved by a simulation of runs each way (`Sim`,
  `thread_sim`, `cstep_sim`, `csteps_sim`, `lit_sim`, `ctxEquiv_of_sim`).
  O1a, O1c and O2a hold of every run as well (`CtxEquivAll`, `Equiv/All.lean`): the two programs have
  the same outcomes (`Outcome`: a literal, a main thread that dies, a run that never ends, a run
  stuck on anything else). `EverySim.has` (`Equiv/Every.lean`) derives this for any relation of
  configurations that answers a step by steps, or by none while a potential of the left
  configuration drops, and answers a literal, a dying main thread and a stuck configuration.
  The relation of the simulations, without the pairs of O1b (`World.B`), does (`everySim`):
  `cstep_every` with the potential `cpot` (`Equiv/CfgStep.lean`, `Equiv/CPot.lean`,
  `Equiv/Pot.lean`), `dies_sim` (`Equiv/Die.lean`), and `stuck_sim` (`Equiv/StuckCfg.lean`),
  which reflects a step of the right side on the left (`thread_reflect`, `reflect_focus`,
  `Equiv/Stuck.lean`, `Equiv/Refl.lean`). `Equiv.o1a_all`, `Equiv.o1c_all` and `Equiv.o2a_all`
  (using the settle-frame reachability invariant `CfgSettle` in `Settle.lean`/`SettleStep.lean`,
  typed store preservation of lazy cells under `Ref.set`, and done-cell recording `World.D`).
  O1b holds of the literals only: the core of `lazy.md` §3 has no waiters, so two threads that
  force one `lazy v` at once may die where `born v` does not.
- **O4, hoisting a pure lazy out of a loop** (`Formal/Equiv/Pure.lean`, `Formal/Equiv/PureSim.lean`,
  `Formal/Equiv/Context.lean`, `lazy.md` §6): `Equiv.o4` (closed pure initializer) and
  `Equiv.o4_open` (open loop-invariant initializer under `PureOpen`) prove contextual equivalence
  of the literals (`CtxEquiv`) between `fix (let l = lazy e in b)` and
  `let l = lazy e in fix (b.rename rot)`. Pure evaluation is deterministic (`Equiv.PSteps.det`),
  typing at the pure stage guarantees operational purity (`Typ.pure_eval`, `Equiv/TopTyped.lean`),
  and the simulation uses a many-to-one hoisted cell relation (`World.H`) across the loop's
  binders. Like O1b, O4 holds of the literals only: concurrent forces of the hoisted cell may die
  without waiters, and re-evaluating `e` per iteration has no syntactic potential bound.
- **Fusion of `List.map`, `List.filter`, `List.fold_left`, `List.zip`, and `List.zip_with`** (`Formal/Equiv/ListFuse.lean`,
  `Formal/Equiv/ListFuse/`, `Formal/Axioms/ListFuse.lean`): `Equiv.map_fold_ctxEquiv`,
  `Equiv.filter_fold_ctxEquiv`, `Equiv.map_filter_fold_ctxEquiv`, `Equiv.zip_fold_ctxEquiv`,
  `Equiv.zip_all_ctxEquiv`, `Equiv.zip_map_fold_ctxEquiv`, and `Equiv.zipWith_fold_ctxEquiv`
  prove contextual equivalence (`CtxEquiv`) of fusing pure, total (`PureFn`, `PurePred`, `PureFn2`,
  `PurePairFn`, `PurePairPred`, `PurePairFn2`, non-throwing, `Tm.NoDrec`) pipelines over single
  lists or two-list `zip`/`zip_with` inputs into a single loop via the pure-join simulation
  (`ctxEquiv_of_pure_join`, `JoinTm`, `csteps_join`). Like O1b and O4, these hold for the literals
  (`CtxEquiv`) and cover the core calculus, not the Rust optimizer or JS/Go/VM runtimes.
- **Automatic transient collection sessions** (`Formal/Equiv/Transient.lean`,
  `Formal/Axioms/Transient.lean`, `docs/formal/transients.md`): `Transient.applyOp_preserves_unowned`,
  `Transient.session_finish_matches_persistent`, `Transient.session_abort_preserves_orig`, and
  `Transient.closed_token_never_mutates_in_place` prove copy-on-write snapshot preservation,
  persistent equivalence on `finish`, abort safety on mid-chain failure, and post-close
  immutability for the edit-token heap model; `Equiv.transient_chain_ctxEquiv` and
  `Equiv.transient_fold_ctxEquiv` lift any session representation satisfying those abstraction laws
  to core-calculus contextual equivalence (`CtxEquiv`) via `ctxEquiv_of_pure_join`. As with
  `ListFuse`, these prove the model and core rewrite, not the Rust compiler or Go runtime.
- **Eta-reduction** (`Formal/Equiv/Eta.lean`, `elaboration.md` §1.5): `Equiv.eta` proves
  contextual equivalence of the literals (`CtxEquiv`) between `fun x -> f x`, in the core
  `lam (app (f.rename (· + 1)) (var 0))`, and `f`, when `f` is a variable or a value of the core,
  such as a constructor or a constant applied to values: the safe references and partial
  applications T097 writes (`Elab.Witness.Safe`). The pairs of eta (`Sim.etaA`, `Sim.etaC`, in a
  world with `World.B` and `World.E`) stand anywhere; the β-step of an applied expansion stutters
  on its side, and the other side strips the expansions it applies (`RJ.unEta`,
  `Equiv/EtaBase.lean`). Typing keeps an expansion away from where a pattern or an operation
  would tell it from its head (`Tm.EtaInv`, `Typ.etaInv`, `Equiv/EtaTyped.lean`): an expansion
  applies a function (`Typ.etaOk`), a typed pattern reads no λ as data (`PatTy.patLam`,
  `HPat.patLam`, `aref_patLam`), and a `try` is on a value. The pairs of eta never meet a hoisted
  cell of O4 (`World.E`, `StR.noE`). Like O1b, eta holds of the literals only: the stutter has no
  potential, so no `CtxEquivAll` is claimed.
- **Eta-reduction of a global** (`Formal/Equiv/EtaGlob.lean`, `Formal/Equiv/Inline.lean`):
  `Equiv.eta_glob` proves `fun x -> g x` and `glob g` contextually equivalent (`CtxEquiv`) when
  every typed root gives `g` a value as its body, a function definition; a body that is no value
  runs when the global is named, and module initialization (below) covers it when it runs purely
  to a value. A global steps to its body: unfolding it on one side only is a
  pair of the simulation (`Sim.globA`, `Sim.globC`, beside the pairs of eta), the other side
  waiting, or catching up by the unfolding (`AStar.glob`, `RJ.glob`). So a typed source program
  ends with the literals its copy with `g` inlined ends with (`Tm.inl`, `Typ.inl`, `Ends.inl`),
  and the inlined copies are related by `eta` of the body. `Equiv.eta_glob_app` proves
  `fun x -> g a x` and `g a` contextually equivalent for a value `a` when every typed root gives
  `g` a function of two parameters, `λ y. λ x. b`: making `g a` unfolds `g` and runs one β-step to
  a λ. The pairs of β (`Sim.betaA`, `Sim.betaC`) relate a redex to the value it steps to, here
  that λ, the left side stepping while the right waits (`Act.betaA`) or the right side catching
  up (`RJ.pureE`),
  and the pairs `Sim.etaRA`, `Sim.etaRC` relate the expansion of the redex to that λ by their
  bodies, the right side reducing its redex when the expansion is applied.
- **Eta-reduction of a method** (`Formal/Equiv/EtaMeth.lean`): an unapplied method elaborates to
  the projection `proj d (N.meth m)` of its dictionary (`Tr.meth`); for a declaration with its
  own plain type the dictionary is an instance without premises, a global whose body is a record
  `drec c r` (`RealRun.inst`). `Equiv.eta_meth` proves `fun x -> show x` and `proj (glob i) l`
  contextually equivalent when every typed root gives the global `i` such a record whose field
  `l` is a value. After the global is inlined, the projection steps to its field; projecting on
  one side only is a pair of the simulation (`Sim.projA`, `Sim.projC`, `Act.projA`), so a typed
  program ends with the literals its copy with the projection replaced by the field ends with
  (`Tm.unproj`, `Typ.unproj`, `Ends.unproj`), and `eta` of the field relates the copies. A field
  that is no value but runs purely to a value is covered by module initialization (below).
- **Eta-reduction of a method of an instance with premises** (`Formal/Equiv/EtaInst.lean`): the
  dictionary is the instance's global applied to the dictionaries of its context,
  `proj (glob i d₁ … dₖ) l` (`tr_meth_inst`), the global's body `λ δ₁ … λ δₖ. drec c r`
  (`RealRun.inst`). `Equiv.eta_meth_inst` proves `fun x -> show x` and that projection
  contextually equivalent when each argument is such a dictionary (`InstDict`, nested contexts
  included) and the field `l` of `r` is a value. A step of the dictionary (`DStep`,
  `Formal/Equiv/DStep.lean`: a global
  unfolds, a β-redex on a record reduces, a record gives its field, inside an application or a
  projection) relates it to the next one both ways by the pairs of globals, β and methods under
  congruences and keeps its typing in any context; replacing the projection of a dictionary by the
  projection of the next one in a program is `Ends.unproj` again (`Unproj`), and after the last
  step `eta` relates the field.
- **Eta-reduction of a method reached through a superclass slot** (`Formal/Equiv/EtaSuper.lean`):
  a method of a superclass taken from the dictionary of a subclass is two projections,
  `proj (proj d (N.slot k)) l` (`tr_meth_super`); T097 writes `let same x y = eq x y` under
  `Ord a` as `let same = eq`. The slot of an instance's record is the superclass dictionary over
  the instance's premises, a global applied to dictionaries or a slot of a premise, and no
  value: a record evaluates a field only when it is projected. So a dictionary step may also run
  in the field of a record about to be projected (`DStep.inField`, `Tm.putField`), related both
  ways by the congruences of the simulation (`Sim.putField`) and keeping its typing.
  `Equiv.eta_meth_dict` proves `fun x -> m x` and `proj D l` contextually equivalent for a
  closed dictionary term `D` (`DictTm`: an instance or structural global applied to such terms,
  nested contexts included, or a slot of one, along a chain of superclasses) when the globals'
  bodies take their premises to records whose slots are dictionary terms over the premises and
  whose method `l` is a value; `D` then steps to a record whose slots step to records again
  (`Ready`, `DictTm.ready`), and the projections reach the method by dictionary steps
  (`EtaHolds.steps`). `Equiv.eta_meth_super` is the case `proj (proj D s) l`. Not covered: `d` a
  dictionary parameter of the declaration, the form T097 rewrites. A context may bind the
  parameter to any record of its type, and a field is typed at the pure stage, which allows a
  recursive call: in `(λ δ. □) (drec Ord {slot_Eq = loop ()})` the expansion is made at once while
  the projections run forever, so the open form and its expansion are not contextually
  equivalent in the core. The checker binds the parameter only to the dictionaries of closed
  derivations, and eta holds of each of them. Nor is a primitive dictionary whose global is no
  record covered.
- **A function and its copy for known instances** (`Formal/Equiv/StepMatch.lean`,
  `Formal/Equiv/Steps.lean`, `Formal/Equiv/Specialize.lean`, `Formal/Axioms/Specialize.lean`): a
  compiler that specializes calls a copy of a function whose body has the dictionaries of known
  instances in the places of its dictionary parameters. A `Rewrite` is one pure step of a closed
  term anywhere in a program, under binders as well and in any number of places at once: a global
  unfolds, a dictionary parameter gets its record, a method is projected (`DStep`). It keeps a typed
  program typed (`Typ.fill`) and the literals it ends with (`Rewrite.prog`), so two closed terms
  that rewrite to one term are contextually equivalent (`Equiv.ctxEquiv_of_rewrites`).
  `Equiv.specialize` proves `f d₁ … dₖ` and the global `c` of the copy contextually equivalent when
  every typed root gives `f` a function `λ δ₁ … λ δₖ. b` with a value `b`, the dictionaries step to
  records `v₁ … vₖ`, and the body of `c` is a value that rewrites to a term `b[v₁ … vₖ]` rewrites to:
  with methods projected, dictionaries made and other copies called. `Equiv.specialize_method` is
  the case of a method of an instance and a global with its body. Types are erased in the core, so a
  copy for types alone has the body of the function. Typing of the terms between the two needs that a
  value matches the same typed patterns whatever stands in its holes (`PatTy.match_ctx`,
  `Typ.arm_match_ctx`): a pattern reads no dictionary record. Not covered: a constant with
  constraints whose body is no value (`b` runs when the dictionaries are passed); structural
  `eq`, `compare`, `hash` and `show` as code over fields, whose dictionaries are globals the core
  does not define; and the choice of copies by the compiler, which tests compare with the reference
  VM.
- **Module initialization** (`Formal/Equiv/Init.lean`, `Formal/Equiv/EtaInit.lean`,
  `Formal/Equiv/Gives.lean`): `docs/formal/core.md` makes top-level declarations nested lets,
  initialized once in dependency order at the pure stage, as both runtimes do, while the core
  unfolds `glob g` to its body at every reference (`Step.glob`). The two agree when the body runs
  purely to a value, a total run (`PSteps`), not only `PureEval`: `Equiv.Ends.init` proves that a
  typed program ends with the literals of its copy whose references to `g` read that value
  (`Tm.inl`), the program initialized once after `let g = body` has bound it. The pairs of globals
  and methods take a body or a field that gives a value without effects (`Gives`: the value
  itself, or a closed term that is no value and runs purely to it). The left side unfolds the
  global or projects the field and runs it while the right side waits, a thread state of its own
  (`Run`, `run_sim`: such a thread steps only inside the term it runs, `PureEval.step_plug`); the
  right side runs it as it catches up (`RJ.gives`). The value is typed as the body is
  (`Typ.psteps`, for any store typing and stage), so the roots with the body replaced by it are
  typed (`RootTy.init`), and pure steps keep source code source code (`PSteps.src`).
  `Equiv.eta_glob_init` proves `fun x -> g x` and `glob g` contextually equivalent when every
  typed root gives `g` a body that runs purely to a value, such as `pipeline = compose show
  double`, which T097 names in `let render = pipeline`; `Equiv.eta_meth_init` proves `fun x ->
  show x` and `proj (glob i) l` contextually equivalent when the field `l` of the record that is
  the body of `i` runs purely to a value, a method defined by an expression such as
  `let show = render_with defaults`, which the dictionary initializes once at module load. The
  copy with the projection replaced by that value is typed where the projection is: a closed term
  is typed in the empty context wherever it is typed (`Typ.strengthen`, from `Typ.renameF`,
  `Formal/WeakenFree.lean`), and the run keeps its typing there. Each holds per root too, for the
  programs of one root whose body or field terminates (`EtaHolds.glob_init`,
  `EtaHolds.meth_init`). Not covered: a body or a field that runs forever, for which eta is false
  in the core, as the expansion is made at once while naming the global runs it.
- **T6, the elaboration** (`Formal/Elab/`), with runtime stages `R r e` whose rows take
  variables, constructors whose values carry the dictionaries of their constraints with
  arms on them refined by the most general unifier, and **variance-directed class
  resolution (B1/K1′)** (`Elab/Variance.lean`, `Elab/ClassVariance.lean`, `LeLive.dict`):
  class-parameter variances (`+`, `-`, `inv`, `bi`) are inferred from method types and
  superclasses (`inferClassVar`, proved sound by `inferClassVar_sound` and
  `Prog.ClsVarOk.super_serves`), instance matching compares heads against queries by
  `Cn.Serves` over `Ty.Le` (with exact equality for `inv` and `bi` and reach preservation
  for `-`), K1′ forbids two instances of a class from serving any common query under any
  substitutions, and dictionary transport (`dict_transport`, `Cn.Serves.tr`, `has_dictLe`,
  `LeLive.dict` under `Sig.dictVar_ok`) soundly types dictionaries at target queries.
  `T6a` (`Elab/T6a.lean`), an elaborated term is typed in the target, with
  `T6a_default_instance` (`Elab/Defaults.lean`) for what an instance takes from a default,
  its default signature's dictionaries derived under its context, and `T6b`
  (`Elab/Coherence.lean`, via `closed_unique_common`), two elaborations that differ only
  in the derivations of their dictionaries give the same result. Both are stated for an
  abstract target and instantiated on the core with regions and dictionary records as
  `T6a_core` (`Elab/CoreT6a.lean`) and `T6b_core` (`Elab/CoreRun.lean`), the latter with
  the run of the core itself; `T6a_safeUse` (`Elab/ClassVariance.lean`) connects closed
  B1 elaborations directly into `T4'` (`SafeUse`).
- **A handler of a record** (`Formal/RecordHandler.lean`): `T6c_tail`, a `tail` operation under
  a handler of a record of functions runs the field of the record, and `T6c_tail_kept` under the
  frame a child keeps. What the field raises is raised at the operation, with the handler in place:
  `T6c_tail_raise` and `T6c_tail_raise_kept` (`Formal/RecordFailure.lean`), for operations that
  give a `Result` of the errors they name. A known layer of `succeed` and `merge` is a chain of such handlers:
  `chain_installs`, `layer_typ` (its outputs leave the row of the body) and `layer_answers` (an
  operation runs the field of the first binding of its effect).
- **Call sites** (`Formal/Elab/CallSite.lean`): `site_given`, a `CallSite` at a place that is
  no literal comes only from a given, and `site_caller`, a function under that given passes on
  its caller's place; (Site) is (Prim) at a literal place, so T6 covers it unchanged.
- **Quantified superclass entailment coherence** (`Formal/Elab/QuantCoherence.lean`,
  `Formal/Elab/Quant/*.lean`, [`elaboration.md`](../docs/formal/elaboration.md#42-statements)):
  conservatively extends `Formal/Elab/Coherence.lean` (keeping existing `T6a`/`T6b`/`T6a_core`/`T6b_core`
  intact) to quantified superclass specifications (`QSpec`, `SuperDecl`), dictionary lambdas and
  applications (`QDict.lam`, `qapps`, `liftD`, `dinst`), quantified projection paths (`QPath`),
  plain-to-quantified / quantified-to-plain / quantified-to-quantified superclass closure (`QClo`, `QCloQ`),
  declarative and strict overlap-rejecting entailment (`QEnt`, `StrictQEnt`, `StrictQuantOk`), directed
  normalization (`QRed`, `QNormal`), and semantic equivalence (`QEqv`). Under `QCoherent` (embedding
  plain `Coherent` via `Coherent.toQCoherent`), proves capture-avoiding α-renaming and substitution
  (`NamedQSpec.alphaRename_toQSpec`, `QSpec.AlphaEquiv.inst_iff`, `QDict.subst_liftD_dinst`,
  `QPath.toLam_eqv`), variance preservation and transitive closure/slot transport (`qent_serves`,
  `qclo_rep`, `qcloQ_rep`, `qclosed_unique_common`, `qslot_ok`), non-circularity (`no_cyclic_superclass`,
  `no_self_quant_premise`, `no_circular_instance_slots`), strict overlap rejection without tie-breakers
  (`strict_rejects_distinct_quant_overlap`, `strict_rejects_quant_global_overlap`,
  `strict_rejects_quant_struct_overlap`), diamond equivalence and extended T6(b) (`qlemma_6_1`,
  `qlemma_6_1_strict`, `qlemma_6_2`, `qdiamond_equiv`, `qdiamond_equiv_strict`, `T6b_quant`,
  `T6b_quant_strict`), and λFlick⁺ operational soundness under `QRealRun` (`qent_eval`, `qeqv_sem`,
  `qdiamond_eval_eq`). `Quant/Witness.lean` discharges `QCoherent` on a concrete transformer hierarchy
  (`witness_QCoherent`), instantiates positive diamonds, transitive quant-to-plain/quant-to-quant and
  stacked derivations, and strict rejections, separates `QRed`-normalization from `QEqv`
  (`open_diamond_normal_forms_distinct`), and proves that α-equivalence without K1′ coherence does not
  imply `QEqv` (`alpha_equiv_without_coherence_not_eqv`). Pinned in `Formal/Axioms/QuantSuper.lean`
  (`Formal/Axioms.lean`) under standard Lean axioms only (zero `sorry`); this is a theorem about the
  formal calculus, not a proof of `flick-core` or the JS/Go runtimes.
- **Held and rank-2 quantified constraint coherence** (`Formal/Elab/QuantHeldCoherence.lean`,
  `Formal/Elab/QuantHeld/*.lean`, [`elaboration.md`](../docs/formal/elaboration.md#43-held-and-rank-2-quantified-constraints)):
  extends the quantified calculus to rank-2 premises (`QSpec2`), quantified instance contexts
  (`HInst`), assumptions a matched constructor holds (`HG.held`), entailment `HEnt` with dictionary
  lambdas for quantified wanteds, and the strict relation with `FLICK-T115` (`StrictHEnt`,
  `StrictHEnt.held_alone`). Dictionary values `SV` are what the program builds; a derivation closed
  by values is one (`HEnt.sv`), so a held dictionary is the value its construction site built
  (`held_value`). Under `HCoherent` and the named hypothesis `Evaluates` (every plain value
  evaluates to a head form; `FLICK-C008` and `FLICK-C007` are meant to ensure it, not mechanized),
  any two values of one constraint are related by the coinductive bisimulation `Rel` (`sv_rel`,
  with subject reduction `Ev.sv` and `Rel.unfold`), two derivations closed by values give related
  dictionaries (`held_coherent`), and an observer respecting relatedness (`HSim`) sees one result
  (`T6b_held`, `T6b_held_strict`). Closed derivations without lambdas are `QEqv` and semantically
  equal in the plain part (`held_exact`, `held_exact_sem`, `held_exact_strict`). Pinned in
  `Formal/Axioms/QuantHeld.lean` under standard Lean axioms only (zero `sorry`); a theorem about
  the model, not a proof of `flick-core` or the runtimes.
- **The hypotheses of T6 are satisfiable** (`Formal/Elab/Witness/`): one concrete program
  (with covariant `Option`/`List` and contravariant `Eq`, matching `inferClassVar` and
  `Sig.var_ok`/`Sig.dictVar_ok`) meets all of them, and `witness_T6a`, `witness_T6b`
  (`Witness/Main.lean`), `witness_T6b_example`, `witness_T6b_closed` and `witness_T6b_open`
  (`Witness/T6b.lean`) are T6 on it, the last three without premises of typing.

`#print axioms` of `T1`, `T2a`, `T2b`, `T2b_await`, `lemma_3_1`, `T3`, `lemma_6`, `T4'`,
`canonical_lease`, `useLease_preservation`, `lease_no_use_after_close`, `lease_result_free`,
`T1_regions`, `T5`, `Lazy.L1`, `Lazy.L2`, `R9`, `T6a`, `T6a_core`, `T6a_close`, `T6b`, `T6b_core`,
`inferClassVar_sound`, `Prog.ClsVarOk.super_serves`, `dict_transport`, `closed_unique_common`,
`Cn.Serves.tr`, `has_dictLe`, `T6a_safeUse`, `witness_T6b_example`, `witness_T6b_closed` and
`witness_T6b_open` lists only Lean's standard `propext`, `Classical.choice` and `Quot.sound`;
the hypotheses of T5 (`Hyp`, `G11`), of T6(a) (`Target`; for the core, `Real`) and of T6(b)
(`Coherent`, `Sim`) are their parameters. `hdl_err_live` lists only `propext`, and `T6a`, `T6b`,
`Prog.ClsVarOk.super_serves`, `dict_transport`, `closed_unique_common` and `Cn.Serves.tr` list
only `propext` and `Quot.sound` (no `Classical.choice`). `Formal/Axioms.lean` pins what
`#print axioms` prints for `T1`, `T1_regions`, `T2a`, `T2b`, `T2b_await`, `T3`, `lemma_6`, `T4'`,
`hdl_err_live`, `T6a`, `T6b`, `T6a_core`, `T6b_core`, `inferClassVar_sound`,
`Prog.ClsVarOk.super_serves`, `dict_transport`, `closed_unique_common`, `Cn.Serves.tr`,
`has_dictLe`, `T6a_safeUse`, `Lazy.L1`, `Lazy.L1_once`, `Lazy.L2`, `R9`, `R9_again`, `R9_owner`, `T7`,
`lzOnce`,
`MutOk.lzDecl`, `LzSig.typ_run`, `MutOk.lzAwait`, `MutOk.lzWrite`,
`Elab.Witness.lzSig`, `Equiv.o1a`, `Equiv.o1b`, `Equiv.o1c`, `Equiv.o1a_all`, `Equiv.o1c_all`,
`Equiv.o2a_all`, `Equiv.EverySim.has`, `Equiv.o4`, `Equiv.o4_open`, `Equiv.eta`, `Equiv.eta_glob`, `Equiv.eta_glob_app`, `Equiv.eta_meth`, `Equiv.eta_meth_inst`, `Equiv.eta_meth_dict`, `Equiv.eta_meth_super`, `Equiv.Ends.init`, `Equiv.eta_glob_init`, `Equiv.eta_meth_init`, `Equiv.PSteps.det` and `Typ.pure_eval` with
`#guard_msgs`, so `lake build` fails on a `sorry` or a new axiom.

`Formal/Axioms/Specialize.lean` (imported by `Formal/Axioms.lean`) pins `Equiv.ctxEquiv_of_rewrites`,
`Equiv.specialize` and `Equiv.specialize_method`.

`Formal/Axioms/Leases.lean` (imported by `Formal/Axioms.lean`) pins `canonical_lease`,
`useLease_preservation`, `lease_no_use_after_close`, `lease_result_free` and `lease_not_result`.

`Formal/Axioms/QuantSuper.lean` (imported by `Formal/Axioms.lean`) additionally pins `#print axioms`
for `quantSuper_{dcons,elim,transitive,eval}`, `appsC_typ`, `NamedQSpec.alphaRename_toQSpec`,
`QSpec.AlphaEquiv.{inst_iff,same_match}`, `QDict.subst_liftD_dinst`, `QPath.toLam_eqv`,
`QRedStar.toQEqv`, `Coherent.toQCoherent`, `qent_serves`, `qclo_rep`, `qcloQ_rep`,
`qclosed_unique_common`, `qslot_ok`, `no_cyclic_superclass`, `no_self_quant_premise`,
`no_circular_instance_slots`, `strict_rejects_{distinct_quant,quant_global,quant_struct}_overlap`,
`qlemma_6_1`, `qlemma_6_1_strict`, `qlemma_6_2`, `qdiamond_equiv`, `qdiamond_equiv_strict`,
`T6b_quant`, `T6b_quant_strict`, `qent_eval`, `qeqv_sem`, `qdiamond_eval_eq`, and the concrete
`QuantWitness.*` witness and counterexample theorems (`T6b_quant`, `T6b_quant_strict`,
`qdiamond_equiv`, `qslot_ok`, `qclosed_unique_common`, and `qent_eval` depend only on `propext` and
`Quot.sound`; `no_*` and `strict_rejects_*` depend only on `propext`).

`Formal/Axioms/QuantHeld.lean` (imported by `Formal/Axioms.lean`) pins `#print axioms` for
`HEnt.sv`, `held_value`, `StrictHEnt.held_alone`, `Ev.sv`, `Rel.unfold`, `sv_rel`,
`held_coherent`, `T6b_held`, `T6b_held_strict`, `held_exact`, `held_exact_sem` and
`held_exact_strict` (`StrictHEnt.held_alone` and `Rel.unfold` depend only on `propext`,
`held_exact` and `held_exact_strict` only on `propext` and `Quot.sound`).

T4.3 is the premise G11 of T5 in the form [the answering provide must be live](../docs/formal/runtime.md#the-provide-liveness-premise-is-stronger-than-typing-gives) gives it: an operation answered by a handler of the region `q` happens only while `q` is live.
It is the third conjunct of `SafeUse` (`Live.lean`), the counterpart of `G11` in
`Formal/RT/Hyp.lean`:

```lean
def SafeUse (root : Roots) (Ok : Tm → Ty → Stage → Prop) : Prop :=
  ∀ e₀ t φ₀ c, Ok e₀ t φ₀ → e₀.Below 0 → t.YF 0 → φ₀.substT (kill 0) = φ₀ →
    CSteps root ⟨[], [], e₀⟩ c →
    (∀ E r, OkE E → c.main = plug E r → ¬ DeadUse c.rgs r) ∧
    (∀ (p : Nat) (g : Rgn), c.rgs[p]? = some g → g.live = true → ∀ k ∈ g.kids, ∀ E r,
      OkE E → k = plug E r → ¬ DeadUse c.rgs r) ∧
    (∀ i e E Ef o k v q, c.at i = some e → OkE E → e = plug E (.app (.const (.perform Ef o k)) v) →
      handlerOf E Ef o = some q → Live c.rgs q)

theorem T4' {root : Roots} (hroot : RootTy S root) :
    SafeUse root (fun e t φ => Typ S [] Facts.none [] e (.ex t φ))
```

Here `DeadUse` is a step that needs a region that is not live (`Regions.lean`),
`handlerOf E Ef o` is the region of the innermost handler of `E` with an arm for the
operation, kept or not, and `c.at i` ranges over the main thread and the children of live regions.

## Handlers of effects

- **Syntax** (`Syntax.lean`, `EvalCtx.lean`). `Const.perform E o c`, `Tm.hdl E al r e`; at run
  time `hwith p ℓ`, `hctl p ℓ κ tl`, `hres p ℓ`, `hdone p`, `unw p ℓ a`, `kont p κ`, `hole p`.
  `p` is the region of the handler's `inside` form, `ℓ` its cell, `κ` the cell of `resume`.
  The frames `hwith`, `hctlA` (the arm) and `hresB` (the resumed body) evaluate inside them.
  In a child or a finalizer, `hkeep q ℓ` is a handler kept from where it started and `hkarm q ℓ`
  its arm running.
- **Typing** (`Rules.lean`). `perform`, `hdl`, the arms (`J.harms`: `hatail`, `haabort`,
  `hactl`), `hwith`, `hctl`, `hres`, `hdone`, `unw`, `kont`. An effect has `Sig.arity`
  parameters; a handler's arms are typed at one instance `E ū`, which its cell records, and its
  body performs `E` only at the arguments it answers (`Sig.answers`, `Row.hBody`); a frame
  carries what it answers to its hole (`Frame.Inst`, `EInst`). A parked body is typed with the
  operation at its hole and the argument left out; the cells give the types of a signal and of
  `resume`.
- **Steps** (`Semantics.lean`). `RHead.hdl` (region and cell), `Step.performAbort`,
  `performTail`, `performCtl` (cell of `resume`), `resume`, `resumeDie`, `Step.unw`,
  `RHead.hwithCatch`, and the pure steps of values (`PHead.hwithVal`, `hctlTail`, `hctlDisc`,
  `hresVal`, `hdoneVal`). For a kept handler `Step.performKept` (it needs its region live),
  `PHead.hkeepVal` (no `return`), `hkarmVal`, `RHead.hkarmRaise`, `hkarmUnw`.
- **Progress and Preservation** (`ProgressMain.lean`, `PresHdl.lean`, `PresHdlRt.lean`,
  `PresHdlStep.lean`). An operation no handler answers goes to `Σ₀` (`Step.performRoot`, labelled
  `root E`), whose record has a function for each operation of an effect of `tail` operations.
  One `Σ₀` does not answer either is an outcome, `PerformStuck`, with its effect in the services
  of the stage; at the top of the main thread it does not happen, as `T1` assumes `Σ₀` covers
  the stage (`root_answers`). An operation that is not `tail` whose nearest handler is a kept
  one is stuck there (`KeptStuck`); only a child has a kept handler (`steps_kept`,
  `MainKept.lean`).
- **Signals** (`Caught.lean`, `CaughtStep.lean`, `CaughtCfg.lean`). `Tm.Caught hs cell e H`: every
  `unw p ℓ` of `e` is under the frame of its handler, `H` the handlers around; `hs p` and
  `cell p` are what the handler `p` was installed with. It is part of a typed configuration
  (`CfgTy`). The main thread starts with no handler in `H`, a child with the regions older than
  it: a kept handler catches no signal, and a child may end as one.
- **A child and a kept handler** (`KidRow.lean`, `KidTy.lean`, `NestKept.lean`, `T43.lean`).
  `withs p E x` keeps the handlers of `E` older than the owner `p`. A handler at the place of
  its child is deeper than its own place, and its arms move there because what they name is as
  old as it (`HLocs`, `Tm.Within.moveArm`). The row of the work holds no effect of a handler
  left out (`kid_dropped`); its row is what the place had or what a kept handler's arms need
  (`KidRow`), so a child stays within what the root answers (`KidCov`).
- **Regions** (`Live/LNest*.lean`). A handler is at the place of its region, `anc p`, and the
  arms of its cell name only ancestors of that region (`LCell`). Every step of a handler keeps
  `LNest` (`LNestHdl.lean`, `LNestHdlStep.lean`, `LNestKept.lean`).
- **Elaboration.** λFlick⁺ has no handlers; the simulation of T6 relates the steps of handlers
  in the core (`Elab/CoreHead.lean`, `Elab/CoreStep.lean`).

## Map to `core.md` and `regions.md`

| Document | Lean |
| - | - |
| `core.md` §1.2 types, stages, rows; `σ` | `Ty`, `Stage`, `Row`, `Scheme` (`Syntax.lean`) |
| rows and stages of a type as terms, a named element at its argument, what a term stands for | `Ty.rnm`, `Ty.run`, `Ty.rless`, `Ty.rt`, `Ty.rtob` (`TyBase.lean`); `Elem.nm`, `TyClass`, `Ty.asRow`, `Ty.asStage`, `Row.Named` (`Rows.lean`); `Ty.asRow_substT` (`TyComp.lean`), `Ty.asStage_substS` (`TyOps.lean`), `Ty.reach_asRow` (`RowLess.lean`); `IndexedRows.lean` |
| `regions.md` §1.2 atoms, capture sets, `τ^C`, `H ϱ`, `Owner ϱ`, `Scope ϱ` | `Atom`, `Caps`, `Elem`; `Ty.arrow`/`Ty.eff` with `C`, `Ty.caps`, `Ty.rg`, `Ty.hnd`, `Ty.owner`; `Row.scope` (`Syntax.lean`) |
| `regions.md` §2.1 `⌈τ⌉`; its commutation with substitution | `Ty.reach`; `Ty.reach_substT`, `Scheme.reach_substT` (`TyOps.lean`, `Reach.lean`) |
| `regions.md` §2.4 `Θ ⊢ Outlives C ϱ` | `Facts`, `Outl` (`Syntax.lean`); dropping facts that follow: `Typ.cut` (`Cut.lean`) |
| `regions.md` §2.1 a value bound `α^{≤C}` on a variable of a scheme, (Inst) `⌈τᵢ⌉ ⊆ C[c̄ := C̄]` | the fact `Facts.bnd`, `Outl.caps_iff`, `Scheme.holds_bnd` (`SchemeOps.lean`); `Scheme.Holds` of `Typ.var`, `Typ.glob`, `Typ.dproj` (`Rules.lean`) |
| type substitution, `Gen` and instantiation | `Ty.substT`, `Ty.up`, `liftT`, `instT` (`TyOps.lean`); `Scheme.substT`, `Scheme.inst` (`SchemeOps.lean`) |
| `core.md` §1.3 terms, patterns; §3.1 run-time forms; `regions.md` §1.3, §3.1 | `Tm`, `Pat` (`Syntax.lean`) |
| what a term holds: free variables, run-time regions, locations (typing by use does not bound it) | `Tm.Free`, `Tm.Has`, `held` (`Reach.lean`) |
| §1.3, §3.1 values | `Value` (`Typing.lean`) |
| `core.md` §1.5, `regions.md` §1.5 constants; the capacity `c` of `Ref.*`, the instance `ι.C` with `⌈τ⌉ ⊆ c` | `Const`, `Const.ty`, `Const.ok` (`Syntax.lean`); `refSet_needs_capacity` (`LiveRules.lean`) |
| §2.1 `⊑`, §2.2 `≤` by use | `Stage.le`, `Stage.use`, `LeLive` (`Syntax.lean`, `Live/Mode.lean`, `Live/Order.lean`); `LeLive.arrow_use`, `LeLive.eff_use` |
| a call needs its qualifier live; owners outlive the rows of their work; a frame provides its region | `Stage.use`; `Row.Outlives` (`Syntax.lean`); `Frame.provides` (`Frames.lean`) |
| `core.md` §2.3, §3.6 rules; `regions.md` §2.3–§2.5, §3.4 | `Typ` (`Rules.lean`) |
| (Sub) | admissible: `Typ.sub` (`SubAdm.lean`) |
| §2.4 patterns, `Exh`; (Match-Val), [Match-Val: a value needs only its own coverage](../docs/formal/core.md#the-residual-match-after-a-false-guard-fails-exh) | `PatTy`, `Shp`, `Exh`, `Covers` (`Typing.lean`) |
| §2.4 (Match-Err): a `match` on `Errors ε` by the errors of `ε`, errors without parameters | `PatTy.err`, `Shp.err`, `Shp.errOpen` (`Typing.lean`); `PatTy.err_match` (`Patterns.lean`); `exh_errs` (`FormalCert/Match.lean`) |
| §2.4 (Errors-In): a term of an error at the errors of a row that holds it | `Typ.errVal` (`Rules.lean`); `LeOut`, `LeOut.typ` (`ErrorsIn.lean`); `FrameTy.errVal` (`FrameTy.lean`); `Ty.YFMod.of_err` (`FreshEquivalence.lean`) |
| §2.3 (FuncRef-In): a term that names no local at `FuncRef τ` of its type; `FuncRef.fun v →ₚ v` | `Ty.funcRef` (`TyBase.lean`), `Typ.funcRef` (`Rules.lean`) with `Tm.Closed` (`Closed.lean`); `LeOut.funcRef`, `LeOut.typ'` (`ErrorsIn.lean`); `FrameTy.funcRef` (`FrameTy.lean`); `Const.funcRefFun`, `PHead.funcRef` (`Semantics.lean`); `Typ.funcRef_val` (`CanonForms.lean`) |
| §2.4 constructors of a GADT: the arguments of the type they build, fields that reach no more than the type built, (Branch-GADT) under every unifier ([not the most general one](../docs/formal/core.md#the-most-general-unifier-is-not-kept-by-substitution), [the free names of a dead branch](../docs/formal/core.md#a-dead-branch-keeps-no-typing-of-its-body)); `Exh` without the constructors that build no value | `Sig.res`, `Sig.ctorTyR` (`Syntax.lean`, `TyOps.lean`); `Sig.Holds`, `Sig.Inj`, `PatsTy`, `Sig.Builds` (`Typing.lean`); `Typ.aref` (`Rules.lean`); `Typ.aref_substT` (`TySubstBase.lean`), `Typ.aref_subst` (`SubstArm.lean`), `aref_match` (`SpineMatch.lean`) |
| the checker's arm under the most general unifier, and a dropped dead arm | `Mgu`, `Typ.aref_mgu`, `Typ.aref_dead` (`ArefMgu.lean`) |
| §1.4 `provide S impl`, `provide layer` | `recArms`, `T6c_tail`; `failArms`, `T6c_tail_raise` (`RecordFailure.lean`); `KnownLayer`, `chain`, `layer_typ`, `layer_answers` (`RecordHandler.lean`) |
| (Try), (Handle) | `HPat`, `Catches`, `HCov`; `tryR`, `tryP`, `handle` |
| §3.6 `⊢ μ : Ψ`; §2.6 `Σ₀` | `StoreTy`, `CellTy` (`StoreTy.lean`), `RootTy` (`Rules.lean`) |
| `lazy.md` §2 `Lazy ρ ε τ`, its reach with the errors it caches | `Ty.lazy`, `Ty.reach` (`TyBase.lean`) |
| `lazy.md` §3 terms, the frames `force E` and `settle ℓ E`, the states of a cell | `Tm.lazy`, `Tm.force`, `Tm.settle`, `Frame.force`, `Frame.settle`; `Tm.running`, `Tm.done`, `Tm.IsCell` (`Syntax.lean`, `EvalCtx.lean`) |
| (T-Lazy), (T-Force); a cell of the store and its location | `Typ.lazy`, `Typ.force`, `Typ.lazyLoc`, `Typ.settle` (`Rules.lean`); `Ty.lazyCell`, `Typ.value_not_cell`, `canonical_lazy` (`CanonForms.lean`) |
| `lazy.md` §3 steps | `RHead.lazy`, `.forcePending`, `.forceDone`, `.forceRunning`, `.settleVal`, `.settleRaise`, `.settleUnw`, `settleCell`, `resetCell` (`Semantics.lean`); their preservation: `lazy_new`, `force_pending`, `force_done`, `settle_val`, `settle_raise`, `settle_unw` (`PresLazy.lean`) |
| `lazy.md` L1, L2 | `Lazy.L1`, `Lazy.L1_once`, `Lazy.L2` (`Lazy.lean`) |
| `lazy.md` §4 `let lazy` | `lzT`, `lzRunT`, `lzDecl`, `lzAwait`, `lzWrite`, `lzAttempt`, `lzOut`, `LzSig`, `LzSig.typ_run`, `MutOk.lzDecl`, `MutOk.lzAwait`, `MutOk.lzWrite` (`LetMut/Lazy.lean`); `Elab.Witness.lzSig` (`LetMut/LazyWitness.lean`) |
| `lazy.md` §6 contextual equivalence, O1a–O1c | `Ctx`, `Prog`, `Ends`, `CtxEquiv`, `ctxEquiv_of_sim`, `Equiv.o1a`, `Equiv.o1b`, `Equiv.o1c` (`Equiv/Context.lean`); `Sim`, `World` (`Equiv/Sim.lean`); `thread_sim` (`Equiv/ThreadSim.lean`); `CfgR` (`Equiv/Cfg.lean`); `cstep_every`, `cstep_sim`, `csteps_sim`, `lit_sim` (`Equiv/CfgStep.lean`) |
| `lazy.md` §6 every run, O1a, O1c and O2a | `Outcome`, `Has`, `Diverges`, `Stuck`, `EverySim`, `EverySim.has` (`Equiv/Every.lean`); `Runs`, `CtxEquivAll`, `everySim`, `ctxEquivAll_of_sim`, `Equiv.o1a_all`, `Equiv.o1c_all`, `Equiv.o2a_all` (`Equiv/All.lean`); `CfgSettle`, `CSteps.settle` (`Settle.lean`, `SettleStep.lean`); `World.D`, `DoneCell` (`Equiv/World.lean`, `Equiv/ActBase.lean`); `Tm.pot`, `xpot`, `pot`, `Sim.xpot` (`Equiv/PotTm.lean`, `Equiv/Pot.lean`); `cpot`, `ThR.xpot_le` (`Equiv/CPot.lean`); `die_sim`, `dies_sim` (`Equiv/Die.lean`); `reflect_focus` (`Equiv/Refl.lean`); `thread_reflect`, `Step.die_excl` (`Equiv/Stuck.lean`); `stuck_sim` (`Equiv/StuckCfg.lean`) |
| `core.md` §3.2 contexts; the handler of an operation; the frame `inside π E` | `Frame`, `plug`, `handlerOf` (`EvalCtx.lean`) |
| `core.md` §3.3 `→ₚ`; §3.4–3.5 steps; `regions.md` §3.2–§3.3 | `PHead`, `RHead`, `Step`, `Steps` (`Semantics.lean`) |
| `regions.md` §3.1 `Λ`, children step at any time | `Rgn`, `Cfg`, `CStep`, `CSteps` (`Semantics.lean`) |
| L1 | `canonical_arrow`, `canonical_ref`, `canonical_lazy`, `canonical_eff`, `canonical_owner`, `canonical_hnd`, `canonical_errors`, `Typ.valueAny` (`CanonForms.lean`, `Canonical.lean`) |
| (Let-Gen), (Let-Mono) | `Typ.letGen`, `Typ.let_` (`Rules.lean`) |
| §2.3 (∀I), (∀I-Var), (Var) at an instance | `Typ.allI`, `Typ.allVar`, `LeLiveI` (`Rules.lean`, `Live/Mode.lean`); `Typ.allInv`, `Typ.elim`, `Tm.StandsAt` in `SubOk` (`AllElim.lean`) |
| type substitution lemma | `Typ.substT`, with `Fits` (`TySubst.lean`, `SubstPat.lean`) |
| L2 | `Typ.subst`, `Typ.instantiate`, `SubOk.one` (`Substitution.lean`) |
| L3 | `ctx_typing` (`Lemma3.lean`); its `Refill` holds after any substitution that fits the term (`Context.lean`) |
| §5.2 `reach_μ` | `Reaches` (`Lemma4.lean`) |
| regions not yet created, renamed away; facts of the order of creation | `kill`, `Ty.YF`, `Tm.Below`, `Facts.age` (`Fresh.lean`, `Rules.lean`) |
| `regions.md` §1.5 `Scope.run`, a `scope` whose body gives its argument the owner | `Const.scopeRun`, `RHead.scopeRun`, `scopeRun_body` (`Syntax.lean`, `Semantics.lean`, `ScopeRun.lean`) |
| §2.3 `Scope.run (λ. e)` and (Scope) agree, with no facts about the region | `scopeRun_agrees`, `Typ.scopeRun_of_scope`, `Typ.scope_of_scopeRun` (`ScopeRun.lean`) |
| (Scope) and (Inside) in a run-time configuration | `RtCtx`, `scope_body`, `inside_entails` (`ScopeStep.lean`) |
| §2.1 the value `ScopedRef.use` lends, `a^{t}` under the callback's own `∀ t`: a lease, whose bound `a ∈ X` never discharges | `Ty.lease`, `Const.leaseOf`, `Const.leaseGet`, `Const.useLease`, `RHead.useLease`, `RHead.leaseGet` (`SyntaxTm.lean`, `Syntax.lean`, `Semantics.lean`); `canonical_lease` (`LeaseCanon.lean`); `useLease_body`, `leaseGet_val`, `leaseGet_atm` (`LeaseStep.lean`); `useLease_preservation`, `lease_no_use_after_close`, `lease_result_free` (`LeaseSafe.lean`) |
| a configuration writes only regions that exist | `CfgBelow`, `Step.below` (`Below.lean`, `BelowStep.lean`) |
| L6 | `lemma_6` (`Lemma4.lean`); the invariant of a configuration: `CfgTy` (`Soundness.lean`) |
| §3.4 `⊢ Λ` by use: the ancestors of a region, where the `inside` forms and handlers are | `LNest` (`Live/LNest.lean`); kept by every step: `LNest.step` (`Live/LNestMain.lean`); the stages of child work: `LCfgTy`, `LRgs` (`Live/LCfg.lean`, `Live/LRgs.lean`) |
| L5 | `LNest.nested` (`Live/LNestClose.lean`) |
| §2.7 obligations `{Provided {S} ϱ}` and `{Provided r ϱ}` over a row variable | `Elem.ob`, `Elem.obv`; the stage `Ty.rtob` (`Row.obs`) in `Const.ty` of `spawn`/`addFin`/`scopeRun` (`Syntax.lean`, `Rows.lean`); `Row.hP`, `Row.disch`, `Stage.ObOut` in `Typ.hdl`, `Typ.hwith`, `Typ.scope`, `Typ.inside` (`Rules.lean`) |
| an `inside` form is younger than the handlers around it | `Tm.Asc`, `CfgAsc`, `Step.asc` (`Asc.lean`, `AscStep.lean`) |
| T4′: T4.1 and T4.3 (the handler of an operation is live); T4.2 given up | `DeadUse` (`Regions.lean`), `SafeUse` (`Live.lean`), `T4'` (`Live/T4Live.lean`); `handlerOf_has` (`T43Main.lean`) |
| a handler of an effect a region indexes (`Setup s`) is installed only where that region is live | `hdl_err_live` (`Live/Install.lean`) |
| T1 with `op_H` | `T1_regions` (`Live/T1Regions.lean`) |
| `elaboration.md` §0.1 λFlick⁺: `D_C ā`, dictionary records, dictionary subtyping, projection with `∀`-instantiation, globals | `Ty.dict`, `Ty.spine`, `Sig.dict`, `Sig.dictVar`, `Sig.dictVar_ok`, `Ty.PolD`, `Sig.glob` (`Syntax.lean`); `LeLive.dict` (`Live/Mode.lean`); `Tm.drec`, `Tm.glob`, `J.dfs`, `Typ.drec`, `Typ.dcons`, `Typ.dproj`, `Typ.glob`, `Roots`, `RootTy` (`Rules.lean`); `Step.glob` (`Semantics.lean`); `canonical_dict`, `dict_field` (`DictCanon.lean`); `glob_preservation` (`Preservation.lean`) |
| `regions.md` §2.2.1, `elaboration.md` §2.3, §4 class variance (B1/K1′), dictionary transport and `SafeUse` | `Variance`, `RowLe`, `Stage.UseLe`, `Ty.Le`, `Cn.Serves` (`Elab/Syntax.lean`); `inferClassVar`, `inferClassVar_sound`, `Prog.ClsVarOk.super_serves`, `Ent.inst_le` (`Elab/Variance.lean`); `Coherent.k1'`, `k5mono`, `fields_serves`, `fields_sub` (`Elab/Hyp.lean`); `closed_unique_common`, `ent_serves` (`Elab/Coherence.lean`); `Target.dictLe`, `dict_transport` (`Elab/Target.lean`, `Elab/T6a.lean`); `Ty.Le.tr`, `Cn.Serves.tr`, `has_dictLe` (`Elab/CoreLaws.lean`, `Elab/CoreDict.lean`); `T6a_safeUse` (`Elab/ClassVariance.lean`) |
| Progress | `progress` (`ProgressMain.lean`) |
| Preservation | `preservation` (`Preservation.lean`); of a configuration: `cstep_typed` (`Soundness.lean`) |
| T1 | `T1` (`Soundness.lean`) |
| T2(a), T2(b) | `T2a`, `T2b`, `T2b_await` (`Effects.lean`) |
| lemma 3.1, T3 | `lemma_3_1`, `T3` (`Generalization.lean`) |
| a polymorphic use; a use of a row-polymorphic function at a row of services; a `_` arm that removes a row variable of errors; a scope that acquires and uses; a generic `let` under a value bound and an instance beyond it, as checks | `Examples.lean` |

## Representation

Terms use **de Bruijn indices** with parallel substitution (`Tm.rename`, `Tm.subst`,
`inst`). Binders that bind several variables at once are common here: a pattern binds
`p.binds` variables, and `let rec`/`fix` bind two. With de Bruijn indices a branch body
is simply under `p.binds` binders, `e[δ]` is `inst δ`, and the substitution lemma is
the usual "a well-typed substitution maps a well-typed term to a well-typed term".
Locally nameless would need opening by a list of fresh names and cofinite
quantification in every binding rule, which costs more without a library.
Typing contexts are lists of schemes, newest variable at index 0; a pattern's `Δ` is
prepended in binding order as monotypes.

Variables of every kind — types, regions, capture rows — are de Bruijn indices too
(`tvar n`), and kinds are not checked; a run-time region `π` is `rg π`. An **atom** is a
variable or a run-time region, and a capture set is a set of atoms (`Atom → Prop`).
`⌈τ⌉` is a capture set, and a substitution `σ : Atom → Ty` maps a set by replacing each
atom `a` with `⌈σ a⌉`; then `⌈τ[σ]⌉ = ⌈τ⌉[σ]` holds by definition of the substitution on
sets (`Ty.reach_substT`). A capture row variable instantiated by `caps C` is the set `C`,
a region variable instantiated by `rg π` is `{π}`, a type variable instantiated by `υ` is
`⌈υ⌉`: one substitution serves all kinds. A type writes a row as a term (`cnil`, `rnm N a`,
`run`, `rless G`, `caps C`, a variable) and a stage as one (`pure`, `rt r e`, `rtob r s e`).
What a row term stands for is a set of elements (`Ty.asRow`): a name at its argument up to
congruence (`Elem.nm N c`, `c : TyClass`), an atom or a row variable `rv a`. In a row of
services the atom `ϱ` is `Scope ϱ`, in a row of errors the atoms bound what the errors reach
(`⌈Errors ε⌉`), so rows are substituted too, the arguments of names included. A row variable
instantiated by a row term `r` is what `r` stands for (obligations and uses do not come in
through a variable), one instantiated by a type variable is that variable, by any other type
the atoms the type reaches. Then the row a type stands for commutes with substitution
(`Ty.asRow_substT`), and `⌈τ⌉` is what `τ`
stands for as atoms and variables (`Ty.reach_asRow`), which keeps `⌈τ[σ]⌉ = ⌈τ⌉[σ]` and
the composition of substitutions with kinds unchecked. A substitution of a term with
run-time forms brings no names into rows (`NoNames`, part of `Fits`): the renaming
`kill`, shifts and the region of a new scope are such, and only source code is
instantiated by rows of names.

Types have no binders; a scheme `⟨k, Θ, τ⟩` binds the indices `0 … k-1` of `τ` and of its
facts `Θ`. Terms carry no types (Curry style), so a type substitution changes the judgment
and not the term; constants carry no instance either, (Const) picks it (`CArg`).
(Let-Gen) types its right-hand side with `Γ`, `Θ` and `Ψ` shifted by `k` (`Ty.up k`) and
the facts of the scheme assumed: the generalized variables are fresh by construction,
which is `ᾱ ∉ ftv(Γ) ∪ ftv(Ψ)` of `Gen` and L2. (Scope) does the same with one variable,
its region `s`, so `s ∉ fr(Γ)`, `s ∉ fr(τ)`, `s ∉ fr(r)` and `s ∉ fr(ε)` hold by
construction; its body has `s : Owner s` and the fact that everything outside outlives
`s`. A step of `scope` substitutes `rg π` for `s` and `own π` for the owner.

Lists inside terms and types are spines, so `Tm` and `Ty` are plain inductive types and
`induction` works on them and on the typing derivation:

- a constructor application `K v₁ … vₙ` is `app (… (app (ctor K) v₁) …) vₙ`, as in `core.md`;
  constructor patterns are spines too (`Pat.app`), and so is a nominal type `T ā`
  (`Ty.tapp`, `Ty.tcon`);
- a record is `rcons ℓ₁ e₁ (… rnil)`, a record type `Ty.rcons ℓ₁ τ₁ (… Ty.rnil)`;
- match and `try` arms are `acons p b rest`, `aguard p g b rest`, ending in `anil`, with
  their own judgment forms `J.alts` and `J.halts` in the same inductive `Typ`.

The judgments use rows as sets, `Elem → Prop`, with variables among their elements; equality
of these rows is extensional, which is `≡` of §1.2. Types cannot hold such sets: an element
keeps a type argument, and `Ty` would contain the subsets of a set that contains `Ty`. So a
type holds the row term, `Ty.Equiv` is a congruence on terms, and a judgment reads a term
through `Ty.asRow` and `Ty.asStage` ([named row elements keep their arguments](../docs/formal/type-congruence.md#named-row-elements-keep-their-arguments)).
Removal is by name: `-S` and the arms and handlers that remove a name remove it at every
argument (`Row.less`, `Row.nameClose`). Every rule types its premises at the stage of its conclusion, and the
subsumption `≤` is folded into the rules whose result may be an arrow or an `Eff`; (Sub)
is then admissible (`Typ.sub`). With (Sub) this is equivalent to the `⊔` form of §2.3,
and inversion stays a plain `cases`. `LeLive.arrow` and `LeLive.eff` compare the use
stages `Stage.use ψ C`, so a qualifier may move into the runtime row of a supertype but
not disappear.

(Lam), (Task) and the fixpoint have no premise on what the body holds: typing by use asks
the qualifier of a function only where it is called, and a closure that holds a
capability without using it needs nothing of it.

A thread steps in `⟨Λ, μ, e⟩`. `Λ` is a list of regions: live or closed, children and
finalizers, both computations. A configuration is a main thread with `Λ` and `μ`, and
`CStep` steps the main thread or a child of a live region.

### Leases

A lease of region `s` over a value of `t` is `Ty.lease s t`, the nominal type `Lease` at
`[s, t]`. Its value is `leaseOf {own = p; val = v}`: the constant `leaseOf`, of arity 2,
applied once to a record of the owner `p` of the region and the value lent. `Lease` has no
constructor (`Sig.lease_free`), patterns see no shape of it (`Ty.Opaque`), and neither
`Sig.hidden` nor variance hides its region (`Sig.lease_hidden`, `Sig.lease_var`). This
encoding bends two invariants the rest of the core keeps. Each lemma that relied on one
takes the lease as its exception:

1. **A value of a nominal type is a constructor spine, unless the type is `Lease`.**
   `canonical_errors` gives a constructor spine or a lease (`Typ.ctor_not_lease` rules out
   a constructor at `Lease`). The exhaustiveness lemmas (`exh_ctors`, `exh_spines`) assume
   a type other than `Lease`.
2. **A constant of arity 2 applied once has a function type, unless it is `leaseOf`.**
   `Const.resKind` gives `leaseOf` the kind of data (`VKind`, `Typ.constApp_kind`).
   `canonical_arrow` excludes `leaseOf` (`Typ.constApp_ne_lease`), and `Tm.FnShape` does
   not count a lease as a function, so no eta expansion stands for one
   (`Sim.head_const_r`, `Sim.head_const_l`).

`leaseGet` gives the value lent at the caller's own type. Lean proves that the lease, and
data that holds it, stays inside the callback and is read only while its region is live. The
value read out is covered by what its type shows, as any value of the core is. The source rule
that keeps the bound on the value itself (regions.md §2.1) is the checker's and the model's.

`leaseGet` reads the fields `own` and `val` of the record the lease holds. Its rule also asks
that the record be a spine of fields (`Tm.DSpine`), which typing gives (`Shp.dspine`). The eta
equivalence relates the right side's `own` field to the left's through it (`Sim.dspine_r`).
Signature elision reads the callback of `useLease` at its stage `run (caps ρ) r`. A value lent
reaches no atom that the elided qualifier counts, as the model's `a^{t}` over a variable `a`
does: `Const.ty_kept` takes that as its hypothesis `hl`.

In the elaboration a variable of a lease used at the type of its value reads it, (Lease) of
`Elab` (`Elab.lease`, `Prog.lease`): the variable elaborates as the program's reader applied to
it. T6(a) covers the rule, and `Formal/Elab/CoreT6a.lean` types `use (λx. x)` in the core at a
reader of the type of `leaseGet`. The scheme generator writes the lease of `ScopedRef.use`,
`Resource.use` and `ScopedCache.use*` (`StdSchemes.lean`).

## Assumptions and simplifications

Each item narrows `core.md` or `regions.md` unless it says otherwise.

1. **Row variables are variables of the scheme.** A scheme abstracts a row variable as
   any other variable, and (Var) instantiates it by a row term; constants are typed
   at any rows (`CArg`). Kinds are not checked. A row variable stands for names, atoms and
   variables, never for obligations; the rows that must be named are what a handler gives when
   its body has obligations (`Row.Named`, item 22). `⌈Errors ε⌉` counts the row
   variables of `ε`, as `regions.md` §2.1 and the checker do (`regions/mod.rs`
   `error_row_captures`): an instance shows what its errors reach, and `⌈·⌉` must commute
   with it, so a closure over an error of an unknown row holds that row. What still keeps a
   region out of an error is (Err-Decl) and (Err-Raise) of `regions.md` §2.5 (`FLICK-E005`),
   of which the model needs only the second (item 19). Nominal types have parameters
   (`Sig.ctor` gives their number); their fields mention only the parameters and may reach
   the owner atom `o` (`Sig.ctor_closed`, `Sig.ctor_reach`), which a capture-row argument of
   the value then shows (`Sig.Holds`); services have no parameters (`Sig.impl_closed`).
   (Let-Sig) is (Let-Gen) or (Let-Mono) with the annotation erased: terms carry no types,
   and the premise `ᾱ ≠ ∅ ⇒ φ₁ = P` is the premise `P` of (Let-Gen). `let rec` is
   monomorphic in its body and its scope (`σ° = τ_f` and `σ = τ_f`). A type can have a
   binder (`Ty.all`), with (∀I) and (∀I-Var) of `core.md` §2.3 as `Typ.allI` and `Typ.allVar`.
   (∀I) takes a value only, and an instance is taken only at a variable (`LeI` in `Typ.var`):
   the checker also takes a pure term against `∀`, which here is `let g = e in f g`. `Le` has
   only reflexivity on a binder, so every other rule keeps its inversion.
2. **Declarations** are a parameter `S : Sig`: constructor ↦ the number of parameters,
   argument types and type name; service ↦ `S.Impl`. An error type `E` is an ADT whose
   constructors are the error's constructors.
3. **`Unit`, `Bool`, `Int`, `String`** are base types with literals (`Lit`), not nominal
   ADTs; `True`/`False` patterns are literal patterns, and so is a string literal. The only
   primitive on them is `Int.eq`, the constant `intEq : Int →P Int →P Bool` with a pure step
   on two literals. A string has no operation in the core: it is a value a program passes
   and matches, as the programs of the model's generator use it (`FormalCert`).
4. **Records are closed with a fixed field order.** No row tail and no equality up to
   permutation: the elaborator is assumed to order labels; (Rec) requires the tail to be a
   record type (`Ty.IsRec`). Record patterns are always open (`{…, ..}`), as in `core.md`.
5. **`Exh` over shapes.** `Exh(τ, Π)` quantifies over `Shp τ v`, the closed values of `τ`
   as far as patterns see them (variables, functions, references, computations,
   capabilities and owners are opaque; a value of `Errors ε` is an error named in `ε`,
   or any value when `ε` has a variable: `Shp.err`, `Shp.errOpen`), not over typed
   values: the typed version would put `Typ` in a negative position of its own
   definition. The fields of a constructor have the types of its declaration, so a field
   of a parameter type is opaque: exhaustiveness through type arguments is not modeled.
   When a typed value has a known outer constructor, `ExhVariant.covers`
   derives `Covers` from coverage of every shape with that head.
   `ExhVariant.inArm` derives the head from a successful match on a
   constructor spine (`KnownVariant.lean`). The source analysis that tracks
   heads and the exhaustiveness algorithm (`exhaust.rs`) are not modeled.
6. **`raise` is `Fail.fail`, and `try_` the handler of the row of errors.** `Fail e` has a
   parameter, and effects here have none, so it is not an element of a row: the second row of
   an arrow stands for it, as in the checker, whose `Fail e` in a row is that row by another
   name. `FailAbort.lean` relates it to `abort`: across frames with no `scope` and no arm of a
   handler between, `raise` and `unw` take the same steps, leave regions and store alone, and
   reach their arm (`fail_reaches_arms`, `abort_reaches_arm`). They differ in that `raise` stops
   at any `try`, and `unw` passes it.
   `raise` is a term former, not a first-class constant; `λx. raise x` recovers the
   constant. It takes `Errors ε` (with stage `R⟨none; ε⟩`) or a value of an error type
   `E ῡ` (with `R⟨none; {E} + ⌈E ῡ⌉⟩`, `Row.err`), which is the `Errors {E ῡ} ≡ E ῡ` of
   §1.5 at the only place the core needs it. (Errors-In) of §2.4, `Typ.errVal`, types any
   term of an error `E ῡ` at the errors of a row that holds it, value or not.
7. **`try` arms** are `x`/`_` at `Errors ε_b` or a constructor pattern `E p̄` at an error
   type `E` without parameters. `H` is a judgment index: each arm without `when` may add
   what it catches (`Catches`): an `x`/`_` arm all of `ε_b`, its row variables and atoms
   too, a constructor arm the name of its error type at every argument. (Handle) uses the value form of the coverage
   premise ([Handle covers only the raised error](../docs/formal/core.md#handle-required-the-whole-error-row-after-a-failed-branch)); what the raised row has besides names is removed by its
   remaining arms or passes to the errors it lets through (`H ∪ ε'`): the arm that removed a row
   variable is an `x`/`_` arm, which matches every value, so no later arm and no re-raise needs
   it.
8. **Services are effects.** A service is an effect whose operations are all `tail`, and
   `S.Impl` the record of functions its root gives. A handler for a record is `T6c_tail`.
   An operation of a service has no errors of its own in `Sig`: one that names some gives a
   `Result` of them, which the call reads, as `core.md` §1.4 says (`T6c_tail_raise`).
9. **Allocation is deterministic:** `Ref.make v` takes `ℓ = μ.length`, `scope` takes
   `π = Λ.length`.
10. **Programs** are closed terms typed in the empty store with no facts; modules
    (`core.md` §2.6, path 4 of `regions.md` §4) are not modeled. `Σ₀` and the bodies of the
    globals of λFlick⁺ are a parameter `root : Roots` with `RootTy`; G3 is the hypothesis of `T1` that `Σ₀` covers the services of the program's
    stage. Progress reports an operation that neither a handler nor `Σ₀` answers
    (`PerformStuck`) instead of assuming G3.
11. **L3** is stated as `ERel`: the hole's services are within those of the context, the
    effects of its handlers and the `Scope π` of its `inside` frames, its errors grow only under
    a `try` frame, and a pure context has a pure hole. Under `K` right-hand sides of
    (Let-Gen) the hole is typed `K` variables deep, with `Ψ` and `Θ` shifted and the facts
    of the schemes assumed, and is pure.
12. **Steps carry labels** (`Lbl`): pure, runtime, or `root S` for an operation answered by
    `Σ₀`; T2(b) is about the `root` labels. `todo → die` is labelled pure, as T2(a) allows
    `die`.
13. **Cell types may be open** ([store types are ungeneralized monotypes](../docs/formal/core.md#a-store-typing-of-closed-types-is-not-preserved)). `Ψ(ℓ)` is a monotype that may mention free type
    variables of the configuration's derivation; (Let-Gen) shifts `Ψ`, so it never
    generalizes them.
14. **T3** is stated as: reachable configurations are typed at the program's type, the
    store typing only grows (a cell keeps its allocation type), and a redex under the
    right-hand side of a (Let-Gen) with `ᾱ ≠ ∅` is pure while the cell types it sees
    avoid `ᾱ` (they are shifted past it, `Ty.Avoids`).
15. **A value bound on a type that is not a variable is read as `⌈υ⌉ ⊆ C`**, not
    `C ∪ regions(υ)`.
16. **Hidden storage is a parameter of kind `CRow`.** The hidden qualifier of data with
    hidden storage is a parameter of kind `CRow` of its type, so (Con) and (Proj) are (App)
    and (Match) at an instance ([Con field premise ignores field qualifier](../docs/formal/regions.md#the-field-premise-of-con-ignores-the-field-qualifier)).
17. **Capabilities and constants.** `H ϱ̄ τ̄` is one family `hnd ϱ` with one region;
    `open_H` takes the owner of its region and nothing else (G6: the region is explicit)
    and registers the use that releases it; `op_H` returns `()`; `cap π` has no index `n`.
    `Fiber.spawn` has no supervisor and returns `()`: there is no `join`. A finalizer runs as a
    child once the body of its region is finished and the earlier children are, the last
    one first; the region closes when none is left. Closing waits for every child.
18. **Facts are not chained.** `Θ ⊢ k ≥ ϱ` is reflexive or a fact; a scope gives one fact
    for everything outside it, which is what transitivity would derive for a body
    (`regions.md` §2.4, rules 1 and 2). A run-time configuration is typed with the
    facts of the order of creation (`Facts.age`: a region outlives every region created
    after it); (Inside) adds its own facts about `π`, which name only older regions.
19. **(Err-Raise) is checked where errors leave a scope**: the error row of the body of
    `scope` does not mention its region by construction. The stricter rule of the spec
    (also for errors caught inside) is not needed by the model; (Err-Decl) is not either,
    since a row of errors carries what its errors reach.
20. **Regions not yet created are renamed away in every step.** A derivation may name
    a region before it exists (the type of a hole is chosen by it). Each step renames
    the derivation by `kill |Λ|`, which sends regions `≥ |Λ|` to `Unit`; this fits the
    term because a configuration writes only regions that exist (`CfgBelow`). Then a new
    scope gets a region no type mentions, and (Inside) has its freshness premise
    `π ∉ fr(τ) ∪ fr(ε)`. Hence T1 and T3 assume of the program that it writes no
    run-time region and that its type and stage name none (`hp`, `ht`, `hφ`): true of
    every program, which has no run-time forms; T2 assumes the same of its configuration
    (`hb`, `hΨ`). T1 is stated with two blocked outcomes: a finished region body
    waiting for a child (deadlock freedom is λRT's), and a step that needs a region
    that is not live; `T1_regions` drops the second by T4′.
21. **`⊢ Λ` is an invariant with ghost data.** `LNest` relates a configuration to the
    ancestors `anc π` of each region and the thread `home π` of the `inside π` form; T4′
    needs no other change to the model. `inside` forms stand only where the term
    evaluates, so a step neither copies nor drops one, and only `scope` and closing change
    them. What a thread names is not bounded, as typing by use gives up T4.2; T4.1 and
    T4.3 follow from the stage of the redex instead: every region atom of the stage of a
    hole is the thread's or a frame's, and so live (`hole_atm`, `LNest.atm_live`).
22. **Obligations of handlers (regions.md §2.7) are row elements.** `Provided {S} ϱ` is
    an element `ob S ϱ` of a row of services, and `Provided r ϱ` over a row variable `r`
    an element `obv r ϱ`, which a substitution turns into the obligations of what `r` stands
    for; `Fiber.spawn` and `Scope.add_finalizer` put one for each service and each row
    variable of the work into the stage of the call (`Row.obs`). A
    handler in a program binds no region variable: an obligation about a region
    created in its body is discharged at the end of that region (`Row.disch`, the second
    case of §2.7, `S` or `r` coming from outside it), and one that reaches the handler of
    `S` is rejected, which is the first case. Which effects an instance of a row
    variable gives is unknown there, so a handler rejects `obv r ϱ` too (`Stage.ObOut`). An
    obligation not discharged stays in the row of the stage and of the arrows that carry it,
    which is the deferred element and the given `Provided` of a signature. At run time a
    handler discharges an obligation about its effect when its region is older (`Row.hP`).
23. **Two kinds of dead constructor.** (Branch-GADT) is dead when no unifier of what the
    constructor builds with the matched type keeps the regions the body writes, so that a
    dead branch stays dead under the substitutions of the regions around it (`kill`, scopes),
    which may move the regions it does not write; its body keeps only its free variables and
    locations within the context. `Exh` leaves out a constructor when no instance at all
    unifies, regions included (`Sig.Builds`): such a constructor builds no value of the type.
    The second notion is weaker on purpose; the two agree in the checker, which refines no
    region (`Unsupported(Region)`).

- **`Σ₀` answers only `tail` operations.** An effect with an operation that is not `tail` has
  `impl` `Errors ∅`, which has no value, so `Σ₀` gives it nothing (`Sig.op_impl`,
  `root_answers`).
- **A child keeps the handlers older than its owner.** `flick-model` keeps every handler around
  the registration; here `withs` leaves out one younger than the owner, whose region may close
  while the child runs and whose arms it could not use (`T4'`). Nothing observes the difference
  in a typed program: the obligation of the work keeps such an effect out of its row
  (`kid_dropped`).
- **A child or a finalizer runs only `tail` arms.** An `abort` or `control` operation whose
  nearest handler is one a child keeps is stuck at that frame (`Frame.handles`, `KeptStuck`), an
  outcome of a child in `T1` and `T1_regions`; it leaves the row of the work as an operation
  the handler answers does, and no rule of this calculus rejects it; the checker rejects
  both `control` and `abort` there (`classes/detached.rs`, `Detached r`), and `flick-model`
  matches `Frame.handles` by going stuck on non-`tail` operations to a kept handler. Every other
  operation of a child is answered, by a handler it keeps or by `Σ₀` (`T1_regions`).
- **A signal may end a child.** An arm of a kept handler that raises lets the rest of the child
  go, closing its regions, and the child ends as a signal, not as `raise v`: the core drops
  how a child ends either way.
- **A root's function has no row.** `Sig.op_field` types the field of the record `Σ₀` gives for
  an operation at `→R⟨∅;∅⟩`: an operation has the row of its effect only (`Const.ty`), and what an
  arm needs is in the stage of its handler. A root that needs a service is a handler over it.
- **A layer in the core is a known one.** `chain` expands `succeed` and `merge`. `Layer.effect`,
  a build's scope and memoization are the library's, stated of λRT (`Formal/RT/`, R6).
- **A handler's body has no obligation about its effect** (`Stage.ObOut`), nor over a row variable,
  which an instance could make its effect: the first case of `regions.md` §2.7, as for `provide`.
- **The arms for errors of a handler** are a `try` around it: errors pass `hdl`.
- **Lazy cells.** `Lazy ρ ε τ` has the hidden qualifier `C` of its initializer, as `Eff`, and
  no subtyping. (T-Lazy) has no premise `NoControl ρ`, as `spawn` has no premise `Detached ρ`:
  the checker checks both (`classes/detached.rs`), allowing `abort` inside a `lazy` initializer
  (which runs synchronously in the forcing fiber) while rejecting `control`. The store gives a cell the type `lazyCell ρ ε τ C`, which no value
  has, so a `Ref` operation never writes a cell, and holds its state as a term that is no
  value: `Pending e` is `lazy e`, `Running` is `anil`, `Done o` is `await o` with `o` one of
  `v`, `raise v`, `todo` (`Tm.IsCell`). `Ref.get` of a cell is a defect (`refGetCell`), and so
  is a force of a cell that is neither pending nor settled (`forceRunning`), a running one or
  one that holds no lazy; neither happens in a program, but `progress` holds without a typed
  store. A defect ends the thread (`Step.todo`), so `settle ℓ die` is that step through the
  frame. `raise` and `unw` leave `settle ℓ` by steps of their own (`Frame.isCtl`): an error is
  recorded, a signal passes and leaves the cell running. The outcome is written only into a
  running cell (`settleCell`), which is the state of the cell at every `settle ℓ` a program
  reaches, so `Lazy.L2` holds of every typed configuration. Elision (`Ty.elide`) leaves a lazy
  type as it is. The relation of `Formal/Elab` keeps the outer form of a cell (`BNoCell`):
  no base pair has it on either side.

## Findings

Mechanizing the core found these errors in the calculus; each is fixed in the document
that states the rule.

- [a partial constructor application is a value](../docs/formal/core.md#a-partial-constructor-application-is-a-value): a partially applied constructor is a value, and L1 for an arrow type
  has to list it (`Value.ctorApp`, `canonical_arrow`).
- [Handle covers only the raised error](../docs/formal/core.md#handle-required-the-whole-error-row-after-a-failed-branch): (Handle) asked for the whole row `ε_b ⊆ H + ε'`, which a failed arm
  breaks; it asks for the error of the value only, as `flick-model` does.
- [store types are ungeneralized monotypes](../docs/formal/core.md#a-store-typing-of-closed-types-is-not-preserved): closed cell types and a fixed program type cannot both hold; cell types
  are monotypes with possibly free variables, and `Gen` excludes `ftv(Ψ)`.
- [Spawn bounds everything the task holds](../docs/formal/regions.md#spawn-bounds-everything-the-task-holds): (Spawn) bounded only the hidden qualifier `C` of the child; the child
  also holds what its result shows. The premise is `Outlives (C ∪ ⌈a⌉) ϱ` (`Const.ok`);
  the checker checks it (`regions.md` §6).
- [the most general unifier is not kept by substitution](../docs/formal/core.md#the-most-general-unifier-is-not-kept-by-substitution): an arm of a GADT typed only under the most general unifier
  cannot be typed again after a type substitution, as rows and captures are sets in the core;
  the rule takes every unifier, and the checker's form is derived (`Typ.aref`, `Typ.aref_mgu`).
- [a dead branch keeps no typing of its body](../docs/formal/core.md#a-dead-branch-keeps-no-typing-of-its-body): a typing of a dead arm under some instance does not survive
  type substitution; the rule takes the free variables and locations of the body instead.
- [a handler that waited for its body to unwind was typable and stuck](../docs/formal/core.md#a-handler-that-waited-for-its-body-to-unwind-was-typable-and-stuck):
  a bare signal could pass the frame that waited for it; the signal holds what the handler
  runs and the handler's cell types it (`unw p ℓ a`, `RHead.hwithCatch`, `Caught`).
- [what a resumed body gives back enters the scopes of the arm](../docs/formal/core.md#what-a-resumed-body-gives-back-enters-the-scopes-of-the-arm):
  a value moves into a deeper place; the handler's types name only regions older than it
  (`HCell`, `old_move`).
- [Lam and Task count runtime forms](../docs/formal/regions.md#lam-and-task-count-runtime-forms): the premise of (Lam)/(Task) of the capture discipline had to count the
  run-time regions and cell types written in the body, or L4 failed for
  `λx. (λy. ()) (cap π n)`; typing by use has neither the premise nor L4.

## λRT and T5

`Formal/RT/` is a model of its own: it imports nothing from the core above, and the core
is a parameter of it.

| `runtime.md` | Lean |
| - | - |
| §1.1 reasons, causes | `Reason`, `Cause` (`RT/Cause.lean`) |
| §2.1 `nub`, `⊕`, `⧺` | `nub`, `comb`, `++` (`RT/Cause.lean`) |
| §2.2 normal form, laws, `head`; Go's tree | `NF`, `head`, `head_comb`, `CTree` (`RT/Cause.lean`) |
| R8 | `R8` (`RT/Cause.lean`) |
| §2.3 `dies`, `elect`, `recover` | `dies`, `elect`, `recover`, `recover_die`, `head_elect` (`RT/Recover.lean`) |
| §2.4 I_ε and what keeps it | `Iε`, `Iε_comb`, `Iε_append`, `Iε_close`, `Iε_keep` (`RT/Recover.lean`) |
| R5 | `R5` (`RT/Recover.lean`) |
| §1.2–§1.4 fibers, owners, configurations, run-time forms | `Fiber`, `Code`, `Frame`, `Owner`, `Phase`, `Conf` (`RT/Config.lean`) |
| the core, a parameter | `Core`, `Act` (`RT/Config.lean`) |
| what the libraries decide | `Lib` (`RT/Config.lean`) |
| §3.1–§3.6 steps | `Local` (`RT/Local.lean`), `Step` (`RT/Step.lean`), `Steps`, `Reach` (`RT/Reach.lean`) |
| §3.3 C0–C6 | `Step.close`, `.hookCode`, `.hookStop`, `.stopDone`, `.kids`, `.kidsDone`, `.fins`, `.finCode`, `.finObs`, `.finObsLast`, `.closed`, `.absorbH`, `.absorbF` |
| §5 G7(a)–(g) but (c), G8, G9 | `Hyp` (`RT/Hyp.lean`) |
| invariants of reachable configurations | `Inv`, `Inv.step`, `Inv.reach` (`RT/Inv.lean`, `RT/Reach.lean`) |
| I1 | `Inv.stJ` and `Good` of `close`, `fins`, `closed` (`RT/Inv.lean`) |
| I2 | `Inv.empty` and `Good` of `spawn`, `fin`, `gkid`, `branch` |
| I3 | `Inv.spawnJ` |
| I5 | `Iε_comb`, `Iε_append`, `Iε_close`, `Iε_keep` (`RT/Recover.lean`) |
| R1, R2, R3, R4 | `R1`–`R4`, `Inv.r1`–`Inv.r4`, `Inv.r4_closed`, `parResult_keeps` (`RT/Props.lean`) |
| the sketch of R3: who waits for a running fiber | `Guard`, `Inv.noRun` (`RT/Inv.lean`, `RT/NoRun.lean`) |
| §3.5 memo maps, `build`, observers, of the library, as `Formal/RT/` is a model of its own | `Memo`, `Ent`, `lookup`, `Step.provide`, `.provHit`, `.provBuild`, `.buildOk`, `.buildFail`, `.finObs`, `.finObsLast` |
| I6 | `Inv6.obsIn`, `Good6` of `release` (`RT/Layers.lean`) |
| R6; its premise from [provide services must not outlive their layer](../docs/formal/runtime.md#a-provide-service-outlives-the-release-of-its-layer) | `R6`, `Good6`, `GoodUse` (`RT/Layers.lean`, `RT/T5.lean`); `G11` (`RT/Hyp.lean`) |
| §3.7, R7 | `Step.modify`, `cell`, `R7` (`RT/RefLin.lean`) |
| `lazy.md` §5, R9; §6, O2a and O3 of the protocol | `LSt`, `LEv`, `LStep`, `LReach`, `LInv`, `R9`, `LReach.got`, `R9_again`, `R9_owner` (`RT/LazyCell.lean`) |
| `lazy.md` §6, O2b | `OnceAt`, `OnceAt.tr_subst`, `Steps.let_val`, `lzOnce` (`LetMut/LazyOnce.lean`) |
| T5 | `T5` (`RT/T5.lean`) |

Simplifications of the cause algebra:

1. `≈` is equality of reasons (`DecidableEq V`). A thrown `Error`, compared by identity in
   Effect, is a value of `V` that carries its identity.
2. A row `ε` and `· ⊢ v : Errors ε` are a predicate `Has : V → Prop`; the premise of (Try)
   is `Covers`. R5 is about one `recover`, as the sketch in §6 is; that the core's (Try)
   gives `Covers` is `T1` of the core development.
3. `pretty` and `report` (§2.5) are not defined: they read `Cause V`, a list, so the third
   part of R8 holds by their type. (Seq=Par) is `CTree.reasons`, where both node kinds are `⊕`.

Simplifications of λRT:

1. **The core is a parameter.** A fiber's code is a term of any type with a labelled
   transition relation `Core.step`; a label says what the code asks of the runtime, and
   `Core.plug` hands the result back. Every theorem holds for every core.
2. **Handles can be forged.** An action names owners, fibers and groups by number, and the
   rules check only their states (`spawn` needs `open`, and so on). So I4, which needs G6,
   is not modelled; R1–R4 do not use it. R3 is proved from `Guard` instead: a child is in
   `K`, a watcher in `W`, a group's child in an open group or one its owner's closing waits
   for, a branch in a `par` frame of a running fiber whose current owner, below that frame,
   started it (`Inv.noRun` is the induction of the sketch).
3. **No mask.** An interruption is delivered at any point of user code and of the waits that
   are interruption points (`Code.IntPoint`); a closing, a watcher's wait and a combinator's
   wait are not. That is more interleavings than §3.2, so safety carries over; G7(c) is about
   when an interruption arrives and is not needed. Requests to stop (Int-Req, C2, a group's
   hook, `parallel` stopping its branches) arrive at any time (`Step.req`): that they are
   sent is liveness.
4. **The closing** is run by the fiber that ran the body, through a `closing π` frame; its
   phase is in the owner (`Phase`). `hooks true` is both the hooks added since C1 ([hooks added during closing still run](../docs/formal/runtime.md#a-closing-hook-added-after-c1-does-not-run)) and
   C4: it runs hooks until `H = ∅` and then waits for `P = ∅` ([hooks added while foreign calls settle run](../docs/formal/runtime.md#a-hook-added-during-c4-does-not-run)).
5. **Groups**: the hook `stop γ` closes the group; `FiberSet.make` in an owner past (C5)
   gives a closed group; `join` of a group is not modelled.
6. **Combinators**: only `parallel`. `race_*` and `timeout` wait the same way and differ in
   the result, which R3 does not see; the result of `parallel` takes the first failure in
   input order rather than in the order of ending.
7. The flag `sd` of `Failure c sd` is not modelled; the root owner never closes, and the
   runner reading `D` is outside the model (R4 shows `c_g ∈ D`).
8. One counter gives fresh fibers, owners, finalizers, Promises, groups and maps; finalizer
   ids follow registration, so R2's "reverse order of addition" is "decreasing ids".
9. A Promise settles at any time with any outcome. Go puts a call into `P` only after it is
   interrupted (§1.3); the model does it at the call, as JS does.
10. A memo map is forked by every `provide`, and a layer is built in the map of the
    `provide` that asked for it, reading the maps of the enclosing ones (§3.5).
11. **R6** is stated over the journal. (a) A map builds a layer again only after its earlier
    build of that layer was released (`Good6` of `build`): within one execution of the
    outer `provide`, whose owner observes the build until its own (C5), that is "at most
    once". (b) A build is released only after every consumer's observer ran (`Good6` of
    `release`). (c) No service is used after its build is released (`GoodUse`), under G11.
    `G11` is about the answering entry only: `Act.use π` names the owner whose handler answers
    the operation, and at such a step `π` is live. A child may carry
    an entry of a closed `provide` that it never asks ([the answering provide must be live](../docs/formal/runtime.md#the-provide-liveness-premise-is-stronger-than-typing-gives)). The core development gives it as the third conjunct of `T4'`: the
    region `q` that `handlerOf E Ef o` finds for an operation is `Live`.
    A layer's build code runs in the providing fiber with the area `σ` as current owner; a
    failed build closes `σ` and makes the `provide` fail.
12. **R7** is `Hist GoodRef`: each `Ref.modify ℓ` read the value of the latest `make` or
    `modify` of `ℓ` (`cell`), and the memory is the replay of the journal. Allocation is
    deterministic, as in the core development.
13. **R9** is a property of the protocol of one lazy cell (`LStep`), each step atomic, as
    `Ref.modify` is: `Step` and `Inv` have no lazy cell, and `T5` does not include it. A
    running cell keeps its initializer, which the reset of (d) gives back; an attempt is cached
    only with an outcome without an interruption (`Cached`). Which code a fiber runs, and that
    a woken waiter forces again, are not modelled: a waiter that retries forces from the pending
    cell, and the first such force starts attempt `n + 1`.

## Elaboration and T6

`Formal/Elab/` proves T6 of [`docs/formal/elaboration.md`](../docs/formal/elaboration.md).
Its abstract part imports nothing from the core: λFlick⁺ is the structure `Target`, whose
typing, laws and run are fields, and T6(a) and T6(b) hold for every `Target`. The `Core*`
modules instantiate `Target` with the core of `Formal/`, so T6 goes through the core with
regions ([elaboration preserves captures and regions](../docs/formal/elaboration.md#t6a-without-captures-does-not-carry-over-to-the-core-with-regions)): λFlick⁺ is that core plus nominal dictionary records
`D_C ā` with `∀`-fields ([dictionaries need polymorphic fields](../docs/formal/elaboration.md#dictionaries-need-polymorphic-fields-and-higher-rank-parameters)), and qualifiers enter the elaboration source
and `Target`, typed by use as in the core. See [The core as the target](#the-core-as-the-target).

| `elaboration.md` | Lean |
| - | - |
| §1.1 classes, instances; §2.1 superclass slots | `Prog`, `Inst`, `Prog.super` (`Elab/Syntax.lean`) |
| §2.2 dictionary terms `d` | `Dict`, `apps`, `Dict.subst` (`Elab/Syntax.lean`) |
| §2.3 `Δ*`, (Given), (Prim), (Struct), (Inst) | `Clo`, `Ent` (`Elab/Syntax.lean`) |
| §4.1 K1–K8 | `Coherent` (`Elab/Hyp.lean`) |
| §4.2 `≈` | `Eqv` (`Elab/Syntax.lean`) |
| Lemma 6.1, Lemma 6.2, T6(b) | `lemma_6_1`, `lemma_6_2`, `T6b` (`Elab/Coherence.lean`) |
| §1.1 method schemes | `Scheme`, `Prog.methods` (`Elab/Syntax.lean`) |
| §2.2, §2.4 `Γ; Δ ⊢ e : τ ! φ ⇝ e'`: (Var-Dict), (Method), (Let-Sig-Dict) | `Exp`, `Tm`, `Elab` (`Elab/Source.lean`) |
| value bounds of a scheme and (Inst) at a use ([value bounds in the core](../docs/formal/regions.md#value-bounds-in-the-core)) | `Scheme.bd`, `Bound.subst`, `Bounds.Hold` (`Elab/Syntax.lean`, `Elab/Source.lean`); `TSch.bd` and the laws `var`, `const`, `meth` (`Elab/Target.lean`); in the core the facts `trB`, `trBd`, `trFacts`, `trB_var` (`Facts.bnd`), `trBd_holds` (`Elab/CoreTy.lean`), `holds_trS`, `holds_trBd`, `BdClosed`, `Real.const`, `Real.meth` (`Elab/CoreLaws.lean`), `has_meth` (`Elab/CoreDict.lean`) |
| §0.1, §2.1 λFlick⁺, `D_Q`, `⟦σ⟧`, `⊢⁺` | `TTy`, `TSch`, `Scheme.tr`, `Target` (`Elab/Target.lean`) |
| `Δ ⊩ Q ⇝ d ⇒ ⟦Δ⟧ ⊢⁺ d : D_Q`; T6(a) | `ent_typed`, `T6a` (`Elab/T6a.lean`) |
| §3.1 `do` | `Stmt`, `Sugar.desugarDo`, `DoOk`, `do_elab`, `T6a_do` (`Elab/Sugar.lean`, `Elab/DoNotation.lean`) |
| §3.2 `for`, §3.3 `?`, §3.4 blocks | `Clause`, `Sugar.gen`, `Sugar.loop`, `GenOk`, `LoopOk`, `forSeq_elab`, `forList_elab`, `loop_elab`, `tryResult_elab`, `tryOption_elab`, `seqUnit_elab`, `T6a_sugar` (`Elab/Sugar.lean`, `Elab/Comprehension.lean`) |
| §1.4 sections: holes of one owner, nested owners, barriers, `elabSec`; index order, repeated binders, hygiene, typing at `a₁ →P … →φ r`, made as a λ | `HExp`, `HExp.fill`, `elabSec`, `bareSec`, `rightSec`, `leftSec`, `fill_hole`, `fill_hole_inj`, `fill_var`, `fill_free`, `fill_sec_free`, `fill_plain_free`, `HExp.WellFormed.arity`, `curryAt`, `elab_lams_at`, `elab_section`, `elab_section_lam`, `bareSec_eq`, `rightSec_eq`, `leftSec_eq` (`Elab/Sections.lean`) |
| §1.5 canonical rewrites: strict descent in cost, a fixed point, witnesses and their preconditions | `Cost.Lt`, `Cost.wf`, `Rewriting`, `Rewriting.wf`, `Rewriting.settle`, `Rewriting.settle_normal`, `Rewriting.settle_idem`, `Rewriting.settle_equiv`, `Witness`, `Witness.Safe`, `Witness.desugars`, `unsafe_rejected`, `unsafe_runs_early` (`Elab/Canonical.lean`) |
| §1.5 a safe reference or partial application, whose callee is a variable or a value of the core, is contextually equivalent to its function | `Equiv.eta` (`Equiv/Eta.lean`); the pairs `Sim.etaA`, `Sim.etaC` (`Equiv/Sim.lean`), `RJ.unEta` (`Equiv/EtaBase.lean`); the typing invariant `Tm.EtaInv`, `Typ.etaInv` (`Equiv/EtaBase.lean`, `Equiv/EtaTyped.lean`) |
| §1.5 a reference to a top-level function, whose body is a value, is contextually equivalent to its function | `Equiv.eta_glob` (`Equiv/EtaGlob.lean`); inlining a global, `Tm.inl`, `Typ.inl`, `Ends.inl` (`Equiv/Inline.lean`); the pairs `Sim.globA`, `Sim.globC` (`Equiv/Sim.lean`) |
| §1.5 a partial application `g a` of a top-level function of two parameters to a value is contextually equivalent to its function | `Equiv.eta_glob_app` (`Equiv/EtaGlob.lean`); the pairs `Sim.betaA`, `Sim.betaC`, `Sim.etaRA`, `Sim.etaRC` (`Equiv/Sim.lean`), `Act.betaA` (`Equiv/ActDef.lean`) |
| §1.5 an unapplied method of an instance without premises, whose field is a value, is contextually equivalent to its function | `Equiv.eta_meth`, `Tm.unproj`, `Unproj`, `Typ.unproj`, `Ends.unproj` (`Equiv/EtaMeth.lean`); the pairs `Sim.projA`, `Sim.projC` (`Equiv/Sim.lean`), `Act.projA` (`Equiv/ActDef.lean`) |
| §1.5 an unapplied method of an instance with premises, whose arguments are instance dictionaries and whose field is a value, is contextually equivalent to its function | `Equiv.eta_meth_inst`, `tr_meth_inst`, `InstDict`, `EtaHolds.steps` (`Equiv/EtaInst.lean`); `DStep`, `DStep.sim`, `DStep.typ` (`Equiv/DStep.lean`); the pairs `Sim.betaA`, `Sim.betaC` (`Equiv/Sim.lean`) |
| §1.5 a reference to a top-level value whose body runs purely to a value, initialized once, is contextually equivalent to its function; a program ends as its copy whose references read that value | `Equiv.eta_glob_init`, `Equiv.Ends.init`, `Prog.init`, `RootTy.init`, `PSteps.src`, `EtaHolds.glob_init` (`Equiv/Init.lean`); `Gives` (`Equiv/Gives.lean`); the pairs `Sim.globA`, `Sim.globC` (`Equiv/Sim.lean`), the thread state `Run` (`Equiv/Thread.lean`), `run_sim` (`Equiv/ThreadSim.lean`), `RJ.gives` (`Equiv/CatchUp.lean`) |
| §1.5 an unapplied method of an instance without premises, whose field runs purely to a value, is contextually equivalent to its function | `Equiv.eta_meth_init`, `Unproj.run`, `proj_run_typ`, `EtaHolds.meth_init` (`Equiv/EtaInit.lean`); `Typ.strengthen`, `Typ.renameF` (`WeakenFree.lean`); the pairs `Sim.projA`, `Sim.projC` (`Equiv/Sim.lean`), `Act.projA` (`Equiv/ActDef.lean`) |
| §1.5 a method reached through a superclass slot of a closed dictionary term of instance and structural globals, whose method is a value, is contextually equivalent to its function; not a dictionary parameter, which a context may bind to a record whose slot runs forever | `Equiv.eta_meth_super`, `Equiv.eta_meth_dict`, `tr_meth_super`, `DictTm`, `Ready`, `DictTm.ready` (`Equiv/EtaSuper.lean`); `DStep.inField`, `Tm.putField`, `Sim.putField` (`Equiv/DStep.lean`) |
| Prelude methods and constants of Γ₀ the sugar uses | `Sugar` (`Elab/Sugar.lean`); the schemes of the exports of the language package's `Prelude` and `Flick.Seq` (`Elab/PreludeSchemes.lean`), and of `std`'s `Seq`, `Option`, `Result` and `List`, which no rule names (`Elab/StdSchemes.lean`), generated from the checker, those the model cannot write listed as skipped with a reason, none today ([Prelude scheme generator with skip list](../docs/formal/elaboration.md#the-scheme-generator-translated-only-the-sugar-names), [the constants of `for` are the language's](../docs/formal/elaboration.md#the-constants-of-for-were-the-librarys)) |
| "≈ gives the same result" | the hypothesis `Sim` (`Elab/Hyp.lean`); from the steps of a target `Target.sim` (`Elab/Run.lean`), then `T6b_target` (`Elab/Close.lean`) |
| §2.4 (Con-Dict), (Case-Dict): constructors with dictionaries, arms that bind them as givens, refined by the most general unifier or dropped | `Ctor`, `Prog.ctors`, `Ty.tcon` (`Elab/Syntax.lean`); `Eqs`, `Unify`, `Clash` (`Elab/Unify.lean`); `Exp.con`, `Exp.caseK`, `Tm.caseK`, `armS`, `armΔ`, `Elab.con`, `Elab.caseK`, `Elab.caseKDead` (`Elab/Source.lean`); the laws `con`, `caseK`, `caseKDead`, `armT` (`Elab/Target.lean`); `Elab.dbelow` (`Elab/T6a.lean`) |
| the refinement in the core: a derivation is the most general unifier there too, `Clash` leaves none | `CUnif`, `Unify.sound`, `Unify.most`, `Unify.unifies`, `Clash.none` (`Elab/CoreUnify.lean`) |
| constructors and arms in the core: the dictionaries first, then the fields; an arm closed by `θ`, `ρ` ([typed before the closing](../docs/formal/elaboration.md#closing-the-premises-of-a-refined-arm-needs-its-typing-before-the-closing)) | `Real.ctor`, `Real.ctor_holds`, `Real.con_inj` (`Elab/CoreLaws.lean`); `aγ`, `aδ`, `Tr.con`, `Tr.caseK` (`Elab/CoreTr.lean`); `has_con`, `cunif_of`, `has_caseKDead` (`Elab/CoreArm.lean`); `Tr.dsubst` (`Elab/CoreDSubst.lean`); `canonC`, `ent_core`, `closed_dict` (`Elab/CoreCase.lean`); `armτ`, `has_caseK` (`Elab/CoreCaseK.lean`) |
| §0.1 `⟦·⟧` into the core with regions: types, stages with rows, schemes | `Names`, `trT`, `trTT`, `trD`, `trS`, `trStage`, `trT_arr`, `Stage.qual`, `trT_subst`, `trStage_subst`, `trT_reach` (`Elab/CoreTy.lean`) |
| §0.1 elaborated terms in the core | `Tr`, `TrD`, `Corr`, `Tr.free`, `corr_held` (`Elab/CoreTr.lean`) |
| §0.1 λFlick⁺ as `Target`, the declarations of the program in `Σ` | `Real`, `Has`, the laws `has_*` (`Elab/CoreLaws.lean`, `Elab/CoreDict.lean`), `typingTarget` (`Elab/CoreT6a.lean`) |
| T6(a) for the core | `T6a_core`, `T6a_closed`, `T6a_do_core`, `T6a_sugar_core` (`Elab/CoreT6a.lean`) |
| §2.1–§2.3 quantified constraint dictionaries `∀ᾱ. D_{P̄} →P D_H` in the core — superclass slots and first-class quantified parameters in signatures and instance contexts (`lamsC`/`appsC`, transitive projection, beta-reduction) | `quantSuperScheme`, `lamsC_pure_typ`, `quantSuper_dcons`, `appsC_typ`, `quantSuper_elim`, `quantSuper_transitive`, `quantSuper_eval`, `quantParam_intro`, `quantParam_elim`, `quantParam_transitive`, `quantParam_eval` (`Elab/QuantSuper.lean`) |
| §4.1–§4.2 quantified superclass entailment coherence (conservative extension of `Coherence.lean`): binders/α-renaming, substitution, transitive `QClo`/`QCloQ`, strict overlap rejection (`StrictQEnt`), non-circularity, slot transport, diamond equivalence, extended `T6b`, λFlick⁺ `QRealRun` operational soundness, witness and separation counterexamples | `QSpec`, `SuperDecl`, `QDict`, `QPath`, `QClo`, `QCloQ`, `QEnt`, `StrictQEnt`, `StrictQuantOk`, `QRed`, `QNormal`, `QEqv` (`Elab/Quant/{Syntax,Rel}.lean`); `QDict.subst_liftD_dinst`, `QPath.toLam_eqv`, `QRedStar.toQEqv`, `Ent.toQEnt`, `Eqv.toQEqv` (`Elab/Quant/{Subst,DictSubst}.lean`); `NamedQSpec.alphaRename_toQSpec`, `QSpec.AlphaEquiv.*` (`Elab/Quant/Alpha.lean`); `QCoherent`, `Coherent.toQCoherent` (`Elab/Quant/{Hyp,HypEmbed}.lean`); `qent_serves`, `qclo_rep`, `qcloQ_rep`, `qclosed_unique_common` (`Elab/Quant/{EntServes,CoherenceBase}.lean`); `qslot_ok`, `no_cyclic_superclass`, `no_self_quant_premise`, `no_circular_instance_slots`, `strict_rejects_*`, `qlemma_6_1`, `qlemma_6_1_strict`, `qlemma_6_2`, `qdiamond_equiv`, `qdiamond_equiv_strict`, `T6b_quant`, `T6b_quant_strict` (`Elab/Quant/{SlotOk,Coherence}.lean`); `QRealRun`, `qent_eval`, `qeqv_sem`, `qdiamond_eval_eq` (`Elab/Quant/CoreSem.lean`); `witness_QCoherent`, `witness_*`, `open_diamond_normal_forms_distinct`, `alpha_equiv_without_coherence_not_eqv` (`Elab/Quant/Witness*.lean`, re-exported by `Elab/QuantCoherence.lean`) |
| §4.3 held and rank-2 quantified constraints: rank-2 premises, quantified instance contexts, held assumptions, the strict relation with `FLICK-T115`, dictionary values, evaluation, coinductive relatedness, coherence, exact equality without lambdas | `QSpec2`, `HF`, `HG`, `HInst`, `HProg`, `HPath`, `HClo`, `HCloQ`, `HEnt`, `StrictHEnt`, `StrictHEnt.held_alone` (`Elab/QuantHeld/{Syntax,Ent}.lean`); `SV`, `SVClose`, `HEnt.sv`, `SV.beta` (`Elab/QuantHeld/Value.lean`); `HCoherent` (`Elab/QuantHeld/Hyp.lean`); `Ev`, `Evaluates`, `Ev.sv` (`Elab/QuantHeld/Eval.lean`); `Obs`, `Rel`, `Rel.unfold`, `sv_rel`, `held_value`, `held_coherent`, `HSim`, `T6b_held`, `T6b_held_strict` (`Elab/QuantHeld/Bisim.lean`); `HProg.plainPart`, `HEnt.toPlain`, `held_exact`, `held_exact_sem`, `held_exact_strict` (`Elab/QuantHeld/Exact.lean`, re-exported by `Elab/QuantHeldCoherence.lean`) |
| an elaboration with its premises closed by `θ`, `ρ` ([dictionaries typed closed in the run target](../docs/formal/elaboration.md#typing-the-whole-term-does-not-type-its-dictionaries-in-the-empty-context)) | `T6a_close`, `ent_close`, `closed_typed`, `Tm.Skel`, `fill_dsubst` (`Elab/Close.lean`); `Tm.dsubst`, `Tm.DB`, `Tm.dsubst_congr` (`Elab/Source.lean`); `lift_inst`, `up_lift`, `Prog.ConstsClosed`, `Prog.CtorsClosed` (`Elab/CloseTy.lean`); `Cn.Ground` (`Elab/Syntax.lean`) |
| the hypotheses of T6 hold together: a witness program | `P`, `S`, `N`, `Sg`, `root`, `coherent`, `real`, `rootTy`, `realRun`, `witness_T6a`, `witness_T6a_do`, `witness_T6b`, `witness_T6b_example`, `witness_T6b_closed`, `witness_T6b_open` (`Elab/Witness/`, `T6b.lean`), `consts_closed` (`Consts.lean`); the bodies `seqFlatMap`, `seqEach`, `seqToList`, `iterL` (`Seq.lean`), `uncB`, `frBody`, `eqRec` (`Unc.lean`); arms for every constructor are exhaustive, `exh_ctors` (`Elab/Exh.lean`) |
| the lazy `Monad Eff` in the core ([Prelude schemes translated with CRow qualifiers](../docs/formal/elaboration.md#value-qualifiers-in-prelude-schemes)), `Eff q b` with the field `eff ∅ ∅ b {q}` | `effT`, `effField`, `effPure`, `effMap2`, `effBind`, `typ_effPure_tr`, `typ_effMap2_tr`, `typ_effBind_tr` (`Elab/LazyEff.lean`) |
| the run of dictionaries in the core: closed derivations evaluate, `≈` keeps values | `RealRun`, `ent_eval`, `eqv_sem` (`Elab/CoreDictSem.lean`); `Eval`, `SemEq` (`Elab/CoreEval.lean`); `PStep`, `decomp_eq` (`Decomp.lean`) |
| λFlick⁺ as `Target` with the run of the core: `Rel`, `load_rel`, `step_rel`, `final_rel`; T6(b) for the core | `Cg`, `DP`, `CfgR` (`Elab/CoreCg*.lean`, `Elab/CoreRel.lean`); `phead_sim`, `rhead_sim`, `thread_sim`, `cstep_sim`, `final_sim` (`Elab/CoreHead.lean`, `Elab/CoreStep.lean`, `Elab/CoreSim.lean`); `DSim`, `eqv_dsim`, `DTyp`, `dsim_cg` (`Elab/CoreLoad.lean`); `trE`, `RHas`, `runTarget`, `T6b_core` (`Elab/CoreRun.lean`) |

Simplifications:

1. Constraint types are first-order terms with binary application. K1 is semantic: heads
   that some substitutions make equal belong to one instance, which is what a failed
   first-order unification says.
2. (Improve) gives no dictionary, so `Ent` starts from improved constraints; K2 and K3 only
   make improvement order-independent and are not fields. K4 gives K1 for the whole program,
   which `Coherent` assumes directly. K8 makes premise names fresh; premises here are
   numbered.
3. K5 is a well-founded transitive order `lt` with the instance context, a superclass and
   a record's field below the constraint, plus "the variables of the context are in the head".
4. (Struct) and (Prim) are black boxes: `fields` and `prims`, which commute with
   substitution; K6 keeps the compiler's classes apart from the program's instances.
5. An expression is a skeleton with dictionary holes all under one `Δ`; `Sim` says filling
   them with `≈` dictionaries gives the same result. A hole under a `λδ̄` of (Let-Sig-Dict)
   sees a longer `Δ`; T6(b) over two whole `Elab` derivations, which may also pick different
   types, is not stated.
6. The source of T6(a) has variables, methods, constants of Γ₀ (`Prog.consts`, with the
   dictionaries of their schemes, as (Var-Dict)), application, `λ` over a monotype, `let`
   without generalization, `let` with a signature, `if` and a `match` on `Option`; no
   constructors or other `match`. A parameter can have the type `∀ᾱ. τ` (`Ty.all`): a lambda or a
   variable of a scheme with no dictionaries is its argument (`Elab.allLam`, `Elab.allVar`), and a
   variable gives its instances (`Elab.varAll`). Its types are the first-order
   `Ty` with the arrow `a →φ^q b` (`Ty.arr`, [source arrow is a separate type form](../docs/formal/elaboration.md#the-source-arrow-was-a-reserved-constructor)), whose qualifier is a capture row
   written as a type (a variable, `cnil`, `cun`); `Bool` and `Option` are reserved
   constructors (`boolTy`, `optTy`). Typing is by use: (App) of a runtime arrow asks its
   stage to keep the qualifier live (`Stage.Keeps`), and (Lam) and (Let-Sig-Dict) ask
   nothing of what a closure holds; qualifiers match exactly, there is no (≤-Cap). (Sub) is kept for stages only: a value has any stage, an application,
   a `let` and a `match` run at one stage `φ`, the arrow applied and the right side of a
   `let` at `ψ ⊑ φ` ([constrained let keeps the right-hand side effect](../docs/formal/elaboration.md#let-sig-dict-lost-the-effect-of-the-right-hand-side)). A term at `P` elaborates at any stage (`Elab.anyStage`), and
   renaming term variables keeps an elaboration (`Elab.rename`, weakening `Elab.shift`).
7. `Target` is an interface, not λFlick⁺: its types are monotypes, stage arrows and `D_Q`,
   a context entry is `∀ᾱ. t`, and a `∀`-field of `D_Q` shows only through the law `meth`
   (projection with instantiation). Constants of Γ₀ are typed by their schemes (`const`).
   Arrows carry qualifiers: `app` has the use premise of the source, and the arrows of
   methods, constants, instances and `struct_C` need nothing live (`cnil`), so the `q` of
   their schemes is never read.
   The types of instances (`inst`: `I : ∀β̄. D_ctx →P
   D_head`, by (Instance) of §2.5 and K7) and of (Struct)/(Prim) dictionaries are laws.
   `lamD l` binds `l` premises at once, the `i`-th argument being the premise `i`;
   λFlick⁺ curries it. The core instance proves each law from its own typing
   ([below](#the-core-instance-of-target)).
8. The run of the target is `Target.St`, `load`, `Step` and `obs`; a skeleton is a `Tm` with
   holes `hole i` and the type and stage of its fillings, and its result is the set of observations of the terminating runs of the
   filled term (divergence is not compared). `Sim` follows by induction on the run from
   three fields, which the core instance proves with its relation `Rel`
   ([below](#the-run-rel-and-sim)):
   `load_rel` (two closed fillings of a skeleton typed at one type, by `≈` dictionaries typed
   in the holes, load to related states), `step_rel` (a step of one side is matched by zero or more steps of the other:
   evaluating `(I d̄).$slotᵢ` and `sᵢ[δ̄ := d̄]` takes different numbers of steps) and
   `final_rel` (a result of one side is reached by the other). Only typed dictionaries
   evaluate, so `Sim` and `T6b` speak of fillings with `Exprs.Ok`, for a target the typing
   of the filled skeleton and of the dictionaries in its holes; `T6b_target` takes the first
   for both fillings and derives the second from the closed derivations (`closed_typed`).
9. The sugar (§3) desugars into `Exp`; `Sugar` names the Prelude methods (`flat_map`,
   `map2`, `pure`, `nothing`, `iter`) and the constants of Γ₀ with their schemes, as
   hypotheses on the program. The schemes of the Prelude names are generated from the
   checker (`PreludeSchemes.lean`), with the rows of their arrows: `->{r; e}` is the stage
   `R r e` and its row variables are binders of the scheme (`traverse`, `Seq.each_effect`). A
   row is a type: a variable, `cnil`, the row `{t}` of one service or error type `t` with
   constructor `c` (`rnm c t`) or a union `ρ₁ + ρ₂` (`run`), so `timeout` is at
   `R r ({TimeoutError} + e)`; a row may be the argument of a type (`FieldCodec (rd + r) a`,
   `Exit e a`), which the model writes as data. `pair`, `unc n` and `each_P` have no Prelude name and are
   written in `Sugar.lean`. `from_result : ∀e a. Result (Errors e) a →R⟨∅; e⟩ a` is the
   generated scheme, and `e?` takes it at the row of errors of `e` (`tryResult_elab`, at the
   stage `R⟨∅; ε⟩`): its `raise` of `Errors e` adds the atom `e` to the row, which the stage
   gives (simplification 10). Simplification 16 extends to the Prelude ([Prelude schemes translated with CRow qualifiers](../docs/formal/elaboration.md#value-qualifiers-in-prelude-schemes)): a type with
   hidden storage (`Eff`, `Seq`) and the variable of a class over containers take the
   qualifier of the value as a first argument of kind `CRow`, `(T ā)^q ↦ T q ā` (`appQ`), and
   data without storage drops it. That argument is invariant, so a qualifier the caller
   supplies is a variable of the scheme, a result shows what the arguments it holds reach
   (`flat_map : (a →^c m e b) →P (m d a →^(c ∪ e) m ((c ∪ e) ∪ d) b)`, `bindTy`), and
   a block of `do` or `for … yield` has the row its desugaring shows (`∃q` in `do_elab`,
   `gen_elab`, `T6a_do`). A value bound `a^c` on a variable of the scheme is the bound `(a, c)` of
   the scheme (`Scheme.bd`), checked at each instance (`Bounds.Hold` in `Elab.var`, `Elab.meth`,
   `Elab.const`) and a fact of the scheme in the core (`trB`, `trS`, [value bounds in the
   core](../docs/formal/regions.md#value-bounds-in-the-core)). A lambda of the sugar has the qualifier `cnil`: what it holds is
   not asked. The checker's rules are the judgements `DoOk`, `GenOk` and
   `LoopOk`; `?` and `s; rest` are premises of their lemmas. Patterns are variables (and `_`):
   a refutable pattern needs `match`, which the source lacks. The values of a group
   `p₁ <- e₁ and … and pₙ <- eₙ` form a left-nested tuple built by `map2 pair`, and
   `λ(p₁, …, pₙ). e` is `unc n (λp₁ … pₙ. e)` with a constant `unc n` per arity; the checker
   uses flat tuples with the same curried patterns. The clauses of `for … yield` run at `P`
   (Sync calls are not modelled) and the loop of `for … do` at its stage, with the constant
   `Seq.each_P` at `P` and, at every `R r e`, the generated `Flick.Seq.each_loop : ∀a r e c d. (a →R⟨r;e⟩^c Unit) →P
   (Seq d a →R⟨Live c + r; e⟩ Unit)`, `Flick.Seq.each_effect` read as the checker's loop reads it, its
   body live and nothing of the source; (App) of `Source.lean` applies the later stage
   `R⟨Live ∅ + r; e⟩` at `R⟨r; e⟩` (`Stage.Applies`) ([for-do loops elaborate to Seq.each per stage](../docs/formal/elaboration.md#the-loop-rule-l-was-missing)). Each source of `for` goes through `iter` ([for sources elaborate through iter](../docs/formal/elaboration.md#g-elaborated-the-for-source-without-iter)). Only the
   last step of `?` on an `Option` is modelled, `let y = e? in b` ⇝ `match`; the A-normal
   form before it is not.
10. The core instance. `⟦R r e⟧ = rt ⟦r⟧ (⟦e⟧ + ⌈⟦e⟧⌉ + Errors ⟦e⟧)`, a stage term (`trStageT`,
    `errT`; `trStage` is what it stands for): a row of the source is a type, and `⟦r⟧` is a row
    term of the core: a row variable `var n` is the variable `n`, `cnil` the empty row,
    `rnm c t` the element `rnm (N.con c) ⟦t⟧`, the name `N.con c` at the argument `⟦t⟧` with the
    atoms of `⌈⟦t⟧⌉`, and `run r r'` the union of `⟦r⟧` and `⟦r'⟧`. The atoms `⌈⟦e⟧⌉` bound
    what the errors of `e` reach (`errRow`), and the element `Errors ⟦e⟧` (`Names.errors`) is
    the error `from_result` raises: a raised `Errors e`, data of the nominal type `Errors e`,
    reaches the variable `e`. An earlier instance put every error name in the row
    (`allNames`). A substitution maps a name at an argument to the name at the substituted
    argument, so the set of every name at every argument is not kept by one; the row now
    names the errors of `e` and `Errors ⟦e⟧` only. The source compares stages
    by equality and its `⌈·⌉` counts the variables of the rows of an arrow, so the qualifier
    of a translated `R r e` arrow counts them too (`Stage.qual`); a `P` arrow translates as
    before (`trT_arr`). A substitution acts on the rows of a stage, and `T6a_close` closes the
    stage with the types (`φθ`). `Bool` is `base bool`, `Int` (`con 4`) is `base int`, other
    constructors are ADTs named by `Names.con`. `Real` is a hypothesis on the core's signature, not on the
    bodies of the globals (`RootTy`, part of the run). A class has a record type for each number of
    parameters (`Names.cls C n`), because the law `slot` holds for any constraint `q`;
    `Prog.super` pads missing parameters with `con 0`, and so does the slot's field. A method
    field binds the method's own variables first (`rot`) and needs the method scheme closed.
    `struct_C` and `prim_p` are families over the record type and the constraint, so their
    dictionary terms carry them, `Dict.strct C τ` and `Dict.prim p q`, and the translation
    `Tr` picks the global `N.strct C τ` (`N.prim p q`) from the term ([structural dictionaries are type-indexed families](../docs/formal/elaboration.md#structural-and-primitive-dictionaries-are-families-indexed-by-type), [structural dictionary terms carry their type](../docs/formal/elaboration.md#the-structural-dictionary-term-carries-its-type)). The laws
    `strct` and `prim` type them at any instance `θ` of the type, `struct_C^τ : D_{C τ₁θ} →P …
    →P D_{C τθ}` and `prim_q : D_{qθ}`: the global has a closed scheme and the run erases the
    type, and closing premises by types needs it ([structural dictionaries typed at any type instance](../docs/formal/elaboration.md#structural-dictionaries-were-typed-only-at-their-own-record-type)). `if` is `match c with true → a | _ → b`, and `match e with None → n |
    Some y → s` is `match e with Some y → s | _ → n`, exhaustive by `_` without declaring
    `None`. `typingTarget` has an empty run; `runTarget` has the run of the core,
    and its `Has` adds to the core's typing the typing `DTyp` of the dictionaries of the term
    by the laws (`RHas`, [dictionaries typed closed in the run target](../docs/formal/elaboration.md#typing-the-whole-term-does-not-type-its-dictionaries-in-the-empty-context)).
11. The hypotheses are satisfiable (`Elab/Witness/`): one program meets `Real`, `RealRun`,
    `RootTy`, `Coherent` and `Sugar` at once, with `Eq` on `Int` and structural on a record,
    the lazy `Monad Eff` ([Prelude schemes translated with CRow qualifiers](../docs/formal/elaboration.md#value-qualifiers-in-prelude-schemes)), an eager `Option` monad `OptQ q a` and `Iterable` of
    `ListQ q a` (data without storage gets a phantom `CRow` parameter as an instance of a class
    over containers). Every global has a body typed by the rules of the core, none is `todo`;
    the bodies are honest but narrower than the checker's in two places. `Seq q a` is an
    eager list `SNil | SCons a (Seq q a)` with a phantom `q`: `Seq.flat_map`, `each_φ`,
    `to_list` and `iter` are fixpoints over it, and the laziness of the checker's `Seq` is not
    modelled (T6 needs only the types of [Prelude schemes translated with CRow qualifiers](../docs/formal/elaboration.md#value-qualifiers-in-prelude-schemes), and the witness has no infinite or effectful
    sequence). `Rec` has one field, so the `&&` of the structural `eq` over its fields is one
    comparison by the slot dictionary `D_{Eq Int}`. `eq` on `Int` is the constant `intEq`, and `unc n` is
    built by a Lean function of `n` and typed by induction. A match has one arm per
    constructor and no `_` (`exh_ctors`, `Exh.lean`), also in the lazy `Monad Eff`.


### The core as the target

#### Captures in `Elab` and `Target`

- **Types** (`Elab/Syntax.lean`). `Ty` has `arr (φ : Stage) (a b q : Ty)`, `cnil` and
  `cun (q q' : Ty)` ([source arrow is a separate type form](../docs/formal/elaboration.md#the-source-arrow-was-a-reserved-constructor)); `Stage` is `P` or `R r e` with the rows
  written as types, mutual with `Ty` (`Ty.ind` is its induction): a row of services or errors
  is a variable, `cnil`, a named element `rnm c t` or a union `run r r'`, compared by equality. The qualifier `q` is a capture row written
  as a type: a variable, `cnil`, or a union. Substitution is structural, so `DecidableEq`,
  `Ty.agree_of_eq` and K1 work without semantic sets. `Ty.reach` is the occurrence of a
  variable: `⌈var n⌉ = {n}`, `⌈con⌉ = ⌈cnil⌉ = ∅`, `⌈rnm c t⌉ = ⌈t⌉`, `⌈app⌉ = ⌈cun⌉ = ⌈run⌉ = ∪` and
  `⌈arr φ a b q⌉ = ⌈a⌉ ∪ ⌈b⌉ ∪ ⌈q⌉` with the variables of the rows of `φ`. Capture and row variables are ordinary variables, so
  (Var), (Method) and (Const) instantiate them through `ts` with no new rule. Schemes
  have no `Outlives` facts: `⟦·⟧` drops `Fiber.Outlives` (§2.1).
- **Schemes.** `Scheme` has `q : Ty`, the qualifier of its dictionary arrows
  ([dictionary arrows carry the let qualifier](../docs/formal/elaboration.md#the-dictionary-function-of-let-sig-dict-holds-what-the-right-hand-side-holds)); `Scheme.subst` lifts `q` like `ty`. The `q` of methods and of
  `Prog.consts` is never read: the laws `meth` and `const` use `cnil`, so `Prog` needs no
  well-formedness hypothesis for it. `Scheme.reach` is the reach of `Scheme.tr s` below its
  `k` binders, so it equals the core's `Scheme.reach` of the translation.
- **Judgement** (`Elab/Source.lean`). `Exp.Free` and `Tm.Free` are the free term variables.
  `Ty.Shown t n` is a variable a translated value of `t` reaches, without the rows of the
  stages of its arrows; `Ty.Keeps r n` says the row `r` keeps `n` live (an index of a named
  element, as `Scope s` keeps `s`, or a capture row written in the row, as `Live q`), and
  `Stage.Keeps φ q` that the row of services of `φ` keeps every variable `q` shows.
  - (App) has the premise `ψ = P ∨ ψ = φ ∧ φ.Keeps q` of the arrow `a →ψ^q b` it applies.
  - (Lam) and (Let-Sig-Dict) have no premise on what the closure holds.
  - There is no (≤-Cap) in the source: qualifiers match exactly. This is a simplification;
    T6(a) does not need completeness.
- **`Target`.** `TTy.arr φ a b q`. `dicts q qs t` puts `q` on every dictionary arrow, and
  `Scheme.tr s = ⟨s.k, dicts s.q s.ctx (.mono s.ty)⟩`.
  - The `app` law has the use premise of (App); `lam` and `lamD` have none on what the
    body holds.
  - `meth`, `const`, `inst`, `strct` and `prim` use `q = cnil`.
  - The `Rel` fields take typing premises, because the run of the core relates closed typed
    terms. `load_rel` takes the typings of two fillings of a skeleton and of the dictionaries
    in its holes. `Exprs` has `Ok`, and `Sim` and `T6b` speak only of fillings with `Ok`. A
    skeleton of `Target.exprs` is `Tm × TTy × Stage`, `Ok` is the typing of the filled
    skeleton and of the dictionaries in its holes, and `T6b_target` gives it for both
    fillings. `step_rel` and `final_rel` take none: `Rel` carries them.

#### Dictionary records in the core

λFlick⁺ is the core of `Formal/` with dictionary records and globals; T1–T3, T4′ and
`T1_regions` hold for it with the same statements, `RootTy` covering the globals. Four choices
keep the proofs of the core: projection is the core's `proj`, globals are a term form, fields
are schemes, and fields need not be values.

- **Type.** `Ty.dict c args` is `D_C ā` with `args = Ty.spine ā`, a `tapp` spine on
  `rnil`; `⌈dict c args⌉ = ∅` (§0.1), `substT` is structural (`Ty.spine_substT`,
  `Ty.spine_inj`, `DictOps.lean`).
- **Signature.** `Sig.dict c = some (k, fs)`: `k` class parameters and fields
  `(label, s)` with a scheme `s` whose type is over `s.k + k` variables, its own binders
  first (`dict_closed`); `Sig.glob g` is the closed scheme of a global (`glob_closed`).
  A field scheme may have facts, as a (Let-Gen) scheme; the elaboration gives none.
- **Terms.** `Tm.drec c r` with `r` an `rcons` spine is a value (`Value.drec`) and has
  no frame. Projection is `proj e l`: `Tm.field` reads through `drec`, so the existing
  pure step `proj v l → w` serves both. Fields are any pure terms without run-time
  forms; they need not be values, so slot fields may be globals (`glob I`) or let-bound
  variables, and `let s̄ = slots in drec …` is not required.
- **Typing** (`Rules.lean`). A judgment form `J.dfs fs` types the spine field by field:
  `Typ.dcons` types a field at its scheme as (Let-Gen) types its right-hand side, at `P`.
  `Typ.drec`: `S.dict c = some (k, fs)`, `us.length = k`, the spine at
  `fs` instantiated by `us` and `r.NoIns`; conclusion `drec c r : dict c ūs` at any
  stage. `Typ.dproj`:
  `e : dict c ūs`, `fs.lookup l = some s`, and (Var) at the instantiated scheme of
  `s`: `ts`, its facts, `LeLive`. `Typ.glob` is (Var) at `S.glob g`.
- **Globals.** `Tm.glob g` steps to its body in a pure step, `Step.glob`, with label
  `pure`. The bodies are a table next to `Σ₀`: `root : Roots` has `svc` (`Σ₀`) and
  `glob`. `RootTy` has `glob` (a body is closed source code without any `Site` and is
  typed at the scheme of its global) and `globs` (each declared global has a body).
  Instance bodies refer to other instances by name, so their typing is not circular.
  A global is not a constant: every constant is a value (`Value.const`), and a value
  must not step.
- **Proofs.** The `drec` and `dcons` cases are those of `letGen` (`TySubstBase.lean`:
  `Typ.drec_substT`, `Typ.dcons_substT`, `Typ.dproj_at`, `Typ.glob_substT`); a
  dictionary is canonical (`canonical_dict`), and its declared fields are there
  (`Typ.dfs_field`, `dict_field` with `Typ.instantiate`, `DictCanon.lean`); a global
  steps to a body typed by `Typ.instantiate` (`glob_preservation`); Progress takes
  `RootTy` for `globs`. `Value.field` takes the record typing, since a field of a
  dictionary need not be a value. `Examples.lean` projects a polymorphic method.
- **Lazy instances.** Fields are typed at their schemes exactly, and a dictionary holds
  nothing, so a lazy instance whose method result holds its continuation (`Monad (Eff r e)`)
  is typed in the core iff its method scheme shows that: the core has (≤-Cap) on arrows and
  `Eff`, but no `τ^q` on other types. The `CRow` parameter of simplification 16 is how the
  schemes show it ([Prelude schemes translated with CRow qualifiers](../docs/formal/elaboration.md#value-qualifiers-in-prelude-schemes); see the core instance below).
- **Higher rank** ([a polymorphic parameter has no constraint in the model](../docs/formal/elaboration.md#a-polymorphic-parameter-has-no-constraint-in-the-model)). `elaboration.md` §0.1 also allows a
  constraint on a `∀` in an arrow parameter; `Ty.all` holds no dictionary, so the model has `∀`
  with constraints in dictionary fields only.

#### The core instance of `Target`

`typingTarget` is the typing of the core with dictionary records as the laws of
`Target`; `T6a_core`, `T6a_do_core` and `T6a_sugar_core` are T6(a) and its sugar forms
for the core, as instances of `T6a`, `T6a_do` and `T6a_sugar`.

- **Types** (`CoreTy.lean`). `var ↦ tvar`, `app ↦ tapp`, `Bool ↦ base bool`,
  other constructors `↦ adt (N.con c)`, `arr φ a b q ↦ arrow ⟦a⟧ ⟦φ⟧ ⟦b⟧ ⌈⟦q⟧⌉` (at `R r e` with
  the variables of the rows), `cnil ↦ caps ∅`, `cun ↦ caps (∪)`,
  `rnm c t ↦ rnm (N.con c) ⟦t⟧`, `run r r' ↦ run ⟦r⟧ ⟦r'⟧`, row terms of the core;
  `⟦R r e⟧ = rt ⟦r⟧ (errT ⟦e⟧)`, `errT t = t + caps ⌈t⌉ + Errors t` (simplification 10).
  `trT_subst`/`trTT_subst`/`trS_subst` and `trT_reach` are the two commutations. The
  names of the core are a parameter `Names`, not a fixed encoding.
  `D_{C τ̄} ↦ dict (N.cls C |τ̄|) ⟦τ̄⟧`: the class name carries the number of parameters,
  because the law `slot` holds for any `q` and `Typ.dproj` needs `|τ̄| = k`.
- **Terms** (`CoreTr.lean`). `struct_C` and `prim_p` are families over the record type and
  the constraint (`struct_C : D_{C τ₁} →P … →P D_{C τ}` for each `τ`). The dictionary terms
  `Dict.strct C τ` and `Dict.prim p q` carry them ([structural dictionaries are type-indexed families](../docs/formal/elaboration.md#structural-and-primitive-dictionaries-are-families-indexed-by-type),
  [structural dictionary terms carry their type](../docs/formal/elaboration.md#the-structural-dictionary-term-carries-its-type)), so `Tr N γ δ e e'` is a function of the term: `meth`/`slot ↦ proj`,
  `inst`/`const ↦ glob`, `lamD l ↦ λ^l` (`lamsC`, the premise `k < l` at `l - 1 - k`, `dext`).
  `ite ↦ match c with true → a | _ → b` and `caseOpt ↦ match e with Some y → s | _ → n`:
  the last arm `_` makes `Covers` immediate, and `None` need not be declared.
- **Typing.** `Has Γ Δ e t φ := ∀ Ψ Θ Γc γ δ, Corr Γc Γ Δ γ δ → ∃ e', Tr γ δ e e' ∧
  Typ S Ψ Θ Γc e' (.ex ⟦t⟧ ⟦φ⟧)`. `Corr` says `Γc[γ x]? = ⟦Γ[x]?⟧` and
  `Γc[δ k]? = D_{Δ[k]?}`, `none` included.
- **Hypotheses** (`Real`), on the signature only: a record type per class and
  number of parameters with its slots (`N.slot i : D_{Sᵢ}`, `Prog.super` of `⟨C, vars n⟩`),
  for the class's own parameters a field per method at its scheme with the own variables
  first (`rot`) and the facts of its value bounds, the method scheme and its bounds closed
  (`BdClosed`) and `s.ctx = ⟨C, vars p⟩ :: rest`; the closed
  schemes of the globals of instances (`instTy`), constants (with the facts of their value
  bounds, `trBd`), structural and primitive dictionaries; `Some : ∀a. a → Option a`. The bodies of the globals (`RootTy`) and the
  slot fields of `struct_C` ([structural slot equals structural superclass dictionary](../docs/formal/elaboration.md#equivalence-did-not-relate-structural-slots-to-superclass-dictionaries)) are about the run: `RealRun` and
  `RootTy` below.
- **The laws** (`CoreLaws.lean`, `CoreDict.lean`), each one rule of the core:
  `var`, `dvar` — `Typ.var`; `const`, `inst`, `strct`, `prim` — `Typ.glob` (`has_glob`,
  `trTT_inst`), whose facts hold by the premise on the value bounds (`holds_trS`,
  `holds_trBd`; `has_meth` for a field); `app`, `dapp`, `dap` — `Typ.app`; `lam` — `Typ.lam`; `lamD` — `Typ.lam`
  `l` times (`lams_typ`); `let_` — `Typ.letGen` with `Φ` the facts of the value bounds (`trFacts`), and `Typ.let_` when `k = 0`
  and the right side runs at `φ`; `meth`, `slot` — `Typ.dproj` (`rot_inst`); `ite`,
  `caseOpt` — `Typ.match_`.
- **Two targets.** `typingTarget` has an empty run (`Rel = True`, no steps): T6(a) reads
  no run. `runTarget` has the run of the core with the same laws.
- **No value qualifier on other types.** `τ^q` on types other than arrows and `Eff` is not
  in the core: it would be a new type former with its use stage in `LeLive`, and every case
  analysis on `Ty` and `LeLive` would change (substitution, `⌈·⌉`, canonical forms, shapes
  and patterns, preservation and T4′). Instead the hidden qualifier of `Eff` and
  `Seq` is a parameter of kind `CRow` of the type (simplification 16), the schemes of
  `Sugar` show it (`elaboration.md` gives the translation of the checker's schemes,
  [Prelude schemes translated with CRow qualifiers](../docs/formal/elaboration.md#value-qualifiers-in-prelude-schemes)), and a lazy body is `MkEff (task …)` of the nominal type `Eff q b`
  with the field `eff ∅ ∅ b {q}`: `typ_effPure_tr`, `typ_effMap2_tr` and `typ_effBind_tr`
  (`LazyEff.lean`) derive the bodies of `Monad Eff` at the schemes of `Sugar` with the class
  variable `Eff`.

#### The run: `Rel` and `Sim`

- **States.** `St := Cfg`, `load e := ⟨[], [], tr e⟩`, `Step := ∃ l, CStep root l`.
  `Obs := Lit`, observed when the main thread is a literal (ground observation).
- **Two properties of the model the run needs.** `Dict.strct C τ` and `Dict.prim p q` carry
  the type ([structural dictionary terms carry their type](../docs/formal/elaboration.md#the-structural-dictionary-term-carries-its-type)): a record type that the type of the whole term does not
  show is free, so a `Tr` that chose the structural (primitive) global by the type could run
  different globals for two `≈` terms. `Tr` is a function, and `≈` has
  `struct_C^τ ≈ struct_C^{τθ}`, `prim_q ≈ prim_{qθ}` (the run erases the type). The slot
  rules of `≈` take closed derivations, as `slot_ok` uses them ([slot equivalence over closed derivations only](../docs/formal/elaboration.md#slot-rules-of-equivalence-take-closed-derivations)):
  slot rules that drop arguments the slot does not mention make `≈` lose results, and the
  induction on `≈` ("≈ dictionaries give one value") breaks at `trans`.
- **The run of dictionaries.**
  - The core (`Decomp.lean`, `Closed.lean`, `SubstComp.lean`): `Redex`, `frame_inj`,
    `decomp_eq` (a term has one ordered decomposition `plug E r` with a redex `r`),
    `decomp_frame`; `PStep`, a pure step of one thread that reads neither the store nor
    the regions (`PHead` or a global), deterministic (`PStep.det`), and `PStep.step` into
    `Step`; `Tm.subst_fix`, `Tm.rename_fix` (a closed term is fixed); the four fusion laws
    `Tm.rename_rename`, `Tm.subst_rename`, `Tm.rename_subst`, `Tm.subst_subst`.
  - `CoreEval.lean`: `Eval root a v` (pure steps to a value), `SemEq` (same values),
    `Eval.det`, `Eval.of_step`, `eval_frame` (a frame is evaluated after its hole),
    `appsC`, `lamsC_subst`, `beta_chain` (`λ^n. D` applied to evaluated arguments is `D`
    with their values).
  - `CoreDictRun.lean`, `CoreDictSem.lean`: `trDt` (the translation of a dictionary,
    `TrD.eq`); `RealRun P N root`, the bodies of the dictionary globals (an instance is
    `λ^l. drec …` with the slot `N.slot i` the translation of `slots[i]`, `struct_C^τ` has
    the slot `struct_S^τ (δ̄.$slotᵢ)`, a primitive one is a value, `N.strct C (τθ)` and
    `N.strct C τ` have one body); `ent_eval` (a closed derivation evaluates, without any
    slot projection, so no induction on K5 is needed); `trDt_sem` (the values of a
    translated dictionary depend only on the values of its variables); **`eqv_sem`**: `≈`
    dictionaries have the same values, for every term, typed or not.
- **Alternatives that fail.** Inert dictionaries, where projection unfolds one slot, need
  Church–Rosser and standardisation of slot rewriting under call-by-value. A `Rel` built
  from translations of `Eqv` pairs is not a simulation: through `trans` a pair may hold a
  junk dictionary that is stuck. Choosing a typed translation in `load` is unsound.
- **`Rel`.**
  - `Cg B x a b` (`CoreCg.lean`): the congruence on core terms generated by base pairs `B`,
    one rule per term former. It has an index: inside a `drec` (down the spine and through
    `app` and `rcons`) no base pair may stand at the top, because `matchP` inspects the
    fields of a record without evaluating them (`rfield`); a value has no base pair at the
    top anyway, so it moves to either index (`Cg.value`). Closed base pairs make `Cg`
    closed under renaming and substitution (`Cg.rename`, `Cg.subst`, pointwise `SubR`).
  - No catching up: the left side of a base pair is never a value (`BNoVal`), so a value is
    related only to a value of the same shape (`Cg.value`), and the other side never has to
    evaluate a dictionary before the same rule applies. When the left side of a pair becomes
    a value, the right side reaches that value at once (`DP.step`), and the pair is gone.
  - The operations of the steps on related values (`CoreCgOps.lean`): `field`, `matchP`,
    `Final`; related contexts
    (`CoreCgFrames.lean`): `FrR`, plugging, order, and `Cg.decomp`, a
    related term around a hole is a base pair at some frame or the same frames around a
    related hole.
  - `DP S root a b` (`CoreRel.lean`), the base pairs: `a` is not a value and is typed in the
    empty context at the pure stage, `b` is closed, `SemEq root a b`. The typing of the core,
    not a syntactic class of dictionary terms, gives the open point: a step whose redex lies
    inside `a` is a `PStep` of `a` (`dp_calm`: a pure term has no runtime redex, `ask`,
    registration or `raise`), and a `PStep` keeps the typing (`pstep_typed`, with `RootTy`).
    No hypothesis on `Names` is needed.
  - `CfgR B`: related main threads, stores pointwise, regions pointwise (`RgR`: one `live`
    flag, related children and finalizers), with `RgR.setKid`.
- **The target with the run.**
  - `step_rel` (`CoreHead.lean`, `CoreStep.lean`, `CoreSim.lean`). For one thread
    (`thread_sim`): `Cg.decomp` at the redex of each `Step` rule; a base pair around it is
    `dp_calm` and `DP.step`, and the other side waits or reaches the value of the pair by pure
    steps (`inside_sim`); otherwise the hole is related by a congruence rule, and the other
    side takes the same `PHead` (`phead_sim`), `RHead` (`rhead_sim`, with the store and the
    regions) or `Step` rule. `cstep_sim` lifts it to `CStep.main` and `CStep.kid`; pure steps
    of a child are steps of the configuration (`kid_star`). `final_sim`: the result is the
    literal of the main thread (`obsC`), and a literal is related only to itself.
  - `load_rel` (`CoreLoad.lean`, `CoreRun.lean`). `≈` also relates open dictionaries (under a
    `λδ̄`), through `trans` and junk terms. Its congruence closure of closed pairs `DSim` is
    transitive, so `Eqv ⇒ DSim` (`eqv_dsim`) once the slots of an instance name only its
    premises (`SlotsBelow`); the bodies of the instances are closed, so `RootTy` and
    `RealRun` give it (`slots_below`, [equivalence as closure of closed pairs](../docs/formal/elaboration.md#equivalence-relates-open-dictionaries)). A closed pair of typed
    dictionaries is a base pair `DP`: `eqv_sem` gives `SemEq`, and `DTyp` the core's typing
    at the pure stage (`DTy.core`). Two fillings of one skeleton differ only in the holes, so
    the rest of the two terms is related by `Cg.refl` and needs no typing (`fill_cg`); a closed
    dead arm may hold dictionaries without one ([the dictionaries of a closed dead arm](../docs/formal/elaboration.md#the-dictionaries-of-a-closed-dead-arm-need-not-be-typed)). `trE` is the
    function `Tr` is (`Tr.eq`); `load e = ⟨[], [], trE id id e⟩`.
  - The typing of the core of the whole term does not show its dictionaries in the empty
    context, so `runTarget` types terms with `RHas`, the core's `Has` together with `DTyp`
    of a dictionary term; the laws of `Target` give both
    ([dictionaries typed closed in the run target](../docs/formal/elaboration.md#typing-the-whole-term-does-not-type-its-dictionaries-in-the-empty-context)). Closing the premises of an elaboration gives `RHas` of the
    closed filling (`T6a_close`).
  - `runTarget hR hRun hroot : Target P` with `Real`, `RealRun` and `RootTy`; `T6b_core` is
    `T6b_target` for it: T6(b) for the core with its run, without the hypothesis `Sim`
    ([no base pairs inside dictionary records](../docs/formal/elaboration.md#record-patterns-read-dictionary-fields-without-evaluating-them)).

### The witness

`Formal/Elab/Witness/` is one program that meets every hypothesis of `T6a_core` and
`T6b_core` (simplification 11): `Eq` (an instance on `Int`, structural on a record),
`Applicative`/`Monad` of the lazy `Eff` and of an eager `OptQ`, `Alternative OptQ`,
`Iterable ListQ` and all of `Sugar`, with `Coherent` (`coherent`), `Real` (`real`), the
bodies of the globals (`rootTy`, `realRun`) and the constants of `Γ₀` closed
(`consts_closed`). Its own schemes are written with `bindTy`, `map2Ty` and `eachSch`, and `S`
equates them with the generated ones of `PreludeSchemes.lean` by `rfl`.

- `witness_T6a`, `witness_T6a_do` and `witness_T6b` (`Witness/Main.lean`) are `T6a_core`,
  `T6a_do_core` and `T6b_core` with every hypothesis discharged; `do { x <- pure (); pure x }`
  desugars and elaborates over `Eff` and over `OptQ` and is typed in the core (`do_eff`,
  `do_opt`).
- `witness_T6b_example` (`Witness/T6b.lean`) is that block over `Eff` under the premise
  `Monad Eff` closed by the instance `I2`, with `Applicative Eff` for `pure` from the instance
  `I1` in one filling and from the slot of `Monad Eff` in the other. Both typings `RHas` are
  proved by the laws of `runTarget` (`has_do`), and the observations of the runs are equal.
  It has no premises.
- `witness_T6b_closed` is T6(b) for any two elaborations of one source term in the empty
  contexts (`Δ = []`), typed by T6(a) for `runTarget`.
- `witness_T6b_open` is the same under premises `Δ` closed by any types `θ` and closed
  dictionaries `ρ` to ground constraints ([dictionaries typed closed in the run target](../docs/formal/elaboration.md#typing-the-whole-term-does-not-type-its-dictionaries-in-the-empty-context)): the typings `RHas` of
  the closed fillings `s[d̄ρ]` come from `T6a_close`, T6(a) with the premises closed, for
  `runTarget`. It needs the skeleton's holes outside the abstractions over dictionaries
  (`Tm.Skel`), the constants of `Γ₀` closed (`consts_closed`), and `struct_C^τ` typed at
  `τθ` ([structural dictionaries typed at any type instance](../docs/formal/elaboration.md#structural-dictionaries-were-typed-only-at-their-own-record-type)).
