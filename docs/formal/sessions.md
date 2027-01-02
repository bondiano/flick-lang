# VM tiers, live sessions, and images

This page specifies the guarantee boundary across `flick-vm`'s two execution
tiers, Reference and the Engine (with and without native code), interactive REPL sessions (`Repl.P<n>`, `let!`, shadowing, and `it`),
live hot swap and state-cell migrations, and `.fvm` (`FLKM`) module and session
images. It complements the memory-lowering and bytecode contract in
[Phase M](memory.md) and the λFlick hot-swap calculus in
[hot-swap.md](hot-swap.md).

> **Explicit implementation-proof boundary:** A Lean theorem in `formal/` proves
> a property of the **formal mathematical model** (`Formal/MemoryMachine.lean`,
> `Formal/Bytecode.lean`, `Formal/HotSwap.lean`), **not** of the Rust compiler
> (`flick-core`), the Rust virtual machine (`flick-vm` / `flick-vm-wasm`), or
> the JavaScript and Go runtimes. Implementation correspondence and runtime-only
> invariants (Rust executors, Cranelift region compilation, `.fvm` binary
> serialization, and host services) are held to those models by differential
> test suites, per-program Lean certificates (`just model-certs`), and
> structural verifiers.

---

## 1. Execution tiers: proved vs. differential guarantees

Both tiers execute over the shared counted `reference::Heap` and delegate
primitives and host services to the tier-neutral `flick_vm::stdlib` library
([`memory.md` §1](memory.md#tier-neutral-shared-primitive-library-flick-vmsrcstdlib)).
**Reference** is the executable specification: its rules are one to one with
the Lean memory machine (namespace `Flick.MemoryMachine`,
`Formal/MemoryMachine.lean`), and it is the oracle of every differential test.
**The Engine** runs verified register bytecode, whose translation and
preparation passes the Lean namespace `Flick.Bytecode` (`Formal/Bytecode.lean`)
specifies; with native code on, it also compiles eligible loops and
regions without effects of the host, which no Lean model covers. The Lean namespaces keep their names;
the tiers were called tier 0 (Reference), tier 1 (the Engine without native
code) and tier 2 (the Engine with native code) before.

| Tier | Execution mechanism | Proved in Lean (`just lean`, pinned in `Formal/Axioms.lean`) | Checked differentially or by certificates (not proved in Lean) |
| - | - | - | - |
| **Reference** (`vm/flick-vm/src/reference/`) | Reference-counted AST/CFG executor stepping `flick_ir::memory::Program` rules directly | `Formal/MemoryMachine.lean` (`formal/Formal/Axioms/Memory.lean`): `Flick.MemoryMachine.step_deterministic`, `Flick.MemoryMachine.multiStep_deterministic`, `Flick.MemoryMachine.progress_validated`, `Flick.MemoryMachine.closeOwner_c0_c6_lifo`, `Flick.MemoryMachine.finalization_lifo_exact_once_all_exits`, `Flick.MemoryMachine.control_resume_twice_defects`, `Flick.MemoryMachine.control_discontinue_triggers_discard`, `Flick.MemoryMachine.every_memOp_has_rule`, `Flick.MemoryMachine.every_instr_has_rule`, `Flick.MemoryMachine.checkMachineTrace_sound`, `Flick.MemoryMachine.corrupted_non_lifo_trace_rejected`, `Flick.MemoryMachine.corrupted_premature_retire_rejected`, `Flick.MemoryMachine.corrupted_dropped_step_rejected`, and `Flick.MemoryMachine.corrupted_wrong_rule_rejected` | Rust Reference implementation correspondence: per-execution step traces replayed in Lean by `just model-certs` (`flick-model/tests/memory_certs.rs::memory_ir_traces_certify_in_lean`), exhaustive op-to-rule coverage (`vm/flick-vm/tests/lean_rules_coverage.rs::every_memory_ir_operation_has_a_lean_rule_and_matches_lean_syntax`, `reference_emits_continuous_step_trace_with_lean_rules`), and the 1,064-profile counted corpus inventory (`memory_inventory::counted_corpus_inventory`) |
| **Engine** (`vm/flick-vm/src/engine/`) | Flat register bytecode VM with `prepare_base` translation, six preparation optimizations (`#981`), and intra-block peephole fusion | `Formal/Bytecode.lean` (`formal/Formal/Axioms/Bytecode.lean`, imported by `Formal/Axioms.lean`): base translation correctness `Flick.Bytecode.translate_correct` (`Flick.Bytecode.run_forward`, `Flick.Bytecode.run_backward`, `Flick.Bytecode.step_rel`, `Flick.Bytecode.stepOp_rel`, `Flick.Bytecode.start_rel`) plus the six preparation-pass simulation and end-to-end composition lemmas in `Formal/Bytecode/Opt/` (`Flick.Bytecode.PassSim.compose_translate`, `Flick.Bytecode.poolClosedDicts_sim`, `Flick.Bytecode.poolClosedDicts_translate_correct`, `Flick.Bytecode.specializeClosures_sim`, `Flick.Bytecode.specializeClosures_translate_correct`, `Flick.Bytecode.shortApply_sim`, `Flick.Bytecode.shortApply_translate_correct`, `Flick.Bytecode.ownedProjection_sim`, `Flick.Bytecode.ownedProjection_translate_correct`, `Flick.Bytecode.scalarHandlers_sim`, `Flick.Bytecode.scalarHandlers_translate_correct`, `Flick.Bytecode.tryUnitArm_sim`, `Flick.Bytecode.tryUnitArm_translate_correct`, `Flick.Bytecode.optimizeAll_sim`, `Flick.Bytecode.optimizeAll_translate_correct`) | Per-program recomputation of `engine::prepare_base` in Lean (`just model-certs`, `flick-model/tests/bytecode_certs.rs::base_translation_certificates_for_lean`), constructor parity (`vm/flick-vm/src/engine/lean_cert_tests.rs::every_instruction_has_a_lean_bytecode_constructor`), preparation-pass counter benchmarks and forced guard-fallback suites (`vm/flick-vm/tests/engine_opt_benches.rs`), intra-block peephole fusion and Rust Engine executor parity against Reference and `flick-model` (`flick-model/tests/model/memory_tier1_diff.rs`, `memory_tier1_diff_gen.rs`, `vm/flick-vm/tests/engine_{prepare,effects,unwinding,async_scopes,generators_layers,numeric,race_timeout,test_runner}.rs`, `vm/flick-vm/tests/fuzz_vm.rs`, `just language-vm`, `just vm-cases`, `just vm-wasm`) |
| **Engine, native code** (`vm/flick-vm/src/engine/native/`) | Standalone `wasmparser`-validated core Wasm compiled via `wasmtime` + Cranelift for eligible 32-bit integer loops and for regions without effects of the host over the words of the VM heap, bailing out cleanly to the interpreted Engine on guards, fuel boundaries, traps, or active scheduler state | **None** (native Wasm generation, Cranelift compilation, reference counts of the objects regions make, their adoption, the log that gives older `Ref`s their contents back, the frames made for the interpreter where native code stops, and bailout replay lie outside the Lean models) | Differential execution and forced/natural bailout suites against Reference with zero heap leaks: `vm/flick-vm/tests/native_loops.rs` (`differential_overflow_divisors_and_edge_iterations`, `numeric_policy_boundary_values_match_specification`, `forced_bailout_hooks_cover_every_kind_with_original_inputs_and_zero_leaks`, `real_fuel_exhaustion_bails_out_to_engine_with_zero_leaks`, `bailouts::*`), `vm/flick-vm/tests/native_regions.rs` (`standalone_wasm_validates_strictly_flick_vm_imports`, `differential_curried_closures_nominal_records_and_numeric_semantics`, `bailouts::forced_and_natural_bailouts_cover_all_region_bailout_kinds_with_zero_leaks`, `mtl::examples_mtl_planner_all_8_cases_execute_in_pure_regions_and_match_reference`, `heap_raise::*`, `heap_refs::*`, `heap_loop_entries::*`, `heap_bigs::*`, `regressions::*`, `regressions_tail_scope::*`), `flick/tests/cli/vm_native.rs`, and `just language-vm` |

The Engine never falls back silently to Reference: any reachable operation
outside its prepared target contract fails `engine::prepare` up front with its
source span (`FLICK-P012`). Its native code compiles exclusively from
`verify_bytecode`-verified bytecode functions. Where a runtime guard or resource
boundary fires, the interpreted Engine goes on from the same place, or replays
the call with unmodified inputs where that place cannot be handed over. Native C FFI (`vm/flick-vm/src/ffi/`,
`#987`) and VM plugins (`vm/flick-vm/src/plugins/`) also lie outside the Lean
models and are validated by `vm/flick-vm/tests/c_ffi.rs`,
`vm/flick-vm/tests/c_ffi_callbacks.rs`, `vm/flick-vm/tests/c_ffi_safety.rs`, and
`vm/flick-vm/tests/vm_plugins.rs`.

---

## 2. REPL phrases as synthetic modules

An interactive session (`flick-core/src/repl/{mod,check,render}.rs` and
`vm/flick-vm/src/session/`) compiles each submitted phrase `n ≥ 1` (source
`<repl:n>`) as an ordinary closed Flick module `Repl.P<n>`:

1. **Incremental scope (`Scope::imports`)**: `Repl.P<n>` imports each previously
   accepted phrase module `Repl.P1` … `Repl.P<n-1>`, exposing from `Repl.P<k>`
   only the value, constructor, type, and module names that `Repl.P<k>` still
   owns and that neither a later phrase `Repl.P<j>` (`k < j < n`) nor `Repl.P<n>`
   itself redefines or re-imports. Earlier phrase modules whose explicit bindings
   have all been shadowed are still imported bare (`import Repl.P<k>`) so their
   type-class `instance` declarations remain coherent in scope.
2. **Signature synthesis and atomic rollback**: top-level functions entered
   without an explicit type annotation receive the principal signature inferred
   by `FLICK-T004` (`Session::signed`) and re-check as standard annotated
   declarations. Any parse, resolution, typing, lowering, or verification error
   maps spans back to `<repl:n>` and discards `Repl.P<n>` without mutating
   session state (`rollback_last`).
3. **Why phrases introduce no new core or IR semantics**: after elaboration,
   `Repl.P<n>` is an ordinary closed module lowered by `compile_roots` and
   `opt::perceus` with zero new λFlick term/type forms and zero new
   `flick_ir::memory` `Operation` or `Exit` variants. Evaluating a session is
   sequential module loading and global initialization over one persistent
   `VmSession` heap.

### Shadowing, `it`, and session-level `let!`

- **Lexical shadowing vs. live references**: re-declaring `x` in `Repl.P<n>`
  removes `x` from earlier `exposing` lists, so phrases `Repl.P<m>` (`m > n`)
  resolve `x` to `Repl.P<n>.x` without ambiguity, while closures and functions
  compiled in `Repl.P1` … `Repl.P<n-1>` keep their resolved global reference
  `Repl.P<k>.x` (unlike `:redef` hot swap in §3, which updates `Repl.P<k>.x` in
  place). Inline modules (`module Inner exposing (..) =`) remain file-private to
  their defining phrase, whereas module aliases and functor applications remain
  visible to later phrases.
- **`it` binding**: an expression phrase `<expr>` elaborates to `let it = <expr>`
  in `Repl.P<n>` (wrapping direct runtime effects in `task { <expr> }`, which
  `VmSession` awaits under `Host.live` and any installed `:provide` layers and
  `:handle` handlers). When `<expr>` mentions `it` and an earlier phrase bound
  `it` in `Repl.P<prev>`, the module binds `let it = Repl.P<prev>.it` before
  evaluating `<expr>`; when `<expr>` does not mention `it`, that alias is
  omitted so unused constrained `it` schemes are never instantiated.
- **Session-level `let! <pattern> = <expr>`**: `let!` is accepted only in REPL
  phrases and rejected in `.fl` source files with `FLICK-S019`. Checking runs in
  two passes (`flick-core/src/repl/let_bang.rs`):
  1. Pass 1 checks `let __repl_let_bang_rhs = <expr>` (wrapping direct effects
     in `task { <expr> }`), aliasing any identifier bound by `<pattern>` that
     occurs in `<expr>` to `<prev_mod>.x` so `let! x = x + 1` reads the prior
     session binding rather than recursing.
  2. Pass 2 exports each binder of `<pattern>` at its pure unwrapped result type
     `a` (typing `__repl_let_bang_val` via a compile-time-only projection from
     `Eff r e a` to `a`).
  At runtime (`vm/flick-vm/src/session/let_bang.rs`), `VmSession::eval_let_bang`
  never calls the typing stub: it evaluates `__repl_let_bang_rhs` once under the
  active session handlers/layers, writes the resulting `Value` into
  `Repl.P<n>.__repl_let_bang_val`, and eagerly initializes each pattern-binder
  global from that value. Semantically, `let!` is top-level effect execution
  followed by extending the session store/global table with the resulting closed
  value; on typed failure, unhandled effect, `SIGINT`, or resource limit,
  `rollback_module` discards `Repl.P<n>` atomically.

**Executable test anchors (tested, not mechanized as a surface REPL translator in Lean):**
`flick-syntax/src/syntax/parser/tests/let_bang.rs::let_bang_parses_only_in_repl_phrases_and_reports_s019_in_modules`,
`flick-core/src/repl/tests.rs` (`each_phrase_kind_checks_as_a_module_of_its_own`,
`a_later_phrase_shadows_and_earlier_ones_keep_what_they_saw`,
`an_expression_binds_it`, `expressions_ignore_an_unreferenced_constrained_it`,
`an_error_points_into_the_phrase_and_leaves_the_session_as_it_was`,
`shadowed_constructors_imports_and_classes_raise_no_ambiguity`,
`an_instance_of_an_earlier_phrase_stays_visible`,
`a_new_phrase_checks_no_earlier_one_again`,
`let_bang_checks_tasks_effects_patterns_shadowing_and_errors`),
`flick-core/src/repl/tests/modules.rs`
(`a_functor_from_an_earlier_phrase_applies_in_a_later_one`,
`a_module_alias_stays_visible_to_later_phrases`,
`an_inline_module_stays_private_to_its_phrase`),
`vm/flick-vm/src/session/tests.rs`
(`persistent_globals_are_not_reevaluated_and_shutdown_is_leak_free`,
`external_interrupt_runs_scope_finalizer_once_and_preserves_earlier_bindings`),
`flick/tests/cli/repl.rs` (`repl_persistent_bindings_and_host_effects`,
`repl_auto_awaits_tasks_and_continues_after_typed_error`,
`repl_sigint_interrupts_infinite_loop_runs_finalizer_once_and_keeps_bindings`,
`repl_let_bang_evaluates_once_awaits_tasks_binds_patterns_rolls_back_and_shadows`),
and `flick/src/repl/conformance_tests.rs::conformance_1_five_phrase_sequence_matches_across_vm_literal_live_and_replay`.

---

## 3. Live hot swap and typed state-cell migrations

In-place redefinition (`VmSession::swap_definitions`,
`VmSession::swap_with_migration`, `VmSession::migrate_state_cells`, REPL
`:redef`, `:migrate`, `:reload`, `--watch`, and `--attach`) follows the
live-session calculus specified in [`hot-swap.md`](hot-swap.md) and proved in
[`formal/Formal/HotSwap.lean`](../../formal/Formal/HotSwap.lean)
(`HotSwap/{Compat,Transfer,Migrate,Session}.lean`):

- **Compatibility (`SchemeSubsumes`)**: replacing a global `g : σ_old` with
  `v_new : σ_new` requires `SchemeSubsumes S σ_new σ_old`
  (`flick_core::types::hot_swap::check_scheme_subsumes` and
  `flick_model::check::compat::check_scheme_compatibility`): generalizing type
  parameters, narrowing effect/error rows, and widening contravariant parameter
  capture/region qualifiers are accepted; narrowing polymorphism, widening
  effects, or narrowing contravariant parameter qualifiers are refused atomically
  with all transitive dependents listed. The VM passes class evidence as
  arguments, so a swap also needs the same evidence in the same order
  (`check_replacement`).
- **Safe points and two-version frames**: swaps commit only at VM safe points.
  Active frames, suspended continuations, parked fibers, and pre-swap closures
  retain their already-captured `CodeId` (`v_old`), while subsequent global
  reads of `g` enter `v_new`.
- **Typed `Old -> New` state migrations**: a migration batch supplies closed
  transitively pure functions `m_i : Old_i -> New_i` over distinct declared
  state cells. Pre-migration locations remain well typed at `Old_i` for
  suspended frames while migrated state cells publish `New_i`; if any migration
  fails, raises, hits a defect, or exhausts fuel, the entire batch rolls back
  atomically with zero heap leaks.

### Proved Lean theorems (`formal/Formal/HotSwap.lean`, pinned in `formal/Formal/Axioms.lean`)

| Guarantee | Pinned Lean declarations (`namespace Flick.HotSwap`) |
| - | - |
| Scheme subsumption witnesses and rejections | `Flick.HotSwap.subsumes_generalize_mono`, `Flick.HotSwap.not_subsumes_narrow_poly`, `Flick.HotSwap.not_subsumes_widen_effect`, `Flick.HotSwap.not_subsumes_narrow_param_cap` |
| Configuration-typing preservation & two-version dispatch on swap | `Flick.HotSwap.swap_preserves_cfgTy`, `Flick.HotSwap.swap_old_frame_and_new_call`, `Flick.HotSwap.SessionOk.swap` |
| Configuration-typing preservation & rollback atomicity on migration | `Flick.HotSwap.migration_preserves_cfgTy`, `Flick.HotSwap.migration_in_place_preserves_cfgTy`, `Flick.HotSwap.migration_rollback_atomic`, `Flick.HotSwap.SessionOk.migrate` |
| Live-session step preservation, extended-store frame typing & progress | `Flick.HotSwap.SessionOk.exec`, `Flick.HotSwap.old_frame_well_typed_under_extended_store`, `Flick.HotSwap.hotSwap_progress_unaffected` |

### Differential and runtime VM verification (not proved in Lean)

The Lean theorems prove soundness of the λFlick hot-swap model; they do not
certify Rust `VmSession` mutation, Engine dictionary/bytecode cache eviction, or
the Engine's Cranelift `NativeRegionCache` invalidation. Those runtime mechanisms are
checked differentially against the `#989` reference-model oracle and by targeted
VM/CLI suites:

- **Differential Reference & Engine VM vs. `flick-model` session oracle**:
  `flick-model/tests/model/hotswap_vm_diff/mod.rs`
  (`hot_swap_vm_tier0_and_tier1_match_model_oracle_on_duplicate_cell_batch_rollback`,
  `hot_swap_vm_tier0_and_tier1_match_model_oracle_across_deterministic_seeds`,
  `hot_swap_vm_tier0_and_tier1_agree_with_oracle_on_generated_sessions`), alongside
  `flick-model/tests/model/hotswap.rs` and `hotswap_migrations.rs`
  (`hot_swap_sessions_preserve_typing_progress_and_atomicity`).
- **Compiler compatibility checks**: `flick-core/src/types/hot_swap.rs`
  (`generalizes_monomorphic_and_rejects_narrowing_polymorphic`,
  `accepts_effect_narrowing_and_rejects_effect_widening`,
  `enforces_contravariant_and_covariant_capture_region_qualifiers`,
  `checks_pure_migration_function_scheme`, `enforces_class_constraint_subsumption`).
- **VM two-version execution, atomic migration rollback & Engine bytecode and native-region cache invalidation**:
  `vm/flick-vm/tests/hot_swap.rs`
  (`suspended_frame_and_captured_closure_preserve_two_version_semantics_on_reference_and_engine`,
  `engine_fused_bytecode_invalidates_and_notifies_region_invalidator`,
  `incompatible_swap_is_refused_atomically_and_lists_all_transitive_dependents`,
  `live_region_invalidator_swaps_definition_used_by_native_region_and_engine_bytecode`,
  `native_paused_pre_swap_frame_completes_old_while_post_swap_call_uses_new_and_respects_global_swap`),
  `vm/flick-vm/tests/hot_swap_migrations.rs`
  (`typed_state_migration_updates_live_cell_and_preserves_two_version_ref_safety`,
  `failing_diverging_and_partial_batch_migrations_roll_back_atomically_with_zero_leaks`),
  `vm/flick-vm/tests/hot_swap_invalidation.rs`, `vm/flick-vm/tests/hot_swap_handlers.rs`,
  `vm/flick-vm/tests/hot_swap_edge_cases.rs`, `flick/src/repl/redef_tests.rs`,
  `flick/tests/cli/repl_redef.rs`, and `flick/tests/cli/repl_attach.rs`.

---

## 4. Module and session images (`.fvm` / `FLKM`)

`flick_vm::image` (`vm/flick-vm/src/image/`) encodes a closed set of modules or a
live `VmSession` into a self-framing `FLKM` binary container:

1. **Contents**: an 80-byte little-endian header (`FLKM` magic, format version,
   32-byte `compiler_hash`, 32-byte `memory_ir_hash`, section count) and a
   bounds-checked directory of non-overlapping sections, CBOR except for the
   digest:
   - `manifest`: optional entry module and root service layer, ordered module
     list, external import fingerprints, and `CodeId` ownership;
   - `interfaces`: closed `flick_core::iface::Interface` records and import
     fingerprints;
   - `memory-ir`: parts of a `flick_ir::memory::Program`, each of which counts
     its codes, loops and files from zero. Loading links them in their order,
     which gives them numbers of their own, and validates the whole;
   - `memory-ir-digest`: the SHA-256 of the bytes of `memory-ir`, which loading
     compares;
   - `globals` (optional): snapshotted persistent values;
   - `heap-snapshot` (optional): a DAG-sharing and cycle-preserving snapshot of heap
     values (closures, partial applications, ADTs, canonical/shaped records,
     `Ref` cycles, and `Lazy` cells with exact reference counts);
   - `repl-meta` (optional): session phrase metadata for `:image save|load`.
   - `vm-plugins` (optional): the components of bundled VM plugins.

   No section lists the services of a program: the loader derives them from
   verified code and checks them against the active runtime. Before mutating a
   live session, it also checks dependencies resolved by the link, the selected
   entry and any code referenced by the restored heap. Sandbox permissions apply
   separately. It rejects images of earlier formats.
2. **Exact-hash compatibility rule vs. security boundary**: `VmImage::decode`
   requires both `compiler_hash` and `memory_ir_hash` to match the running build
   bit-for-bit, failing with `ImageError::CompilerHashMismatch` or
   `ImageError::MemoryIrHashMismatch` naming both 64-hex digests (with no
   cross-version binary migration). Header hashes are **compatibility checks
   only**, not a security boundary; untrusted inputs are gated by bounded CBOR
   decoding (`MAX_IMAGE_BYTES`, `verify_cbor_budget`), `verify_image`, and
   `verify_bytecode` (`vm/flick-vm/src/sandbox/`). Loading checks the memory IR;
   the bytecode is prepared and verified by each run, before its first
   instruction.
3. **Host resources are never serialized**: live sockets, OS files (`$vm_file`,
   `$vm_fs_file`), child processes (`$vm_process`), timers, foreign/native
   handles, and transient continuations, fibers, arenas, frame vars, or sequence
   iterators cannot be written into an image. Saving a global that reaches one
   fails with `ImageError::UnserializableHostResource { global, path, kind }`
   naming the root global and exact field/index path (or, in REPL `:image save`,
   records non-data `let!` bindings as lost on reload with a `:rerun <n>` hint).
4. **Per-module linking and RC `unload_module`**: `load_image_into_session`
   verifies that every external import is loaded with an identical interface
   fingerprint before remapping `CodeId` and `ObjectId` tables monotonically
   (rolling back on error). `unload_module` removes a module's exported names
   and globals, reports loaded dependents, keeps code and heap objects reachable
   from live closures alive via reference counting, and reclaims retired cells,
   lazies, and `CodeId`s to zero live slots once the last closure drops.

### Guarantee status: tested differentially, not proved in Lean

The binary `FLKM` codec, exact-hash rejection, host-resource non-serialization,
per-module linking/unloading, and the **save-then-load** equivalence property
are **tested guarantees, not Lean theorems**:

- **Differential save-then-load roundtrip**:
  `flick-model/tests/model/memory_image_roundtrip.rs`
  (`generated_programs_save_and_load_match_uninterrupted_tier0_with_zero_leaks` —
  350 generated seeds across cold and mid-execution snapshots in debug and
  release vs. uninterrupted Reference with zero leaked slots — and
  `flick_source_closures_partial_application_and_shared_ref_counter_survive_save_load`).
- **Exact-hash mismatch, DAG sharing, `Ref` cycles & record shapes**:
  `vm/flick-vm/src/image/tests.rs`
  (`version_hash_mismatch_names_both_hashes_and_truncation_never_panics`,
  `shared_dag_aliasing_ref_cycles_and_partial_applications_survive_reload`,
  `record_shape_snapshots_preserve_order_sharing_and_load_in_either_mode`).
- **Host-resource rejection, per-module linking & RC unload reclamation**:
  `vm/flick-vm/src/image/tests_modules.rs`
  (`saving_host_resources_fails_with_exact_global_and_field_or_index_path`,
  `saving_live_os_file_handle_fails_with_exact_global_and_field_path`,
  `per_module_linking_checks_interfaces_and_unload_frees_slots_after_last_closure_drops`).
- **Verifier security boundary, malformed-input fuzzing & CLI/REPL roundtrip**:
  `vm/flick-vm/tests/sandbox.rs::bytecode_and_image_verifiers_enforce_security_boundary`,
  `vm/flick-vm/tests/fuzz_vm.rs` (`malformed_image_and_bytecode_corpus_rejected`,
  `vm_image_and_bytecode_fuzzer`),
  `vm/flick-vm/tests/cooperative_step.rs::host_callbacks_and_byte_buffer_image_round_trip`,
  `flick/tests/cli/vm_image.rs`,
  `flick/src/repl/session_io_tests.rs::vm_image_save_and_load_preserves_let_bang_data_types_and_rejects_hash_mismatch`,
  and `flick/tests/cli/repl/session_io.rs::repl_image_save_and_load_restores_across_restarts_and_rejects_bad_hash`.
