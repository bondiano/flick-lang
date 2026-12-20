import Formal.MemoryArena
import Formal.MemoryScopes
import Formal.MemoryPass
import Formal.MemoryInsert
import Formal.MemoryReuse
import Formal.MemoryAggregate
import Formal.MemorySoundness
import Formal.MemoryMachine
import Formal.FlatHeap

/-!
# The axioms of the memory theorems

Split from `Formal/Axioms.lean` to keep each file focused; imported by
`Formal.Axioms` so `lake build --wfail` verifies every `#guard_msgs` pin.
-/


/-- info: 'Flick.MemoryScopes.close_selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryScopes.close_selected

/-- info: 'Flick.MemoryScopes.closeLifecycle_lifo_order' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryScopes.closeLifecycle_lifo_order

/-- info: 'Flick.MemoryScopes.closeLifecycle_selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryScopes.closeLifecycle_selected

/-- info: 'Flick.MemoryScopes.closeLifecycle_idempotent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryScopes.closeLifecycle_idempotent

/-- info: 'Flick.Memory.Reuse.pairReuse_preserves_checkTokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.pairReuse_preserves_checkTokens

/-- info: 'Flick.Memory.Reuse.dropToReuse_preserves_checkTokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.dropToReuse_preserves_checkTokens

/-- info: 'Flick.Memory.Reuse.dropToReuse_prefix_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.dropToReuse_prefix_safe

/-- info: 'Flick.Memory.Reuse.dropReuseHeap_unique_tagged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.dropReuseHeap_unique_tagged

/-- info: 'Flick.Memory.Reuse.dropReuseHeap_shared_preserves_aliases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.dropReuseHeap_shared_preserves_aliases

/-- info: 'Flick.Memory.Reuse.reuseTaggedHeap_unique_in_place' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.reuseTaggedHeap_unique_in_place

/-- info: 'Flick.Memory.Reuse.reuseTaggedHeap_null_preserves_aliases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.reuseTaggedHeap_null_preserves_aliases

/-- info: 'Flick.Memory.Reuse.updateRecordHeap_shared_preserves_aliases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.updateRecordHeap_shared_preserves_aliases

/-- info: 'Flick.Memory.Reuse.drop_unused_reuseToken_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.drop_unused_reuseToken_clean

/-- info: 'Flick.Memory.Reuse.cycle_break_vs_teardown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Reuse.cycle_break_vs_teardown

/-- info: 'Flick.Memory.Aggregate.dupValue_adds_boxedTokens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.dupValue_adds_boxedTokens

/-- info: 'Flick.Memory.Aggregate.dupValue_immediate_noop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.dupValue_immediate_noop

/-- info: 'Flick.Memory.Aggregate.dropValue_subtracts_boxedTokens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.dropValue_subtracts_boxedTokens

/-- info: 'Flick.Memory.Aggregate.dropValue_immediate_noop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.dropValue_immediate_noop

/-- info: 'Flick.Memory.Aggregate.projectAgg_retains_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.projectAgg_retains_field

/-- info: 'Flick.Memory.Aggregate.projectAgg_survives_parent_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.projectAgg_survives_parent_drop

/-- info: 'Flick.Memory.Aggregate.boxAggregate_conserves_tokens' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.boxAggregate_conserves_tokens

/-- info: 'Flick.Memory.Aggregate.unboxBorrow_retains_without_releasing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.unboxBorrow_retains_without_releasing

/-- info: 'Flick.Memory.Aggregate.unboxConsume_unique_transfers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.unboxConsume_unique_transfers

/-- info: 'Flick.Memory.Aggregate.unboxConsume_shared_retains_preserves_aliases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.unboxConsume_shared_retains_preserves_aliases

/-- info: 'Flick.Memory.Aggregate.reuseTypedCell_incompatible_layout_fallback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.reuseTypedCell_incompatible_layout_fallback

/-- info: 'Flick.Memory.Aggregate.reuseTypedCell_compatible_in_place' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.reuseTypedCell_compatible_in_place

/-- info: 'Flick.Memory.Aggregate.checkRepTokens_rejects_explicit_agg_reuse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.checkRepTokens_rejects_explicit_agg_reuse

/-- info: 'Flick.Memory.Aggregate.checkRepTokens_rejects_tracked_agg_reuse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.checkRepTokens_rejects_tracked_agg_reuse

/-- info: 'Flick.Memory.Aggregate.checkRepTokens_rejects_agg_dropReuse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.checkRepTokens_rejects_agg_dropReuse

/-- info: 'Flick.Memory.Aggregate.checkRepTokens_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.checkRepTokens_sound

/-- info: 'Flick.Memory.Aggregate.checkRepTokens_prefix_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.checkRepTokens_prefix_safe

/-- info: 'Flick.Memory.Aggregate.annotateRep_balanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.annotateRep_balanced

/-- info: 'Flick.Memory.Aggregate.annotateRep_prefix_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.annotateRep_prefix_safe

/-- info: 'Flick.Memory.Pass.checkFunction_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Pass.checkFunction_sound

/-- info: 'Flick.Memory.Pass.checkFunction_prefix_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Pass.checkFunction_prefix_safe

/-- info: 'Flick.Memory.Insert.annotate_function_balanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Insert.annotate_function_balanced

/--
info: 'Flick.Memory.Aggregate.projectPath_retains_and_survives_parent_drop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.projectPath_retains_and_survives_parent_drop

/-- info: 'Flick.Memory.Aggregate.boxAggregate_then_drop_releases_descendants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.boxAggregate_then_drop_releases_descendants

/-- info: 'Flick.Memory.Aggregate.boxAggregate_then_unboxConsume_unique_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.boxAggregate_then_unboxConsume_unique_identity

/-- info: 'Flick.Memory.Aggregate.dropReuseVal_rejects_aggregate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.dropReuseVal_rejects_aggregate

/-- info: 'Flick.Memory.Aggregate.reuseTypedCellVal_rejects_aggregate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.reuseTypedCellVal_rejects_aggregate

/-- info: 'Flick.Memory.Aggregate.reuseTypedCellVal_live_tagged_compatible_in_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.reuseTypedCellVal_live_tagged_compatible_in_place

/-- info: 'Flick.Memory.Aggregate.annotateRep_function_balanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.annotateRep_function_balanced

/--
info: 'Flick.Memory.Aggregate.repPairReuse_preserves_checkRepTokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.repPairReuse_preserves_checkRepTokens

/--
info: 'Flick.Memory.Aggregate.repDropToReuse_preserves_checkRepTokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.repDropToReuse_preserves_checkRepTokens

/-- info: 'Flick.Memory.Aggregate.repDropToReuse_prefix_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Aggregate.repDropToReuse_prefix_safe

/-- info: 'Flick.Memory.Soundness.zero_roots_empty_heap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Soundness.zero_roots_empty_heap

/-- info: 'Flick.Memory.Soundness.evalMemPrefix_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Soundness.evalMemPrefix_sound

/-- info: 'Flick.Memory.Soundness.evalMem_preserves_balance_and_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Soundness.evalMem_preserves_balance_and_denote

/-- info: 'Flick.Memory.Soundness.pipeline_source_equiv_and_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Soundness.pipeline_source_equiv_and_balanced

/-- info: 'Flick.Memory.Soundness.unwind_frame_and_scope_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Soundness.unwind_frame_and_scope_balanced

/--
info: 'Flick.Memory.Soundness.close_owner_with_late_arenas_balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Flick.Memory.Soundness.close_owner_with_late_arenas_balanced

/-- info: 'Flick.Memory.Soundness.teardown_zero_live_objects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Memory.Soundness.teardown_zero_live_objects

/-- info: 'Flick.MemoryMachine.step_deterministic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.step_deterministic

/-- info: 'Flick.MemoryMachine.multiStep_deterministic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.multiStep_deterministic

/-- info: 'Flick.MemoryMachine.progress_validated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.progress_validated

/-- info: 'Flick.MemoryMachine.closeOwner_c0_c6_lifo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.closeOwner_c0_c6_lifo

/-- info: 'Flick.MemoryMachine.finalization_lifo_exact_once_all_exits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.finalization_lifo_exact_once_all_exits

/-- info: 'Flick.MemoryMachine.control_resume_twice_defects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.control_resume_twice_defects

/-- info: 'Flick.MemoryMachine.control_discontinue_triggers_discard' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.control_discontinue_triggers_discard

/-- info: 'Flick.MemoryMachine.every_memOp_has_rule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.every_memOp_has_rule

/-- info: 'Flick.MemoryMachine.every_instr_has_rule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.every_instr_has_rule

/-- info: 'Flick.MemoryMachine.checkMachineTrace_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.checkMachineTrace_sound

/-- info: 'Flick.MemoryMachine.corrupted_non_lifo_trace_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.MemoryMachine.corrupted_non_lifo_trace_rejected

/-- info: 'Flick.MemoryMachine.corrupted_premature_retire_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.MemoryMachine.corrupted_premature_retire_rejected

/-- info: 'Flick.MemoryMachine.corrupted_dropped_step_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.MemoryMachine.corrupted_dropped_step_rejected

/-- info: 'Flick.MemoryMachine.corrupted_wrong_rule_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.MemoryMachine.corrupted_wrong_rule_rejected

/-- info: 'Flick.FlatHeap.FlatVal.taggedWord_tag_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatVal.taggedWord_tag_inj

/-- info: 'Flick.FlatHeap.flatConstruct_zero_string_allocs' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.FlatHeap.flatConstruct_zero_string_allocs

/-- info: 'Flick.FlatHeap.flatMatch_zero_string_allocs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.flatMatch_zero_string_allocs

/-- info: 'Flick.FlatHeap.flatField_zero_string_allocs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.flatField_zero_string_allocs

/-- info: 'Flick.FlatHeap.flatFieldSlot_zero_string_allocs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.flatFieldSlot_zero_string_allocs

/-- info: 'Flick.FlatHeap.alloc_preserves_flatSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.alloc_preserves_flatSim

/-- info: 'Flick.FlatHeap.constructTagged_preserves_flatSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.constructTagged_preserves_flatSim

/-- info: 'Flick.FlatHeap.allocRecordShaped_preserves_flatSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.allocRecordShaped_preserves_flatSim

/-- info: 'Flick.FlatHeap.allocClosure_preserves_flatSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.allocClosure_preserves_flatSim

/-- info: 'Flick.FlatHeap.flatDup_preserves_flatSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.flatDup_preserves_flatSim

/-- info: 'Flick.FlatHeap.flatBytecode_step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.flatBytecode_step_refines

/-- info: 'Flick.FlatHeap.flatBytecode_run_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.flatBytecode_run_refines

/-- info: 'Flick.FlatHeap.leBytes_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.leBytes_length

/-- info: 'Flick.FlatHeap.leNat_leBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.leNat_leBytes

/-- info: 'Flick.FlatHeap.decodeInt_encodeInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.decodeInt_encodeInt

/-- info: 'Flick.FlatHeap.writeAt_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.writeAt_length

/-- info: 'Flick.FlatHeap.readAt_writeAt_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.readAt_writeAt_self

/-- info: 'Flick.FlatHeap.readAt_writeAt_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.readAt_writeAt_disjoint

/-- info: 'Flick.MemoryMachine.CField.encode_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.CField.encode_length

/-- info: 'Flick.MemoryMachine.CField.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.CField.decode_encode

/-- info: 'Flick.FlatHeap.cField_writeAt_padding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.cField_writeAt_padding

/-- info: 'Flick.FlatHeap.cBoxedAgrees_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.cBoxedAgrees_mono

/-- info: 'Flick.FlatHeap.fieldBytes_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.fieldBytes_length

/-- info: 'Flick.FlatHeap.readAt_writeFields_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.readAt_writeFields_mem

/-- info: 'Flick.FlatHeap.cField_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.cField_of_typed

/-- info: 'Flick.FlatHeap.cBoxedAgrees_of_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.cBoxedAgrees_of_typed

/-- info: 'Flick.FlatHeap.cFieldsSim_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.cFieldsSim_mono

/-- info: 'Flick.FlatHeap.FlatHeap.get_incRc_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.get_incRc_keep

/-- info: 'Flick.FlatHeap.constructCStruct_fieldsSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.constructCStruct_fieldsSim

/-- info: 'Flick.FlatHeap.constructCStruct_preserves_flatSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.constructCStruct_preserves_flatSim

/-- info: 'Flick.FlatHeap.constructCStructRecord_preserves_flatSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.constructCStructRecord_preserves_flatSim

/-- info: 'Flick.FlatHeap.cStructField_sim' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.cStructField_sim
