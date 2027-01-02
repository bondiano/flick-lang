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
# The axioms of the memory machine and the flat heap

Split from `Formal/Axioms.lean` to keep each file focused, with the memory
model theorems in `Formal/Axioms/MemoryModel.lean`; imported by
`Formal.Axioms` so `lake build --wfail` verifies every `#guard_msgs` pin.
-/


/-- info: 'Flick.MemoryArena.close_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryArena.close_balance

/-- info: 'Flick.MemoryArena.collect_preserves_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryArena.collect_preserves_lookup

/-- info: 'Flick.MemoryArena.collect_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryArena.collect_balance

/-- info: 'Flick.MemoryMachine.step_deterministic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.step_deterministic

/-- info: 'Flick.MemoryMachine.ArenaBlock.exact_fit_succeeds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.exact_fit_succeeds

/-- info: 'Flick.MemoryMachine.ArenaBlock.one_byte_short_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.one_byte_short_fails

/-- info: 'Flick.MemoryMachine.ArenaBlock.reserveBuffer_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.reserveBuffer_some

/-- info: 'Flick.MemoryMachine.ArenaBlock.write_keeps_budget' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.write_keeps_budget

/-- info: 'Flick.MemoryMachine.ArenaBlock.write_read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.write_read

/-- info: 'Flick.MemoryMachine.ArenaBlock.reservePool_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.reservePool_some

/-- info: 'Flick.MemoryMachine.ArenaBlock.poolAcquire_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.poolAcquire_some

/-- info: 'Flick.MemoryMachine.ArenaBlock.poolAcquire_exhausted_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.poolAcquire_exhausted_free

/-- info: 'Flick.MemoryMachine.ArenaBlock.poolRelease_twice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.poolRelease_twice

/-- info: 'Flick.MemoryMachine.ArenaBlock.release_then_acquire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.release_then_acquire

/-- info: 'Flick.MemoryMachine.ArenaBlock.reclaimHolder_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.reclaimHolder_once

/-- info: 'Flick.MemoryMachine.ArenaBlock.reclaim_zeroed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.reclaim_zeroed

/-- info: 'Flick.MemoryMachine.ArenaBlock.reclaim_then_acquire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.reclaim_then_acquire

/-- info: 'Flick.MemoryMachine.ArenaBlock.acquire_not_in_flight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.acquire_not_in_flight

/-- info: 'Flick.MemoryMachine.ArenaBlock.Transition.keeps_flight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.Transition.keeps_flight

/-- info: 'Flick.MemoryMachine.ArenaBlock.ended_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.ended_forever

/-- info: 'Flick.MemoryMachine.ArenaBlock.flight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.flight_le

/-- info: 'Flick.MemoryMachine.ArenaBlock.complete_returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.complete_returned

/-- info: 'Flick.MemoryMachine.ArenaBlock.complete_then_acquire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.complete_then_acquire

/-- info: 'Flick.MemoryMachine.ArenaRecord.complete_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaRecord.complete_other

/-- info: 'Flick.MemoryMachine.retire_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.retire_block

/-- info: 'Flick.MemoryMachine.ArenaRecord.complete_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaRecord.complete_closed

/-- info: 'Flick.MemoryMachine.State.reclaimLeases_holder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.State.reclaimLeases_holder

/-- info: 'Flick.MemoryMachine.ArenaBlock.staticBlock_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.staticBlock_some

/-- info: 'Flick.MemoryMachine.ArenaBlock.staticFilled_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.staticFilled_exact

/-- info: 'Flick.MemoryMachine.ArenaBlock.staticFilled_read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.staticFilled_read

/-- info: 'Flick.MemoryMachine.ArenaBlock.static_claim_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.ArenaBlock.static_claim_once

/-- info: 'Flick.MemoryMachine.write_after_close' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.write_after_close

/-- info: 'Flick.MemoryMachine.write_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.write_step

/-- info: 'Flick.MemoryMachine.refused_buffer_keeps_owners' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.refused_buffer_keeps_owners

/-- info: 'Flick.MemoryMachine.refused_place_keeps_owners' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.MemoryMachine.refused_place_keeps_owners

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
