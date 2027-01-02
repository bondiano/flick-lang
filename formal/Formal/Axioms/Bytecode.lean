import Formal.Bytecode

/-!
# The axioms of the bytecode theorems

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Bytecode.translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.translate_correct

/-- info: 'Flick.Bytecode.run_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.run_forward

/-- info: 'Flick.Bytecode.run_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.run_backward

/-- info: 'Flick.Bytecode.step_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.step_rel

/-- info: 'Flick.Bytecode.stepOp_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.stepOp_rel

/-- info: 'Flick.Bytecode.start_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.start_rel

/-- info: 'Flick.Bytecode.PassSim.compose_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.PassSim.compose_translate

/-- info: 'Flick.Bytecode.poolClosedDicts_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.poolClosedDicts_sim

/-- info: 'Flick.Bytecode.poolClosedDicts_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.poolClosedDicts_translate_correct

/-- info: 'Flick.Bytecode.specializeClosures_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.specializeClosures_sim

/-- info: 'Flick.Bytecode.specializeClosures_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.specializeClosures_translate_correct

/-- info: 'Flick.Bytecode.shortApply_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.shortApply_sim

/-- info: 'Flick.Bytecode.shortApply_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.shortApply_translate_correct

/-- info: 'Flick.Bytecode.ownedProjection_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.ownedProjection_sim

/-- info: 'Flick.Bytecode.ownedProjection_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.ownedProjection_translate_correct

/-- info: 'Flick.Bytecode.scalarHandlers_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.scalarHandlers_sim

/-- info: 'Flick.Bytecode.scalarHandlers_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.scalarHandlers_translate_correct

/-- info: 'Flick.Bytecode.tryUnitArm_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.tryUnitArm_sim

/-- info: 'Flick.Bytecode.tryUnitArm_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.tryUnitArm_translate_correct

/-- info: 'Flick.Bytecode.directCall_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.directCall_sim

/-- info: 'Flick.Bytecode.directCall_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.directCall_translate_correct

/-- info: 'Flick.Bytecode.scalarizeCall_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.scalarizeCall_sim

/-- info: 'Flick.Bytecode.scalarizeCall_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.scalarizeCall_translate_correct

/-- info: 'Flick.Bytecode.joinCalls_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.joinCalls_sim

/-- info: 'Flick.Bytecode.joinCalls_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.joinCalls_translate_correct

/-- info: 'Flick.Bytecode.listGet_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.listGet_sim

/-- info: 'Flick.Bytecode.listGet_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.listGet_translate_correct

/-- info: 'Flick.Bytecode.compareOrd_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.compareOrd_sim

/-- info: 'Flick.Bytecode.compareOrd_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.compareOrd_translate_correct

/-- info: 'Flick.Bytecode.charCodeAt_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.charCodeAt_sim

/-- info: 'Flick.Bytecode.charCodeAt_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.charCodeAt_translate_correct

/-- info: 'Flick.Bytecode.seqNext_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.seqNext_sim

/-- info: 'Flick.Bytecode.seqNext_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.seqNext_translate_correct

/-- info: 'Flick.Bytecode.adtFuse_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.adtFuse_sim

/-- info: 'Flick.Bytecode.adtFuse_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.adtFuse_translate_correct

/-- info: 'Flick.Bytecode.hamtGet_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.hamtGet_sim

/-- info: 'Flick.Bytecode.hamtGet_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.hamtGet_translate_correct

/-- info: 'Flick.Bytecode.switchTag_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.switchTag_sim

/-- info: 'Flick.Bytecode.switchTag_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.switchTag_translate_correct

/-- info: 'Flick.Bytecode.taggedSumReturn_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.taggedSumReturn_sim

/-- info: 'Flick.Bytecode.taggedSumReturn_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.taggedSumReturn_translate_correct

/-- info: 'Flick.Bytecode.optimizeAll_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.optimizeAll_sim

/-- info: 'Flick.Bytecode.optimizeAll_translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.optimizeAll_translate_correct

/-- info: 'Flick.Bytecode.block_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.block_returns

/-- info: 'Flick.Bytecode.bytecode_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.bytecode_returns

/-- info: 'Flick.Bytecode.contract_reaches_bytecode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Bytecode.contract_reaches_bytecode
