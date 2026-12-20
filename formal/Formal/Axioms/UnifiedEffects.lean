import Formal.UnifiedEffects

/-!
# Axioms of the unified-effect soundness theorems (`#2275` / ERGO-05)
-/

/-- info: 'Flick.UnifiedEffects.Stage.rt_empty_eq_pure' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.Stage.rt_empty_eq_pure

/-- info: 'Flick.UnifiedEffects.arrow_empty_eq_pure' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.arrow_empty_eq_pure

/-- info: 'Flick.UnifiedEffects.alloc_sub_state' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.alloc_sub_state

/-- info: 'Flick.UnifiedEffects.state_sub_io' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.state_sub_io

/-- info: 'Flick.UnifiedEffects.alloc_sub_io' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.alloc_sub_io

/-- info: 'Flick.UnifiedEffects.norm_alloc_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.norm_alloc_state

/-- info: 'Flick.UnifiedEffects.norm_state_io' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.norm_state_io

/-- info: 'Flick.UnifiedEffects.norm_alloc_io' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.norm_alloc_io

/-- info: 'Flick.UnifiedEffects.T1_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.T1_progress

/-- info: 'Flick.UnifiedEffects.T1_preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.T1_preservation

/-- info: 'Flick.UnifiedEffects.T1_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.T1_soundness

/-- info: 'Flick.UnifiedEffects.T2a_purity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.T2a_purity

/-- info: 'Flick.UnifiedEffects.T2b_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.T2b_rows

/-- info: 'Flick.UnifiedEffects.no_state_in_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.no_state_in_alloc

/-- info: 'Flick.UnifiedEffects.no_io_in_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.no_io_in_state

/-- info: 'Flick.UnifiedEffects.T3_value_restriction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.T3_value_restriction

/-- info: 'Flick.UnifiedEffects.T3_store_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.T3_store_safety

/-- info: 'Flick.UnifiedEffects.poly_apply_pure_and_effectful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.poly_apply_pure_and_effectful

/-- info: 'Flick.UnifiedEffects.pure_provide_and_try' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.pure_provide_and_try

/-- info: 'Flick.UnifiedEffects.layer_succeed_no_io_leak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.layer_succeed_no_io_leak

/-- info: 'Flick.UnifiedEffects.local_state_passes_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.UnifiedEffects.local_state_passes_unified
