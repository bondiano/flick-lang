import Formal.TypeIndex

/-!
# The axioms of the higher-order index reduction and checked conversion theorems

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.TypeIndex.eraseNames_alpha_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.eraseNames_alpha_eq

/-- info: 'Flick.TypeIndex.apart_subst_stable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.TypeIndex.apart_subst_stable

/-- info: 'Flick.TypeIndex.symbolUncons_length_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.TypeIndex.symbolUncons_length_lt

/-- info: 'Flick.TypeIndex.checkKindDecls_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.checkKindDecls_sound

/-- info: 'Flick.TypeIndex.admitsRec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.admitsRec_sound

/-- info: 'Flick.TypeIndex.arrow_sub_fun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.TypeIndex.arrow_sub_fun

/-- info: 'Flick.TypeIndex.not_fun_sub_arrow_type' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.TypeIndex.not_fun_sub_arrow_type

/-- info: 'Flick.TypeIndex.subkind_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.subkind_iff

/-- info: 'Flick.TypeIndex.HasKind.subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.HasKind.subst

/-- info: 'Flick.TypeIndex.AlphaEquiv.preserves_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.AlphaEquiv.preserves_kind

/-- info: 'Flick.TypeIndex.Step.preserves_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.Step.preserves_kind

/-- info: 'Flick.TypeIndex.quoteNeutral_isNeutral' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.TypeIndex.quoteNeutral_isNeutral

/-- info: 'Flick.TypeIndex.evalTraced_quote_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.evalTraced_quote_conv

/-- info: 'Flick.TypeIndex.normTraced_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.normTraced_conv

/-- info: 'Flick.TypeIndex.normTraced_fuel_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.normTraced_fuel_det

/-- info: 'Flick.TypeIndex.normTraced_alpha_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.normTraced_alpha_det

/-- info: 'Flick.TypeIndex.checkConv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.checkConv_sound

/-- info: 'Flick.TypeIndex.map_not_yes_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.map_not_yes_no

/-- info: 'Flick.TypeIndex.map_not_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.map_not_conv

/-- info: 'Flick.TypeIndex.map_id_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.map_id_blocked

/-- info: 'Flick.TypeIndex.map_id_law_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.map_id_law_conv

/-- info: 'Flick.TypeIndex.map_id_law_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.map_id_law_eval

/-- info: 'Flick.TypeIndex.bad_roll_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.TypeIndex.bad_roll_rejected

/-- info: 'Flick.TypeIndex.contra_bad_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.TypeIndex.contra_bad_rejected

/-- info: 'Flick.TypeIndex.noninjective_app_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.noninjective_app_counterexample

/-- info: 'Flick.TypeIndex.unselected_record_obligation_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.unselected_record_obligation_lazy

/-- info: 'Flick.TypeIndex.domain_stop_not_reflexive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.domain_stop_not_reflexive

/-- info: 'Flick.TypeIndex.forged_witness_digest_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.forged_witness_digest_rejected

/-- info: 'Flick.TypeIndex.forged_witness_step_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.forged_witness_step_rejected

/-- info: 'Flick.TypeIndex.add_one_two_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.add_one_two_eq_three

/-- info: 'Flick.TypeIndex.add_one_two_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.add_one_two_conv

/-- info: 'Flick.TypeIndex.add_zero_right_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.add_zero_right_conv

/-- info: 'Flick.TypeIndex.checkConv_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.checkConv_conv

/-- info: 'Flick.TypeIndex.Conv.subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.Conv.subst

/-- info: 'Flick.TypeIndex.checkProof_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.checkProof_sound

/-- info: 'Flick.TypeIndex.replay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.replay_sound

/-- info: 'Flick.Replicate.vec_conv_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Replicate.vec_conv_of_cert

/-- info: 'Flick.Replicate.replicateBody_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Replicate.replicateBody_typed

/-- info: 'Flick.Replicate.replicate_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Replicate.replicate_typed

/-- info: 'Flick.Replicate.replicateRoots_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Replicate.replicateRoots_typed

/-- info: 'Flick.Replicate.replicate_three_add_one_two_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Replicate.replicate_three_add_one_two_typed
