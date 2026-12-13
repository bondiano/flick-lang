import Formal.Elab.QuantSuper
import Formal.Elab.QuantCoherence

/-!
# The axioms of the quantified superclass dictionary and coherence theorems

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Elab.quantSuper_dcons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.quantSuper_dcons

/-- info: 'Flick.Elab.appsC_typ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.appsC_typ

/-- info: 'Flick.Elab.quantSuper_elim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.quantSuper_elim

/-- info: 'Flick.Elab.quantSuper_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.quantSuper_transitive

/-- info: 'Flick.Elab.quantSuper_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.quantSuper_eval

/-- info: 'Flick.Elab.quantParam_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.quantParam_intro

/-- info: 'Flick.Elab.quantParam_elim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.quantParam_elim

/-- info: 'Flick.Elab.quantParam_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.quantParam_transitive

/-- info: 'Flick.Elab.quantParam_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.quantParam_eval

/-! ### Quantified superclass entailment coherence (`Formal.Elab.QuantCoherence`) -/

/-- info: 'Flick.Elab.NamedQSpec.alphaRename_toQSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.NamedQSpec.alphaRename_toQSpec

/-- info: 'Flick.Elab.QSpec.AlphaEquiv.inst_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QSpec.AlphaEquiv.inst_iff

/-- info: 'Flick.Elab.QSpec.AlphaEquiv.same_match' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QSpec.AlphaEquiv.same_match

/-- info: 'Flick.Elab.QDict.subst_liftD_dinst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QDict.subst_liftD_dinst

/-- info: 'Flick.Elab.QPath.toLam_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QPath.toLam_eqv

/-- info: 'Flick.Elab.QRedStar.toQEqv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.QRedStar.toQEqv

/-- info: 'Flick.Elab.Coherent.toQCoherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.Coherent.toQCoherent

/-- info: 'Flick.Elab.qent_serves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qent_serves

/-- info: 'Flick.Elab.qclo_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qclo_rep

/-- info: 'Flick.Elab.qcloQ_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qcloQ_rep

/-- info: 'Flick.Elab.qclosed_unique_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qclosed_unique_common

/-- info: 'Flick.Elab.qslot_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qslot_ok

/-- info: 'Flick.Elab.no_cyclic_superclass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.no_cyclic_superclass

/-- info: 'Flick.Elab.no_self_quant_premise' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.no_self_quant_premise

/-- info: 'Flick.Elab.no_circular_instance_slots' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.no_circular_instance_slots

/-- info: 'Flick.Elab.strict_rejects_distinct_quant_overlap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.strict_rejects_distinct_quant_overlap

/-- info: 'Flick.Elab.strict_rejects_quant_global_overlap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.strict_rejects_quant_global_overlap

/-- info: 'Flick.Elab.strict_rejects_quant_struct_overlap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.strict_rejects_quant_struct_overlap

/-- info: 'Flick.Elab.qlemma_6_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qlemma_6_1

/-- info: 'Flick.Elab.qlemma_6_1_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qlemma_6_1_strict

/-- info: 'Flick.Elab.qlemma_6_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qlemma_6_2

/-- info: 'Flick.Elab.qdiamond_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qdiamond_equiv

/-- info: 'Flick.Elab.qdiamond_equiv_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qdiamond_equiv_strict

/-- info: 'Flick.Elab.T6b_quant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6b_quant

/-- info: 'Flick.Elab.T6b_quant_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6b_quant_strict

/-- info: 'Flick.Elab.qent_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qent_eval

/-- info: 'Flick.Elab.qeqv_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qeqv_sem

/-- info: 'Flick.Elab.qdiamond_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.qdiamond_eval_eq

/-- info: 'Flick.Elab.QuantWitness.witness_QCoherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_QCoherent

/-- info: 'Flick.Elab.QuantWitness.witness_diamond_named_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_diamond_named_alpha

/-- info: 'Flick.Elab.QuantWitness.witness_diamond_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_diamond_equiv

/-- info: 'Flick.Elab.QuantWitness.witness_diamond_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_diamond_strict

/-- info: 'Flick.Elab.QuantWitness.witness_transitive_quant_to_plain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_transitive_quant_to_plain

/-- info: 'Flick.Elab.QuantWitness.witness_transitive_quant_to_quant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_transitive_quant_to_quant

/-- info: 'Flick.Elab.QuantWitness.witness_stacked_transformers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_stacked_transformers

/-- info: 'Flick.Elab.QuantWitness.witness_strict_rejects_distinct_quant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_strict_rejects_distinct_quant

/-- info: 'Flick.Elab.QuantWitness.witness_strict_rejects_quant_global' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.witness_strict_rejects_quant_global

/-- info: 'Flick.Elab.QuantWitness.open_diamond_normal_forms_distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.open_diamond_normal_forms_distinct

/--
info: 'Flick.Elab.QuantWitness.alpha_equiv_without_coherence_not_eqv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Flick.Elab.QuantWitness.alpha_equiv_without_coherence_not_eqv
