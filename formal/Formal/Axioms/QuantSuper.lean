import Formal.Elab.QuantSuper

/-!
# The axioms of the quantified superclass dictionary theorems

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
