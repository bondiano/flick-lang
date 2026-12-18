import Formal.Elab.QuantHeldCoherence

/-!
# The axioms of the held and rank-2 quantified constraint theorems

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Elab.HEnt.sv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.HEnt.sv

/-- info: 'Flick.Elab.held_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.held_value

/-- info: 'Flick.Elab.StrictHEnt.held_alone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.StrictHEnt.held_alone

/-- info: 'Flick.Elab.Ev.sv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.Ev.sv

/-- info: 'Flick.Elab.Rel.unfold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Elab.Rel.unfold

/-- info: 'Flick.Elab.sv_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.sv_rel

/-- info: 'Flick.Elab.held_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.held_coherent

/-- info: 'Flick.Elab.T6b_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6b_held

/-- info: 'Flick.Elab.T6b_held_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6b_held_strict

/-- info: 'Flick.Elab.held_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.held_exact

/-- info: 'Flick.Elab.held_exact_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.held_exact_sem

/-- info: 'Flick.Elab.held_exact_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.held_exact_strict
