import Formal.Equiv.Specialize

/-!
# The axioms of the theorems about copies for known instances

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Equiv.ctxEquiv_of_rewrites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.ctxEquiv_of_rewrites

/-- info: 'Flick.Equiv.specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.specialize

/-- info: 'Flick.Equiv.specialize_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.specialize_method
