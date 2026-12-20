import Formal.Equiv.ListFuse

/-!
# The axioms of the `List` fusion contextual equivalence theorems

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Equiv.map_fold_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.map_fold_ctxEquiv

/-- info: 'Flick.Equiv.filter_fold_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.filter_fold_ctxEquiv

/-- info: 'Flick.Equiv.map_filter_fold_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.map_filter_fold_ctxEquiv

/-- info: 'Flick.Equiv.zip_fold_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.zip_fold_ctxEquiv

/-- info: 'Flick.Equiv.zip_all_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.zip_all_ctxEquiv

/-- info: 'Flick.Equiv.zip_map_fold_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.zip_map_fold_ctxEquiv

/-- info: 'Flick.Equiv.zipWith_fold_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.zipWith_fold_ctxEquiv
