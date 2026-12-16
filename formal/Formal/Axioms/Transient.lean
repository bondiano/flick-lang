import Formal.Equiv.Transient

/-!
# The axioms of the automatic transient session theorems (`#1055`)

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Transient.session_finish_matches_persistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Transient.session_finish_matches_persistent

/-- info: 'Flick.Transient.session_abort_preserves_orig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Transient.session_abort_preserves_orig

/-- info: 'Flick.Transient.closed_token_never_mutates_in_place' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Transient.closed_token_never_mutates_in_place

/-- info: 'Flick.Equiv.transient_chain_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.transient_chain_ctxEquiv

/-- info: 'Flick.Equiv.transient_fold_ctxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.transient_fold_ctxEquiv
