import Formal.LeaseSafe

/-!
# The axioms of the theorems of leases

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.canonical_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.canonical_lease

/-- info: 'Flick.useLease_preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.useLease_preservation

/-- info: 'Flick.lease_no_use_after_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.lease_no_use_after_close

/-- info: 'Flick.lease_result_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.lease_result_free

/-- info: 'Flick.lease_not_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.lease_not_result
