import Formal.LocalState

/-!
# The axioms of the scoped state and callback loan theorems

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.LocalState.mem_discharge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.LocalState.mem_discharge

/-- info: 'Flick.LocalState.nested_loan_local' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.LocalState.nested_loan_local

/-- info: 'Flick.LocalState.nested_loans_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.LocalState.nested_loans_close

/-- info: 'Flick.LocalState.shared_loan_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.LocalState.shared_loan_local

/-- info: 'Flick.LocalState.shared_loan_reads_only' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.LocalState.shared_loan_reads_only

/-- info: 'Flick.LocalState.shared_loan_alone_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.LocalState.shared_loan_alone_pure

/-- info: 'Flick.LocalState.export_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.LocalState.export_safe

/-- info: 'Flick.LocalState.counter_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.LocalState.counter_fresh

/-- info: 'Flick.LocalState.field_loan_freezes_view' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.LocalState.field_loan_freezes_view

/-- info: 'Flick.LocalState.field_loan_local' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.LocalState.field_loan_local
