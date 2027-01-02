import Formal.Contract.Compute
import Formal.Contract.Machine
import Formal.Contract.Ranged
import Formal.Contract.Session
import Formal.Contract.Strict

/-!
# The axioms of the theorems of function contracts

Imported by `Formal.Axioms`.
-/

/-- info: 'Flick.Contract.eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.eval_sound

/-- info: 'Flick.Contract.checkFn_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.checkFn_sound

/-- info: 'Flick.Contract.vacuous_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.vacuous_sound

/-- info: 'Flick.Contract.session_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.session_sound

/-- info: 'Flick.Contract.no_own_contract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.no_own_contract

/-- info: 'Flick.Contract.Run.det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Run.det

/-- info: 'Flick.Contract.Run.ranged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Run.ranged

/-- info: 'Flick.Contract.HoldsOf.wrapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.HoldsOf.wrapped

/-- info: 'Flick.Contract.compute_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.compute_sound

/-- info: 'Flick.Contract.breaks_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.breaks_sound

/-- info: 'Flick.Contract.session_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.session_never

/-- info: 'Flick.Contract.checkFn_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.checkFn_admitted

/-- info: 'Flick.Contract.checkFn_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.checkFn_required

/-- info: 'Flick.Contract.session_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.session_admitted

/-- info: 'Flick.Contract.Machine.reached_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Machine.reached_holds

/-- info: 'Flick.Contract.Machine.step_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Machine.step_holds
