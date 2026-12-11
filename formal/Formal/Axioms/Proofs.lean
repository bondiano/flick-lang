import Formal.Proofs.CheckSound
import Formal.Proofs.Bundles

/-!
# The axioms of the theorems of the logic of `proof`

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.PT.fundamental' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.PT.fundamental

/-- info: 'Flick.PT.terminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.PT.terminates

/-- info: 'Flick.PT.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.PT.check_sound

/-- info: 'Flick.PT.checkAll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.PT.checkAll_sound

/-- info: 'Flick.PT.checkLaw_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.PT.checkLaw_sound

/-- info: 'Flick.PT.bundle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.PT.bundle_sound
