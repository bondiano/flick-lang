import Formal.Representation.Bags
import Formal.Representation.Upload

/-!
# The axioms of the theorems on two representations

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Representation.Preserves.holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Representation.Preserves.holds

/-- info: 'Flick.Representation.Preserves.holds_of_runs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Representation.Preserves.holds_of_runs

/-- info: 'Flick.Representation.Upload.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Representation.Upload.keeps

/-- info: 'Flick.Representation.Upload.bytes_stay_coded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Representation.Upload.bytes_stay_coded

/-- info: 'Flick.Representation.Upload.silence_wrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Representation.Upload.silence_wrong

/-- info: 'Flick.Representation.Upload.law_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Representation.Upload.law_of_runs

/-- info: 'Flick.Representation.Bags.Mixed.union_commutes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Representation.Bags.Mixed.union_commutes

/-- info: 'Flick.Representation.Bags.Mixed.union_commutes_by_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Representation.Bags.Mixed.union_commutes_by_counts

/-- info: 'Flick.Representation.Bags.no_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Representation.Bags.no_first
