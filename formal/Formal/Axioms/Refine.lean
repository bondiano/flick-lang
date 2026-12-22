import Formal.Refine
import Formal.Refine.Bounds
import Formal.Refine.Numbers
import Formal.Refine.Order

/-! The axioms the logic of `T.prove` and of proven reads depends on. -/

/-- info: 'Flick.Refine.sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Refine.sound

/-- info: 'Flick.Refine.numbers_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.numbers_sound

/-- info: 'Flick.Refine.ordered_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.ordered_sound

/-- info: 'Flick.Refine.proven_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.proven_read

/-- info: 'Flick.Refine.proven_member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.proven_member

/-- info: 'Flick.Refine.repeated_sort' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Refine.repeated_sort
