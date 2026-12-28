import Formal.LocalControl
import Formal.Refine
import Formal.Refine.Bounds
import Formal.Refine.Numbers
import Formal.Refine.Order
import Formal.Refine.Store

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

/-- info: 'Flick.LocalControl.guard_break_fallthrough' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.LocalControl.guard_break_fallthrough

/-- info: 'Flick.LocalControl.guard_continue_fallthrough' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.LocalControl.guard_continue_fallthrough

/-- info: 'Flick.LocalControl.guard_else_break_fallthrough' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.LocalControl.guard_else_break_fallthrough

/-- info: 'Flick.LocalControl.both_arms_exit_unreachable' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.LocalControl.both_arms_exit_unreachable

/-- info: 'Flick.Refine.snapshot_stable_across_update' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Refine.snapshot_stable_across_update

/-- info: 'Flick.Refine.assignL_break_no_write' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Refine.assignL_break_no_write

/-- info: 'Flick.Refine.assignL_continue_no_write' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Refine.assignL_continue_no_write
