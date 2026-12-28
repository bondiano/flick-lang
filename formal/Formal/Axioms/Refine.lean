import Formal.LocalControl
import Formal.Refine
import Formal.Refine.Arith
import Formal.Refine.Bounds
import Formal.Refine.LoopBounds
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

/-- info: 'Flick.Refine.diff_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.diff_trans

/-- info: 'Flick.Refine.int32Add_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.int32Add_exact

/-- info: 'Flick.Refine.int32Sub_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.int32Sub_exact

/-- info: 'Flick.Refine.int32Div_pos_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.int32Div_pos_exact

/-- info: 'Flick.Refine.tdiv_nonneg_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.tdiv_nonneg_bounds

/-- info: 'Flick.Refine.diff_bounded_add_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.diff_bounded_add_exact

/-- info: 'Flick.Refine.safeMidpoint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.safeMidpoint_bounds

/-- info: 'Flick.Refine.wrapping_midpoint_counterexample' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Refine.wrapping_midpoint_counterexample

/-- info: 'Flick.Refine.safe_midpoint_at_int_max' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Refine.safe_midpoint_at_int_max

/-- info: 'Flick.Refine.reachable_header_preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Refine.reachable_header_preserves

/-- info: 'Flick.Refine.reachable_proven_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.reachable_proven_read

/-- info: 'Flick.Refine.bsInit_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.bsInit_inv

/-- info: 'Flick.Refine.bsBody_backEdge_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.bsBody_backEdge_preserves

/-- info: 'Flick.Refine.binary_search_reads_proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.binary_search_reads_proven

/-- info: 'Flick.Refine.binary_search_never_out_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.binary_search_never_out_of_reach

/-- info: 'Flick.Refine.non_strict_guard_counterexample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.non_strict_guard_counterexample

/-- info: 'Flick.Refine.broken_continue_counterexample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.broken_continue_counterexample
