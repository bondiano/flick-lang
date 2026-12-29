import Formal.FlatHeap

/-!
# The axioms of the flat lists

The theorems about lists that keep the fields of their items side by side
(`Formal/FlatHeap/FlatList*.lean`), split from `Formal/Axioms/Memory.lean` to
keep each file focused; imported by `Formal.Axioms` so `lake build --wfail`
verifies every `#guard_msgs` pin.
-/

/-- info: 'Flick.FlatHeap.chunks_flatten' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.FlatHeap.chunks_flatten

/-- info: 'Flick.FlatHeap.flatten_chunks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.flatten_chunks

/-- info: 'Flick.FlatHeap.chunks_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.chunks_getElem?

/-- info: 'Flick.FlatHeap.chunks_putAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.chunks_putAt

/-- info: 'Flick.FlatHeap.chunks_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.chunks_append

/-- info: 'Flick.FlatHeap.itemAt_putAt_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.itemAt_putAt_self

/-- info: 'Flick.FlatHeap.itemAt_putAt_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.itemAt_putAt_ne

/-- info: 'Flick.FlatHeap.box_in_place_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.box_in_place_reads

/-- info: 'Flick.FlatHeap.FlatHeap.release_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.release_counted

/-- info: 'Flick.FlatHeap.FlatHeap.takeApart_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.takeApart_counted

/-- info: 'Flick.FlatHeap.FlatHeap.Counted.same_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.Counted.same_view

/-- info: 'Flick.FlatHeap.FlatHeap.makeList_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.makeList_ok

/-- info: 'Flick.FlatHeap.FlatHeap.readItem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.readItem_ok

/-- info: 'Flick.FlatHeap.FlatHeap.dropVal_flatList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.dropVal_flatList

/-- info: 'Flick.FlatHeap.FlatHeap.lendItem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.lendItem_ok

/-- info: 'Flick.FlatHeap.FlatHeap.takeItem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.takeItem_ok

/-- info: 'Flick.FlatHeap.FlatHeap.putItem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.putItem_ok

/-- info: 'Flick.FlatHeap.FlatHeap.append_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.append_ok

/-- info: 'Flick.FlatHeap.FlatHeap.boxItems_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.boxItems_ok

/-- info: 'Flick.FlatHeap.means_of_flatSim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.means_of_flatSim

/-- info: 'Flick.FlatHeap.makeList_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.makeList_means

/-- info: 'Flick.FlatHeap.readItem_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.readItem_means

/-- info: 'Flick.FlatHeap.lendItem_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.lendItem_means

/-- info: 'Flick.FlatHeap.takeItem_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.takeItem_means

/-- info: 'Flick.FlatHeap.putItem_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.putItem_means

/-- info: 'Flick.FlatHeap.mapItem_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.mapItem_means

/-- info: 'Flick.FlatHeap.append_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.append_means

/-- info: 'Flick.FlatHeap.boxItems_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.boxItems_means

/-- info: 'Flick.FlatHeap.FlatHeap.makeList_zero_string_allocs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.makeList_zero_string_allocs

/-- info: 'Flick.FlatHeap.FlatHeap.readItem_zero_string_allocs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.readItem_zero_string_allocs

/-- info: 'Flick.FlatHeap.FlatHeap.lendItem_zero_string_allocs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.lendItem_zero_string_allocs

/-- info: 'Flick.FlatHeap.FlatHeap.takeItem_zero_string_allocs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.takeItem_zero_string_allocs

/-- info: 'Flick.FlatHeap.FlatHeap.putItem_zero_string_allocs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.putItem_zero_string_allocs

/-- info: 'Flick.FlatHeap.FlatHeap.append_zero_string_allocs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.append_zero_string_allocs

/-- info: 'Flick.FlatHeap.FlatHeap.boxItems_zero_string_allocs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FlatHeap.FlatHeap.boxItems_zero_string_allocs
