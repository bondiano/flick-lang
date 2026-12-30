import Formal.Revision.ContractExamples
import Formal.Revision.Examples
import Formal.Revision.Replayed
import Formal.Revision.Symbolic
import Formal.Revision.Unfolded

/-!
# The axioms of the theorems about two revisions

Imported by `Formal.Axioms`.
-/

/-- info: 'Flick.Contract.Run.alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Run.alike

/-- info: 'Flick.Contract.Within.all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Contract.Within.all

/-- info: 'Flick.Contract.Unchanged.returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Unchanged.returns

/-- info: 'Flick.Contract.Unchanged.allows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Unchanged.allows

/-- info: 'Flick.Contract.Unchanged.promises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Unchanged.promises

/-- info: 'Flick.Contract.unchanged_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.unchanged_sound

/-- info: 'Flick.Contract.Run.unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Run.unfolded

/-- info: 'Flick.Contract.Own.unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Own.unfolded

/-- info: 'Flick.Contract.Den.unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Contract.Den.unique

/-- info: 'Flick.Contract.preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.preserved

/-- info: 'Flick.Contract.still_promised' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Contract.still_promised

/-- info: 'Flick.Contract.preserved_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.preserved_free

/-- info: 'Flick.Contract.Run.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Run.kept

/-- info: 'Flick.Contract.Kept.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Kept.of

/-- info: 'Flick.Contract.Kept.of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Kept.of_agree

/-- info: 'Flick.Contract.Examples.weak_promise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.weak_promise

/-- info: 'Flick.Contract.Examples.narrowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.narrowed

/-- info: 'Flick.Contract.Examples.weakened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.weakened

/-- info: 'Flick.Contract.Examples.changed_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.changed_result

/-- info: 'Flick.Contract.Examples.moved_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.moved_boundary

/-- info: 'Flick.Contract.Examples.hidden_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.hidden_range

/-- info: 'Flick.Contract.Examples.swapped_helpers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.swapped_helpers

/-- info: 'Flick.Contract.Examples.renamed_loop_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.renamed_loop_returns

/-- info: 'Flick.Contract.Examples.renamed_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.renamed_types

/-- info: 'Flick.Contract.Examples.de_morgan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.de_morgan

/-- info: 'Flick.Contract.Examples.call_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.call_kept

/-- info: 'Flick.Contract.RunWith.carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.RunWith.carry

/-- info: 'Flick.Contract.equalTerm_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.equalTerm_run

/-- info: 'Flick.Contract.equalTerm_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.equalTerm_same

/-- info: 'Flick.Contract.Image.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Image.same

/-- info: 'Flick.Contract.Allows.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Allows.exact

/-- info: 'Flick.Contract.sameBody_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.sameBody_of_statement

/-- info: 'Flick.Contract.sameBody_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.sameBody_of_accepted

/-- info: 'Flick.Contract.Examples.swapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.swapped

/-- info: 'Flick.Contract.Examples.kept_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.kept_apart

/-- info: 'Flick.Contract.Examples.assumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.assumed

/-- info: 'Flick.Contract.Examples.dropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.dropped

/-- info: 'Flick.Contract.Examples.other_way' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.other_way

/-- info: 'Flick.Contract.Examples.branch_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.branch_changed

/-- info: 'Flick.Contract.Examples.detour_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.detour_refused

/-- info: 'Flick.Contract.Examples.helper_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.helper_wraps

/-- info: 'Flick.Contract.Examples.not_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.not_admitted

/-- info: 'Flick.Contract.Examples.helper_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.helper_refused

/-- info: 'Flick.Contract.claims_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.claims_follow

/-- info: 'Flick.Contract.domain_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.domain_of_statement

/-- info: 'Flick.Contract.domain_of_premised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.domain_of_premised

/-- info: 'Flick.Contract.guarantee_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.guarantee_of_statement

/-- info: 'Flick.Contract.domain_of_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.domain_of_same

/-- info: 'Flick.Contract.compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.compared

/-- info: 'Flick.Contract.compared_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.compared_contracts

/-- info: 'Flick.Contract.Examples.relaxed_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.relaxed_shown

/-- info: 'Flick.Contract.Examples.called_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.called_shown

/-- info: 'Flick.Contract.Examples.narrowed_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.narrowed_never

/-- info: 'Flick.Contract.Examples.unchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.unchecked

/-- info: 'Flick.Contract.Examples.unchecked_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.unchecked_refused

/-- info: 'Flick.Contract.Separate.apart_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Separate.apart_new

/-- info: 'Flick.Contract.Separate.apart_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Separate.apart_old

/-- info: 'Flick.Contract.Examples.unnamed_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.unnamed_old

/-- info: 'Flick.Contract.Examples.unnamed_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.unnamed_new

/-- info: 'Flick.Contract.Examples.generic_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.generic_shown

/-- info: 'Flick.Contract.Examples.reordered_compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.reordered_compared

/-- info: 'Flick.Contract.Examples.ignoring_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.ignoring_shown

/-- info: 'Flick.Contract.swaps_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.swaps_of_mem

/-- info: 'Flick.Contract.Source.checkNames_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Source.checkNames_sound

/-- info: 'Flick.Contract.Pair.comparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Pair.comparable

/-- info: 'Flick.Contract.Pair.separate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Pair.separate

/-- info: 'Flick.Contract.Pair.asks_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Pair.asks_sound

/-- info: 'Flick.Contract.Pair.compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Pair.compared

/-- info: 'Flick.Contract.Inhabited.of_allowed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Inhabited.of_allowed

/-- info: 'Flick.Contract.not_inhabited_of_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.not_inhabited_of_vacuous

/-- info: 'Flick.Contract.not_inhabited_of_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.not_inhabited_of_never

/-- info: 'Flick.Contract.says_nothing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Contract.says_nothing

/-- info: 'Flick.Contract.Examples.consume_inhabited' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.consume_inhabited

/-- info: 'Flick.Contract.Examples.nobody_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.nobody_vacuous

/-- info: 'Flick.Contract.Examples.nobody_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Contract.Examples.nobody_never
