import Formal.LocalState
import Formal.Soundness
import Formal.Elab.T6a
import Formal.Elab.Coherence
import Formal.Elab.Conversions
import Formal.Elab.CoreT6a
import Formal.Elab.CoreRun
import Formal.Elab.ClassVariance
import Formal.LetMut
import Formal.LetMut.LazyWitness
import Formal.LetMut.LazyOnce
import Formal.Live.T4Live
import Formal.Live.T1Regions
import Formal.Live.Install
import Formal.Generalization
import Formal.Lemma4
import Formal.IndexedRows
import Formal.InstanceHandlers
import Formal.TypeEquivShape
import Formal.Lazy
import Formal.Refine
import Formal.Refine.Numbers
import Formal.FixedWidth
import Formal.RT.LazyCell
import Formal.Equiv.Context
import Formal.Equiv.All
import Formal.Equiv.Eta
import Formal.Equiv.EtaGlob
import Formal.Equiv.EtaMeth
import Formal.Equiv.EtaInst
import Formal.Equiv.EtaSuper
import Formal.Equiv.EtaInit
import Formal.RecordOrder
import Formal.RecordSpread
import Formal.RecordFields
import Formal.TypeLiterals
import Formal.Axioms.MemoryModel
import Formal.Axioms.Memory
import Formal.Axioms.Bytecode
import Formal.Axioms.TypeIndex
import Formal.Axioms.Proofs
import Formal.Axioms.QuantSuper
import Formal.Axioms.Leases
import Formal.Axioms.QuantHeld
import Formal.Axioms.ListFuse
import Formal.Axioms.Transient
import Formal.Axioms.LocalState
import Formal.Axioms.Capabilities
import Formal.Axioms.UnifiedEffects
import Formal.HotSwap
import Formal.Ownership

/-!
# The axioms of the main theorems

The build fails when a main theorem rests on more than the standard axioms
of Lean: a `sorry` (`sorryAx`) or a new `axiom` changes what `#print axioms`
prints, and `#guard_msgs` turns the difference into an error.
-/

/-- info: 'Flick.T1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.T1

/-- info: 'Flick.T4'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.T4'

/-- info: 'Flick.T1_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.T1_regions

/-- info: 'Flick.T2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.T2a

/-- info: 'Flick.T2b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.T2b

/-- info: 'Flick.T2b_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.T2b_await

/-- info: 'Flick.T3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.T3

/-- info: 'Flick.lemma_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.lemma_6

/-- info: 'Flick.hdl_err_live' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.hdl_err_live

/-- info: 'Flick.Elab.T6a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6a

/-- info: 'Flick.Elab.T6b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6b

/-- info: 'Flick.Elab.T6a_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6a_core

/-- info: 'Flick.Elab.T6b_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6b_core

/-- info: 'Flick.Elab.inferClassVar_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.inferClassVar_sound

/-- info: 'Flick.Elab.Prog.ClsVarOk.super_serves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.Prog.ClsVarOk.super_serves

/-- info: 'Flick.Elab.dict_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.dict_transport

/-- info: 'Flick.Elab.closed_unique_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.closed_unique_common

/-- info: 'Flick.Elab.Cn.Serves.tr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.Cn.Serves.tr

/-- info: 'Flick.Elab.has_dictLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.has_dictLe

/-- info: 'Flick.Elab.T6a_safeUse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.T6a_safeUse

/-- info: 'Flick.T7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.T7

/-- info: 'Flick.MutOk.lzDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MutOk.lzDecl

/-- info: 'Flick.LzSig.typ_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.LzSig.typ_run

/-- info: 'Flick.MutOk.lzAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MutOk.lzAwait

/-- info: 'Flick.MutOk.lzWrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MutOk.lzWrite

/-- info: 'Flick.Elab.Witness.lzSig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Elab.Witness.lzSig

/-- info: 'Flick.lzOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.lzOnce

/-- info: 'Flick.Ty.Equiv.substT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Ty.Equiv.substT

/-- info: 'Flick.Ty.substT_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Ty.substT_equiv

/-- info: 'Flick.Ty.rnm_int_not_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Ty.rnm_int_not_bool

/-- info: 'Flick.Ty.Equiv.row_int_not_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Ty.Equiv.row_int_not_bool

/-- info: 'Flick.Ty.ref_int_not_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Ty.ref_int_not_bool

/-- info: 'Flick.Ty.bound_int_not_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Ty.bound_int_not_bool

/-- info: 'Flick.Ty.rless_removes_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ty.rless_removes_all

/-- info: 'Flick.Row.hBody_store_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Row.hBody_store_bool

/-- info: 'Flick.Row.hBody_var_without' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Row.hBody_var_without

/-- info: 'Flick.Ty.Equiv.kind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ty.Equiv.kind

/-- info: 'Flick.Lazy.L1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Lazy.L1

/-- info: 'Flick.Lazy.L1_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Lazy.L1_once

/-- info: 'Flick.Lazy.L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Lazy.L2

/-- info: 'Flick.RT.R9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RT.R9

/-- info: 'Flick.RT.R9_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RT.R9_again

/-- info: 'Flick.RT.R9_owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.RT.R9_owner

/-- info: 'Flick.Refine.sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Refine.sound

/-- info: 'Flick.Refine.numbers_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Refine.numbers_sound

/-- info: 'Flick.Equiv.o1a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.o1a

/-- info: 'Flick.Equiv.o1b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.o1b

/-- info: 'Flick.Equiv.o1c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.o1c

/-- info: 'Flick.Equiv.o1a_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.o1a_all

/-- info: 'Flick.Equiv.o1c_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.o1c_all

/-- info: 'Flick.Equiv.o2a_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.o2a_all

/-- info: 'Flick.Equiv.EverySim.has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.EverySim.has

/-- info: 'Flick.Equiv.o4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.o4

/-- info: 'Flick.Equiv.o4_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.o4_open

/-- info: 'Flick.Equiv.eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta

/-- info: 'Flick.Equiv.eta_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta_glob

/-- info: 'Flick.Equiv.eta_glob_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta_glob_app

/-- info: 'Flick.Equiv.eta_meth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta_meth

/-- info: 'Flick.Equiv.eta_meth_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta_meth_inst

/-- info: 'Flick.Equiv.eta_meth_dict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta_meth_dict

/-- info: 'Flick.Equiv.eta_meth_super' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta_meth_super

/-- info: 'Flick.Equiv.Ends.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.Ends.init

/-- info: 'Flick.Equiv.eta_glob_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta_glob_init

/-- info: 'Flick.Equiv.eta_meth_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.eta_meth_init

/-- info: 'Flick.Equiv.PSteps.det' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Equiv.PSteps.det

/-- info: 'Flick.Typ.pure_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Typ.pure_eval

/-- info: 'Flick.RecEquiv.setField' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.RecEquiv.setField

/-- info: 'Flick.RecEquiv.matchP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecEquiv.matchP

/-- info: 'Flick.elabSwap_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.elabSwap_canonical

/-- info: 'Flick.MemoryArena.close_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.MemoryArena.close_balance

/-- info: 'Flick.FixedWidth.wrap_inRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FixedWidth.wrap_inRange

/-- info: 'Flick.FixedWidth.wrap_neg_add_cancel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FixedWidth.wrap_neg_add_cancel

/-- info: 'Flick.FixedWidth.safeDiv_min_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FixedWidth.safeDiv_min_neg_one

/-- info: 'Flick.FixedWidth.safeRem_min_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FixedWidth.safeRem_min_neg_one

/-- info: 'Flick.FixedWidth.checkedDiv_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FixedWidth.checkedDiv_sound

/-- info: 'Flick.FixedWidth.lossless_wrap_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.FixedWidth.lossless_wrap_eq

/-- info: 'Flick.FixedWidth.ordNaNLast_greatest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.FixedWidth.ordNaNLast_greatest

/-- info: 'Flick.HotSwap.subsumes_generalize_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.subsumes_generalize_mono

/-- info: 'Flick.HotSwap.not_subsumes_narrow_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.not_subsumes_narrow_poly

/-- info: 'Flick.HotSwap.not_subsumes_widen_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.not_subsumes_widen_effect

/-- info: 'Flick.HotSwap.not_subsumes_narrow_param_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.not_subsumes_narrow_param_cap

/-- info: 'Flick.HotSwap.swap_preserves_cfgTy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.swap_preserves_cfgTy

/-- info: 'Flick.HotSwap.swap_old_frame_and_new_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.swap_old_frame_and_new_call

/-- info: 'Flick.HotSwap.migration_preserves_cfgTy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.migration_preserves_cfgTy

/-- info: 'Flick.HotSwap.migration_rollback_atomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.migration_rollback_atomic

/-- info: 'Flick.HotSwap.migration_in_place_preserves_cfgTy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.migration_in_place_preserves_cfgTy

/-- info: 'Flick.HotSwap.SessionOk.exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.SessionOk.exec

/-- info: 'Flick.HotSwap.SessionOk.swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.SessionOk.swap

/-- info: 'Flick.HotSwap.SessionOk.migrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.SessionOk.migrate

/-- info: 'Flick.HotSwap.old_frame_well_typed_under_extended_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.old_frame_well_typed_under_extended_store

/-- info: 'Flick.HotSwap.hotSwap_progress_unaffected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.HotSwap.hotSwap_progress_unaffected

/-- info: 'Flick.RecordSpread.lookup_overlay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecordSpread.lookup_overlay

/-- info: 'Flick.RecordSpread.overlay_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecordSpread.overlay_congr

/-- info: 'Flick.RecordSpread.overlay_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecordSpread.overlay_assoc

/-- info: 'Flick.RecordSpread.overlay_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecordSpread.overlay_unique

/-- info: 'Flick.RecordSpread.overlay_record_typ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecordSpread.overlay_record_typ

/-- info: 'Flick.RecordSpread.elabOverwritten_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecordSpread.elabOverwritten_result

/-- info: 'Flick.RecordFields.lookup_mapTypes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.RecordFields.lookup_mapTypes

/-- info: 'Flick.RecordFields.visit_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecordFields.visit_exact

/-- info: 'Flick.RecordFields.visit_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.RecordFields.visit_congr

/-- info: 'Flick.TypeLiterals.cons_of_uncons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.TypeLiterals.cons_of_uncons

/-- info: 'Flick.TypeLiterals.rebuild_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.TypeLiterals.rebuild_id

/-- info: 'Flick.TypeLiterals.natSub_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeLiterals.natSub_below

/-- info: 'Flick.TypeLiterals.divRem_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeLiterals.divRem_law

/-- info: 'Flick.Ownership.Step.preserves_wellFormed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.Step.preserves_wellFormed

/-- info: 'Flick.Ownership.Steps.preserves_wellFormed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.Steps.preserves_wellFormed

/-- info: 'Flick.Ownership.no_double_move_non_dup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.no_double_move_non_dup

/-- info: 'Flick.Ownership.once_callable_blocks_reusable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.once_callable_blocks_reusable

/-- info: 'Flick.Ownership.obligation_accounting_scope_exit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.obligation_accounting_scope_exit

/-- info: 'Flick.Ownership.unconsumed_linear_fails_exit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.unconsumed_linear_fails_exit

/-- info: 'Flick.Ownership.loan_blocks_move_and_discharge' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Ownership.loan_blocks_move_and_discharge

/-- info: 'Flick.Ownership.exclusive_loan_blocks_nested_borrow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.exclusive_loan_blocks_nested_borrow

/-- info: 'Flick.Ownership.shared_loan_allows_nested_shared_blocks_exclusive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.shared_loan_allows_nested_shared_blocks_exclusive

/-- info: 'Flick.Ownership.field_loan_freezes_binding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.field_loan_freezes_binding

/-- info: 'Flick.Ownership.shared_field_loan_keeps_binding_readable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.shared_field_loan_keeps_binding_readable

/-- info: 'Flick.Ownership.loan_confined_excludes_handle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.loan_confined_excludes_handle

/-- info: 'Flick.Ownership.channel_handoff_atomic_no_competing_cleanup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.channel_handoff_atomic_no_competing_cleanup

/-- info: 'Flick.Ownership.errdefer_blocks_competing_defer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Ownership.errdefer_blocks_competing_defer

/-- info: 'Flick.typ_returnResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.typ_returnResult

/-- info: 'Flick.returnResult_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.returnResult_ok

/-- info: 'Flick.returnResult_err' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.returnResult_err
