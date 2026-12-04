import Formal.Bytecode.Sim.OpsG

/-!
# Every memory IR operation

The translated instruction of every operation steps like the operation itself.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem stepOp_rel {p : Program} {bp : BProgram} (htr : translate p = .ok bp) {s b : State}
    {f g : Frame} {rest grest : List Frame} {T T1 : Tokens} {x : Local} {y site site' : Nat}
    {bi : BInstr} (hc : OpCtx p bp s b f g rest grest T T1 x y) {op : MemOp}
    (htrans : transOp p op y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x op) (stepInstr bp b g grest bi) := by
  cases op with
  | literal => exact op_literal htr hc htrans
  | construct => exact op_construct htr hc htrans
  | constructWithDicts => exact op_constructWithDicts htr hc htrans
  | project => exact op_project htr hc htrans
  | record => exact op_record htr hc htrans
  | field => exact op_field htr hc htrans
  | match_ => exact op_match htr hc htrans
  | update => exact op_update htr hc htrans
  | closure => exact op_closure htr hc htrans
  | task => exact op_task htr hc htrans
  | await_ => exact op_await htr hc htrans
  | apply => exact op_apply htr hc htrans
  | call => exact op_call htr hc htrans
  | within => exact op_within htr hc htrans
  | readOwnerEvidence => exact op_readOwnerEvidence htr hc htrans
  | withOwnerEvidence => exact op_withOwnerEvidence htr hc htrans
  | global => exact op_global htr hc htrans
  | binary => exact op_binary htr hc htrans
  | not_ => exact op_not htr hc htrans
  | neg => exact op_neg htr hc htrans
  | intrinsic => exact op_intrinsic htr hc htrans
  | dropReuse => exact op_dropReuse htr hc htrans
  | reuse => exact op_reuse htr hc htrans
  | reuseWithDicts => exact op_reuseWithDicts htr hc htrans
  | reuseRecord => exact op_reuseRecord htr hc htrans
  | boxAggregate => exact op_boxAggregate htr hc htrans
  | unboxBorrow => exact op_unboxBorrow htr hc htrans
  | unboxConsume => exact op_unboxConsume htr hc htrans
  | handle => exact op_handle htr hc htrans
  | perform => exact op_perform htr hc htrans
  | serviceTag => exact op_serviceTag htr hc htrans
  | dictionary => exact op_dictionary htr hc htrans
  | method => exact op_method htr hc htrans
  | structure_ => exact op_structure htr hc htrans
  | recoveryResult => exact op_recoveryResult htr hc htrans
  | varMake => exact op_varMake htr hc htrans
  | varGet => exact op_varGet htr hc htrans
  | varSet => exact op_varSet htr hc htrans
  | loop_ => exact op_loop htr hc htrans
  | loopExit => exact op_loopExit htr hc htrans
  | functionBoundary => exact op_functionBoundary htr hc htrans
  | unwrapOption => exact op_unwrapOption htr hc htrans
  | generateStrict => exact op_generateStrict htr hc htrans
  | generateLazy => exact op_generateLazy htr hc htrans
  | yield_ => exact op_yield htr hc htrans
  | seqOpen => exact op_seqOpen htr hc htrans
  | seqNext => exact op_seqNext htr hc htrans
  | label => exact op_label htr hc htrans
  | foreignCall => exact op_foreignCall htrans
  | fieldSlot => exact op_fieldSlot htr hc htrans

end Flick.Bytecode
