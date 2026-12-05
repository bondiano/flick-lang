import Formal.Bytecode.Sim.OpsC

/-!
# Operations: boxes, dictionaries, variables, sequences and calls with
destinations
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram} {s b : State} {f g : Frame} {rest grest : List Frame}
  {T T1 : Tokens} {x : Local} {y site site' : Nat} {bi : BInstr}

/-- The operation consumes one local and then computes alike. -/
syntax "take1_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| take1_tac) =>
    `(tactic| (
      simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
      obtain ⟨⟨so, T2⟩, h1, h⟩ := htrans
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocal_rel h1 hc.locals hc.nodup
      have hh := hc.hole hl1 hnd1 hsub1 hfe hge
      clear hfe hge
      op_setup))

/-- The operation borrows one local and then computes alike. -/
syntax "peek1_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| peek1_tac) =>
    `(tactic| (
      simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
      obtain ⟨so, h1, h⟩ := htrans
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, hv, hv'⟩ := getLocal_rel h1 hc.locals hc.nodup
      have hh := hc.hole_same
      op_setup))

theorem op_boxAggregate (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {val : Local} {layout : Option CellLayout}
    (htrans : transOp p (.boxAggregate val layout) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.boxAggregate val layout)) (stepInstr bp b g grest bi) := by
  take1_tac
  simp only [stepInstr, stepOp, hf1, hg1, ActRel, Heap.alloc]
  rel_tac

theorem op_unboxBorrow (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local}
    (htrans : transOp p (.unboxBorrow obj) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.unboxBorrow obj)) (stepInstr bp b g grest bi) := by
  peek1_tac
  simp only [stepInstr, stepOp, hv, hv']
  repeat' split
  all_goals simp only [ActRel]
  all_goals rel_tac

theorem op_unboxConsume (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local}
    (htrans : transOp p (.unboxConsume obj) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.unboxConsume obj)) (stepInstr bp b g grest bi) := by
  take1_tac
  simp only [stepInstr, stepOp, stepUnboxConsume, hf1, hg1]
  cases v <;> simp only <;> (repeat' split) <;> simp only [ActRel] <;> rel_tac

theorem op_serviceTag (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {key : Nat}
    (htrans : transOp p (.serviceTag key) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.serviceTag key)) (stepInstr bp b g grest bi) := by
  simp only [transOp, Except.ok.injEq, Prod.mk.injEq] at htrans
  obtain ⟨rfl, rfl, rfl⟩ := htrans
  have hh := hc.hole_same
  op_setup
  simp only [stepInstr, stepOp, ActRel, Heap.alloc]
  rel_tac

theorem op_label (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {name : Nat}
    (htrans : transOp p (.label name) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.label name)) (stepInstr bp b g grest bi) := by
  simp only [transOp, Except.ok.injEq, Prod.mk.injEq] at htrans
  obtain ⟨rfl, rfl, rfl⟩ := htrans
  have hh := hc.hole_same
  op_setup
  simp only [stepInstr, stepOp, ActRel, Heap.alloc]
  rel_tac

theorem op_method (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {dict : Local} {label : Nat}
    (htrans : transOp p (.method dict label) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.method dict label)) (stepInstr bp b g grest bi) := by
  peek1_tac
  simp only [stepInstr, stepOp, hv, hv']
  repeat' split
  all_goals simp only [ActRel]
  all_goals rel_tac

theorem op_structure (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {expected : Nat}
    (htrans : transOp p (.structure_ obj expected) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.structure_ obj expected)) (stepInstr bp b g grest bi) := by
  peek1_tac
  simp only [stepInstr, stepOp, hv, hv', ActRel, Heap.alloc]
  rel_tac

theorem op_varGet (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {var : Local}
    (htrans : transOp p (.varGet var) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.varGet var)) (stepInstr bp b g grest bi) := by
  take1_tac
  simp only [stepInstr, stepOp, hf1, hg1, State.getVar]
  cases v <;> simp only <;> (repeat' split) <;> simp only [ActRel] <;> rel_tac

theorem op_yield (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {val : Local}
    (htrans : transOp p (.yield_ val) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.yield_ val)) (stepInstr bp b g grest bi) := by
  take1_tac
  simp only [stepInstr, stepOp, hf1, hg1, ActRel]
  rel_tac

theorem op_seqNext (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {iter : Local}
    (htrans : transOp p (.seqNext iter) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.seqNext iter)) (stepInstr bp b g grest bi) := by
  take1_tac
  simp only [stepInstr, stepOp, hf1, hg1, State.getIter]
  cases v <;> simp only <;> (repeat' split) <;> simp only [ActRel, Heap.alloc] <;> rel_tac

theorem op_varMake (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {init : Local}
    (htrans : transOp p (.varMake init) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.varMake init)) (stepInstr bp b g grest bi) := by
  take1_tac
  simp only [stepInstr, stepOp, hf1, hg1, ActRel]
  have hvars : g1.vars = f1.vars := hh.1.choose_spec.1.1
  rw [hvars]
  have hh' := hh.with_vars (s.nextVar :: f1.vars)
  refine store_rel ?_ (by simpa using hm) rfl hh' _
  parts_tac

theorem op_seqOpen (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {src : Local}
    (htrans : transOp p (.seqOpen src) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.seqOpen src)) (stepInstr bp b g grest bi) := by
  take1_tac
  simp only [stepInstr, stepOp, hf1, hg1, ActRel]
  have hiters : g1.iters = f1.iters := hh.1.choose_spec.1.2.1
  rw [hiters]
  have hh' := hh.with_iters (s.nextIter :: f1.iters)
  refine store_rel ?_ (by simpa using hm) rfl hh' _
  parts_tac

end Flick.Bytecode
