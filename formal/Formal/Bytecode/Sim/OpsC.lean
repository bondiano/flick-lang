import Formal.Bytecode.Sim.OpsB

/-!
# Operations: intrinsics, reuse, boxes, dictionaries, variables and loops
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram} {s b : State} {f g : Frame} {rest grest : List Frame}
  {T T1 : Tokens} {x : Local} {y site site' : Nat} {bi : BInstr}

/-- The standard shape: take the operands `ls` as `ss`, then the same computation. -/
syntax "take_tac" term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| take_tac $h) =>
    `(tactic| (
      obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocals_rel $h hc.locals hc.nodup
      have hh := hc.hole hl1 hnd1 hsub1 hfe hge
      clear hfe hge
      op_setup))

theorem op_intrinsic (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {kind : IntrinsicKind} {args : List Local}
    (htrans : transOp p (.intrinsic kind args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.intrinsic kind args)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨i, T2⟩, hi, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  unfold transIntrinsic at hi
  split at hi
  all_goals first
    | (simp at hi; done)
    | (simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at hi
       obtain ⟨⟨sa, T3⟩, h1, h⟩ := hi
       simp only [Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       take_tac (takeToks_cons h1 (rfl : takeToks _ [] = .ok ([], _)))
       simp only [stepInstr, stepOp, hf1, hg1]
       rcases vs with _ | ⟨v, vs⟩ <;> simp only [stepIntrinsic, ActRel] <;> rel_tac)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at hi
       obtain ⟨rfl, rfl⟩ := hi
       take_tac (rfl : takeToks _ [] = .ok ([], _))
       simp only [stepInstr, stepOp, hf1, hg1, stepIntrinsic, ActRel]
       rel_tac)
    | (simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at hi
       obtain ⟨⟨ss, T3⟩, h1, h⟩ := hi
       simp only [Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       take_tac h1
       simp only [stepInstr, stepOp, hf1, hg1]
       exact stepIntrinsic_rel htr (by parts_tac) (by simpa using hm) rfl hh _ _)

theorem op_dropReuse (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local}
    (htrans : transOp p (.dropReuse obj) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.dropReuse obj)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨so, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨v, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocal_rel h1 hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, stepDropReuse, hf1, hg1]
  repeat' split
  all_goals simp only [ActRel]
  all_goals rel_tac

theorem op_reuseWithDicts (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {tag : Nat}
    {fields dicts : List Local} {rep : ValueRep} {layout : Option CellLayout}
    (htrans : transOp p (.reuseWithDicts obj tag fields dicts rep layout) y T site =
      .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.reuseWithDicts obj tag fields dicts rep layout))
      (stepInstr bp b g grest bi) := by
  simp only [transOp] at htrans
  cases rep with
  | aggregate => simp at htrans
  | cStruct => simp at htrans
  | cell =>
      simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
      obtain ⟨⟨so, T2⟩, h1, ⟨fs, T3⟩, h2, ⟨ds, T4⟩, h3, h⟩ := htrans
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hlen := takeToks_length h2
      take_tac (takeToks_cons h1 (takeToks_append h2 h3))
      rw [← List.cons_append] at hf1 hg1
      simp only [stepInstr, stepOp, stepReuseTagged]
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [hf1, hg1, hlen]
      rcases vs with _ | ⟨cand, allFs⟩
      · simp only [ActRel]; rel_tac
      · simp only
        repeat' split
        all_goals simp only [ActRel, Heap.alloc]
        all_goals rel_tac

theorem op_reuse (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {tag : Nat}
    {fields : List Local} {rep : ValueRep} {layout : Option CellLayout}
    (htrans : transOp p (.reuse obj tag fields rep layout) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.reuse obj tag fields rep layout))
      (stepInstr bp b g grest bi) := by
  simp only [transOp] at htrans
  cases rep with
  | aggregate => simp at htrans
  | cStruct => simp at htrans
  | cell =>
      simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
      obtain ⟨⟨so, T2⟩, h1, ⟨fs, T3⟩, h2, h⟩ := htrans
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hlen := takeToks_length h2
      take_tac (takeToks_cons h1 (takeToks_append h2 (rfl : takeToks _ [] = .ok ([], _))))
      simp only [List.append_nil] at hf1 hg1
      simp only [stepInstr, stepOp, stepReuseTagged]
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [List.append_nil, hf1, hg1, hlen]
      rcases vs with _ | ⟨cand, allFs⟩
      · simp only [ActRel]; rel_tac
      · simp only
        repeat' split
        all_goals simp only [ActRel, Heap.alloc]
        all_goals rel_tac

end Flick.Bytecode
