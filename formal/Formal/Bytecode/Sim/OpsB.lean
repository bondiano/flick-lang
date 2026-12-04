import Formal.Bytecode.Sim.OpsA

/-!
# Operations: application, owners, globals and scalars
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram} {s b : State} {f g : Frame} {rest grest : List Frame}
  {T T1 : Tokens} {x : Local} {y site site' : Nat} {bi : BInstr}

theorem op_await (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {t : Local}
    (htrans : transOp p (.await_ t) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.await_ t)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨st, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨v, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocal_rel h1 hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1]
  refine act_of_pair ?_
  rel_tac

theorem op_apply (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {fn arg : Local}
    (htrans : transOp p (.apply fn arg) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.apply fn arg)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨sf, T2⟩, h1, ⟨sa, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
    takeLocals_rel (takeToks_cons h1 (takeToks_cons h2 (rfl : takeToks _ [] = .ok ([], _)))) hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1]
  rcases vs with _ | ⟨a, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩ <;> simp only [ActRel] <;>
    first | rel_tac | (refine act_of_pair ?_; rel_tac)

theorem op_binary (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {op : Nat} {l r : Local}
    (htrans : transOp p (.binary op l r) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.binary op l r)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨sl, T2⟩, h1, ⟨sr, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
    takeLocals_rel (takeToks_cons h1 (takeToks_cons h2 (rfl : takeToks _ [] = .ok ([], _)))) hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1]
  rcases vs with _ | ⟨a, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩ <;> simp only [ActRel] <;> rel_tac

theorem op_not (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {a : Local}
    (htrans : transOp p (.not_ a) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.not_ a)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨sa, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨v, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocal_rel h1 hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1]
  cases v <;> simp only [ActRel] <;> rel_tac

theorem op_neg (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {num : Nat} {a : Local}
    (htrans : transOp p (.neg num a) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.neg num a)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨sa, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨v, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocal_rel h1 hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1]
  cases v <;> simp only [ActRel] <;> rel_tac

theorem op_readOwnerEvidence (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y)
    (htrans : transOp p .readOwnerEvidence y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x .readOwnerEvidence) (stepInstr bp b g grest bi) := by
  simp only [transOp, Except.ok.injEq, Prod.mk.injEq] at htrans
  obtain ⟨rfl, rfl, rfl⟩ := htrans
  have hh := hc.hole_same
  op_setup
  simp only [stepInstr, stepOp, ActRel]
  rel_tac

theorem op_within (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {owner : Local} {code : CodeId}
    {args : List Local}
    (htrans : transOp p (.within owner code args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.within owner code args)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨_, -, ⟨so, T2⟩, h1, ⟨as, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
    takeLocals_rel (takeToks_cons h1 h2) hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1]
  rcases vs with _ | ⟨v0, vs⟩
  · simp only [ActRel]; rel_tac
  · cases v0 with
    | owner sel =>
        simp only
        push_tac ({ s with frames := f1 :: rest, currentOwner := sel })
          ({ s with frames := g1 :: grest, mode := .running, continuations := CB, fibers := FIB, currentOwner := sel })
          (code) (vs) (.restoreOwner s.currentOwner x) (.restoreOwner s.currentOwner y)
    | _ => simp only [ActRel]; rel_tac

theorem op_withOwnerEvidence (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {owner : Local} {code : CodeId}
    {args : List Local}
    (htrans : transOp p (.withOwnerEvidence owner code args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.withOwnerEvidence owner code args))
      (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨_, -, ⟨so, T2⟩, h1, ⟨as, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
    takeLocals_rel (takeToks_cons h1 h2) hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1]
  rcases vs with _ | ⟨v0, vs⟩
  · simp only [ActRel]; rel_tac
  · cases v0 with
    | unit =>
        simp only
        push_tac ({ s with frames := f1 :: rest, currentEvidence := none })
          ({ s with frames := g1 :: grest, mode := .running, continuations := CB, fibers := FIB, currentEvidence := none })
          (code) (vs) (.restoreEvidence s.currentEvidence x) (.restoreEvidence s.currentEvidence y)
    | owner oid =>
        simp only
        push_tac ({ s with frames := f1 :: rest, currentEvidence := some oid })
          ({ s with frames := g1 :: grest, mode := .running, continuations := CB, fibers := FIB, currentEvidence := some oid })
          (code) (vs) (.restoreEvidence s.currentEvidence x) (.restoreEvidence s.currentEvidence y)
    | _ => simp only [ActRel]; rel_tac

theorem op_global (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {name : Nat}
    (htrans : transOp p (.global name) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.global name)) (stepInstr bp b g grest bi) := by
  simp only [transOp] at htrans
  split at htrans
  · simp only [Except.ok.injEq, Prod.mk.injEq] at htrans
    obtain ⟨rfl, rfl, rfl⟩ := htrans
    have hh := hc.hole_same
    op_setup
    simp only [stepInstr, stepOp, State.getGlobal, shell_getGlobal htr]
    split
    · simp only [ActRel]; rel_tac
    · simp only [ActRel]; rel_tac
    · split
      · trivial
      · rename_i code _
        push_tac (({ s with frames := f :: rest } : State).setGlobal name none)
          (({ s with frames := g :: grest, mode := .running, continuations := CB, fibers := FIB } : State).setGlobal name none)
          (code) ([]) (.initGlobal name (some x)) (.initGlobal name (some y))
  · simp at htrans

end Flick.Bytecode
