import Formal.Elab.Quant.WitnessProg

/-!
# Concrete `QCoherent` discharge (`witness_QCoherent`)
-/

namespace Flick.Elab.QuantWitness

open Flick.Elab

/-- **Consistency and non-vacuity**: `witnessProg` satisfies every field of `QCoherent`. -/
theorem witness_QCoherent :
    QCoherent witnessProg wLt wSlotLt (· < ·) (· < ·) where
  k1' := witness_insts_k1
  super_serves hs h1 h2 := by
    obtain rfl := witness_serves_eq hs
    rw [h1] at h2; cases h2; exact .refl _
  qsuper_serves {Q H i qsQ qsH ts} hs h1 h2 := by
    obtain rfl := witness_serves_eq hs
    rw [h1] at h2; cases h2
    refine ⟨rfl, rfl, ?_, .refl _⟩
    induction (qsQ.instPremises ts) with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.refl _) ih
  lt_wf := wLt_wf
  lt_trans := wLt_trans
  k5inst {I ins σ Q c} hI hc hs := by
    obtain rfl := witness_serves_eq hs
    rcases I with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | I <;>
      simp only [witnessProg, witnessInsts, Option.some.injEq, reduceCtorEq] at hI <;>
      subst hI <;>
      simp only [List.not_mem_nil, List.mem_singleton] at hc
    all_goals
      subst hc
      left
      simp [cnSize, Cn.subst, Ty.subst, tySize]
      omega
  k5mono {I ins σ₁ σ₂ Q} hI hs1 hs2 c hc := by
    have heq := (witness_serves_eq hs1).symm.trans (witness_serves_eq hs2)
    obtain rfl := witness_serves_eq hs1
    rcases I with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | I <;>
      simp only [witnessProg, witnessInsts, Option.some.injEq, reduceCtorEq] at hI <;>
      subst hI <;>
      simp only [List.not_mem_nil, List.mem_singleton] at hc
    all_goals
      simp only [Cn.mk.injEq, true_and, List.map_cons, List.map_nil, List.cons.injEq,
        and_true, Ty.subst, Ty.app.injEq] at heq
      refine ⟨c.subst σ₁, ?_, .refl _, ?_⟩
      · subst hc; left; simp [cnSize, Cn.subst, Ty.subst, tySize]; omega
      · rw [show c.subst σ₂ = c.subst σ₁ by subst hc; simp [Cn.subst, Ty.subst, heq]]
        exact .refl _
  k5super {Q i S} hs := by
    unfold QProg.plainSuper at hs
    rcases hcls : Q.cls with _ | _ | _ | _ | _ | _ | _ | _ | _ | C <;>
      simp only [witnessProg, witnessSupers, hcls] at hs
    · simp at hs
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
        simpa [Cn.subst, Ty.subst] using wLt_same_arg_lt_cls Q cFunctor (by rw [hcls]; decide)
      | succ _ => simp at hs
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
        simpa [Cn.subst, Ty.subst] using wLt_same_arg_lt_cls Q cApplicative (by rw [hcls]; decide)
      | succ _ => simp at hs
    · cases i <;> simp at hs
    · cases i <;> simp at hs
    · cases i <;> simp at hs
    · rcases i with _ | _ | i <;> simp at hs
      · subst hs
        simpa [Cn.subst, Ty.subst] using wLt_same_arg_lt_cls Q cLeftTrans (by rw [hcls]; decide)
      · subst hs
        simpa [Cn.subst, Ty.subst] using wLt_same_arg_lt_cls Q cRightTrans (by rw [hcls]; decide)
    · cases i <;> simp at hs
    · cases i <;> simp at hs
    · simp at hs
  k5fields hC _ _ := by simp [witnessProg] at hC
  k5qprem {Q i qs ts p} hq hp := by
    unfold QProg.quantSuper at hq
    rcases hcls : Q.cls with _ | _ | _ | _ | _ | _ | _ | _ | _ | C <;>
      simp only [witnessProg, witnessSupers, hcls] at hq
    · simp at hq
    · cases i <;> simp at hq
    · cases i <;> simp at hq
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq
        simp only [QSpec.instPremises, QSpec.subst, qsMonadTrans, List.map_cons, List.map_nil,
          List.mem_singleton] at hp
        subst hp
        left
        have hpos := tySize_pos (params Q.args 0)
        simp [QSpec.instHead, QSpec.subst, qsMonadTrans, cnSize, Cn.subst, Ty.subst,
          liftTy, instQ, tySize, subst_ren_instQ_param]
        omega
      | succ _ => simp at hq
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq
        simp only [QSpec.instPremises, QSpec.subst, qsMonadTrans, List.map_cons, List.map_nil,
          List.mem_singleton] at hp
        subst hp
        left
        have hpos := tySize_pos (params Q.args 0)
        simp [QSpec.instHead, QSpec.subst, qsMonadTrans, cnSize, Cn.subst, Ty.subst,
          liftTy, instQ, tySize, subst_ren_instQ_param]
        omega
      | succ _ => simp at hq
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq
        simp only [QSpec.instPremises, QSpec.subst, qsMonadTrans, List.map_cons, List.map_nil,
          List.mem_singleton] at hp
        subst hp
        left
        have hpos := tySize_pos (params Q.args 0)
        simp [QSpec.instHead, QSpec.subst, qsMonadTrans, cnSize, Cn.subst, Ty.subst,
          liftTy, instQ, tySize, subst_ren_instQ_param]
        omega
      | succ _ => simp at hq
    · rcases i with _ | _ | i <;> simp at hq
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq
        simp only [QSpec.instPremises, QSpec.subst, qsMetaTrans, List.map_cons, List.map_nil,
          List.mem_singleton] at hp
        subst hp
        left
        have hpos := tySize_pos (params Q.args 0)
        simp [QSpec.instHead, QSpec.subst, qsMetaTrans, cnSize, Cn.subst, Ty.subst,
          liftTy, instQ, tySize, subst_ren_instQ_param]
        omega
      | succ _ => simp at hq
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq
        simp only [QSpec.instPremises, QSpec.subst, qsAltTrans, List.map_cons, List.map_nil,
          List.mem_singleton] at hp
        subst hp
        left
        have hpos := tySize_pos (params Q.args 0)
        simp [QSpec.instHead, QSpec.subst, qsAltTrans, cnSize, Cn.subst, Ty.subst,
          liftTy, instQ, tySize, subst_ren_instQ_param]
        omega
      | succ _ => simp at hq
    · simp at hq
  clsLt_wf := Nat.lt_wfRel.wf
  cls_plainSuper {C i S} hs := by
    rcases C with _ | _ | _ | _ | _ | _ | _ | _ | _ | C <;>
      simp only [witnessProg, witnessSupers] at hs
    · simp at hs
    · cases i <;> simp at hs; subst hs; decide
    · cases i <;> simp at hs; subst hs; decide
    · cases i <;> simp at hs
    · cases i <;> simp at hs
    · cases i <;> simp at hs
    · rcases i with _ | _ | i <;> simp at hs <;> (subst hs; decide)
    · cases i <;> simp at hs
    · cases i <;> simp at hs
    · simp at hs
  cls_quantSuper {C i qs} hq := by
    rcases C with _ | _ | _ | _ | _ | _ | _ | _ | _ | C <;>
      simp only [witnessProg, witnessSupers] at hq
    · simp at hq
    · cases i <;> simp at hq
    · cases i <;> simp at hq
    · cases i <;> simp at hq; subst hq; decide
    · cases i <;> simp at hq; subst hq; decide
    · cases i <;> simp at hq; subst hq; decide
    · rcases i with _ | _ | i <;> simp at hq
    · cases i <;> simp at hq; subst hq; decide
    · cases i <;> simp at hq; subst hq; decide
    · simp at hq
  instLt_wf := Nat.lt_wfRel.wf
  inst_slot_acyclic {I ins i s J} hI hsl huse := by
    rcases I with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | I <;>
      simp only [witnessProg, witnessInsts, Option.some.injEq, reduceCtorEq] at hI <;>
      subst hI
    · simp at hsl
    · cases i <;> simp at hsl; subst hsl; cases huse; omega
    · cases i <;> simp at hsl; subst hsl; cases huse; omega
    · simp at hsl
    · cases i <;> simp at hsl; subst hsl
      simp [qapps, QDict.UsesInst] at huse; subst huse; omega
    · cases i <;> simp at hsl; subst hsl
      simp [qapps, QDict.UsesInst] at huse; subst huse; omega
    · cases i <;> simp at hsl; subst hsl
      simp [qapps, QDict.UsesInst] at huse; subst huse; omega
    · cases i <;> simp at hsl; subst hsl
      simp [qapps, QDict.UsesInst] at huse; subst huse; omega
    · cases i <;> simp at hsl; subst hsl
      simp [qapps, QDict.UsesInst] at huse; subst huse; omega
    · rcases i with _ | _ | i <;> simp at hsl <;> (subst hsl; cases huse; omega)
  slotLt_wf := wSlotLt_wf
  slot_fields hC _ _ _ := by simp [witnessProg] at hC
  k6prim hp _ := by simp [witnessProg] at hp
  k6struct hC _ _ _ _ := by simp [witnessProg] at hC
  primStruct hp := by simp [witnessProg] at hp
  primSupers hp := by simp [witnessProg] at hp
  primVar hp := by simp [witnessProg] at hp
  structSupers hC _ := by simp [witnessProg] at hC
  structNoQuant hC _ := by simp [witnessProg] at hC
  fields_serves hC _ _ _ _ := by simp [witnessProg] at hC
  fields_sub hC _ _ := by simp [witnessProg] at hC
  k7_plain {I ins i S_ins} hI hsup := by
    rcases I with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | I <;>
      simp only [witnessProg, witnessInsts, Option.some.injEq, reduceCtorEq] at hI <;>
      subst hI
    · simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
    · cases i with
      | succ _ => simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
      | zero =>
        simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst] at hsup
        subst hsup
        refine ⟨.inst 0, rfl, fun hserv hsupQ => ?_⟩
        exact QEntBound.inst (I := 0) (ins := ⟨cFunctor, [.con tOption], [], []⟩) (σ := .var)
          rfl (.refl _) .nil
    · cases i with
      | succ _ => simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
      | zero =>
        simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst] at hsup
        subst hsup
        refine ⟨.inst 1, rfl, fun hserv hsupQ => ?_⟩
        exact QEntBound.inst (I := 1) (ins := ⟨cApplicative, [.con tOption], [], [.inst 0]⟩)
          (σ := .var) rfl (.refl _) .nil
    · simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
    · cases i with
      | succ _ => simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
      | zero =>
        simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst] at hsup
        subst hsup
        refine ⟨qapps (.inst 3) [.slot (.var 0) 0], rfl, fun {σ Q S} hserv hsupQ => ?_⟩
        obtain rfl := witness_serves_eq hserv
        simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst] at hsupQ
        subst hsupQ
        refine QEntBound.inst (I := 3) (ins := ⟨cFunctor, [.app (.con tReaderT) (.var 0)],
          [⟨cFunctor, [.var 0]⟩], []⟩) (σ := .var) rfl
          (by simp [Ty.subst]; exact .refl _) ?_
        refine QEntBound.given ?_ (.refl _)
        refine QCloBound.super (.given rfl) (by simp [QProg.plainSuper, witnessProg, witnessSupers,
          Cn.subst, params, Ty.subst]) ?_
        left
        simp [cnSize, Cn.subst, Ty.subst, tySize]
        omega
    · cases i with
      | succ _ => simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
      | zero =>
        simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst] at hsup
        subst hsup
        refine ⟨qapps (.inst 4) [.slot (.var 0) 0], rfl, fun {σ Q S} hserv hsupQ => ?_⟩
        obtain rfl := witness_serves_eq hserv
        simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst] at hsupQ
        subst hsupQ
        refine QEntBound.inst (I := 4) (ins := ⟨cApplicative, [.app (.con tReaderT) (.var 0)],
          [⟨cApplicative, [.var 0]⟩], [qapps (.inst 3) [.slot (.var 0) 0]]⟩) (σ := .var) rfl
          (by simp [Ty.subst]; exact .refl _) ?_
        refine QEntBound.given ?_ (.refl _)
        refine QCloBound.super (.given rfl) (by simp [QProg.plainSuper, witnessProg, witnessSupers,
          Cn.subst, params, Ty.subst]) ?_
        left
        simp [cnSize, Cn.subst, Ty.subst, tySize]
        omega
    · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
    · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
    · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
    · rcases i with _ | _ | i
      · simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst] at hsup
        subst hsup
        refine ⟨.inst 7, rfl, fun _ _ => ?_⟩
        exact QEntBound.inst (I := 7) (ins := ⟨cLeftTrans, [.con tReaderT], [],
          [.lam 1 (qapps (.inst 5) [.var 0])]⟩) (σ := .var) rfl (.refl _) .nil
      · simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst] at hsup
        subst hsup
        refine ⟨.inst 8, rfl, fun _ _ => ?_⟩
        exact QEntBound.inst (I := 8) (ins := ⟨cRightTrans, [.con tReaderT], [],
          [.lam 1 (qapps (.inst 5) [.var 0])]⟩) (σ := .var) rfl (.refl _) .nil
      · simp [QProg.plainSuper, witnessProg, witnessSupers] at hsup
  k7_quant {I ins i qs_ins} hI hq := by
    rcases I with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | I <;>
      simp only [witnessProg, witnessInsts, Option.some.injEq, reduceCtorEq] at hI <;>
      subst hI
    · simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
    · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
    · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
    · simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
    · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
    · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
    · cases i with
      | succ _ => simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
      | zero =>
        simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans,
          Cn.subst, liftTy, params, Ty.subst, Ty.ren] at hq
        subst hq
        refine ⟨qapps (.inst 5) [.var 0], rfl, fun _ _ => ?_⟩
        refine QEntBound.inst (I := 5)
          (ins := ⟨cMonad, [.app (.con tReaderT) (.var 0)], [⟨cMonad, [.var 0]⟩],
            [qapps (.inst 4) [.slot (.var 0) 0]]⟩)
          (σ := .var) rfl (by simp [Ty.subst]; exact .refl _) ?_
        exact QEntBound.given (.given rfl) (.refl _)
    · cases i with
      | succ _ => simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
      | zero =>
        simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans,
          Cn.subst, liftTy, params, Ty.subst, Ty.ren] at hq
        subst hq
        refine ⟨qapps (.inst 5) [.var 0], rfl, fun _ _ => ?_⟩
        refine QEntBound.inst (I := 5)
          (ins := ⟨cMonad, [.app (.con tReaderT) (.var 0)], [⟨cMonad, [.var 0]⟩],
            [qapps (.inst 4) [.slot (.var 0) 0]]⟩)
          (σ := .var) rfl (by simp [Ty.subst]; exact .refl _) ?_
        exact QEntBound.given (.given rfl) (.refl _)
    · cases i with
      | succ _ => simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
      | zero =>
        simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans,
          Cn.subst, liftTy, params, Ty.subst, Ty.ren] at hq
        subst hq
        refine ⟨qapps (.inst 5) [.var 0], rfl, fun _ _ => ?_⟩
        refine QEntBound.inst (I := 5)
          (ins := ⟨cMonad, [.app (.con tReaderT) (.var 0)], [⟨cMonad, [.var 0]⟩],
            [qapps (.inst 4) [.slot (.var 0) 0]]⟩)
          (σ := .var) rfl (by simp [Ty.subst]; exact .refl _) ?_
        exact QEntBound.given (.given rfl) (.refl _)
    · rcases i with _ | _ | i <;> simp [QProg.quantSuper, witnessProg, witnessSupers] at hq
  fields_subst hf := by simp [witnessProg] at hf
  prims_subst hp := by simp [witnessProg] at hp


end Flick.Elab.QuantWitness
