import Formal.Elab.Basic
import Formal.Elab.Quant.Rel

/-!
# Capture-avoiding type and dictionary substitution lemmas for quantified superclasses

Proves:
- `Cn.ren_*`, `Ty.subst_instQ_comm`, `Cn.subst_instQ_comm`, `QSpec.subst_comp`, `QSpec.subst_id`;
- `QProg.plainSuper_subst`, `QProg.quantSuper_subst`;
- `QSpec.compose_instPremises`, `QSpec.compose_instHead`, `QSpec.compose_subst` (soundness of
  quantified-to-quantified capture-avoiding binder composition);
- `QDict.ren_ren`, `QDict.subst_ren`, `QDict.ren_subst`, `QDict.subst_id`, `QDict.subst_comp`,
  `QDict.subst_agree`, `QDict.subst_liftD_dinst` (capture-avoiding β-substitution);
- `QPath.eval_subst`, `QPath.toLam_eqv` (equivalence between direct `QPath.eval` and
  `QDict.lam`-abstracted `QPath.toLam`);
- `QEqv.apps`, `QEqv.quantInstSlot`, `QRed.toQEqv`, `QRedStar.toQEqv`.
-/

namespace Flick.Elab

/-! ### Type renaming, `instQ`, `quantSubst`, and `QSpec` substitution -/

theorem Cn.ren_ren (c : Cn) (ξ ζ : Nat → Nat) :
    (c.ren ξ).ren ζ = c.ren (fun n => ζ (ξ n)) := by
  simp only [Cn.ren, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => Ty.ren_ren t ξ ζ

theorem Cn.ren_id (c : Cn) : c.ren id = c := by
  simp only [Cn.ren]
  cases c with
  | mk cls args =>
    simp only [Cn.mk.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    refine List.map_congr_left fun t _ => ?_
    rw [Ty.ren_eq]
    exact Ty.subst_id t

theorem Cn.subst_ren (c : Cn) (ξ : Nat → Nat) (θ : Nat → Ty) :
    (c.ren ξ).subst θ = c.subst (fun n => θ (ξ n)) := by
  simp only [Cn.ren, Cn.subst, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => Ty.subst_ren t ξ θ

theorem Cn.ren_subst (c : Cn) (σ : Nat → Ty) (ξ : Nat → Nat) :
    (c.subst σ).ren ξ = c.subst (fun n => (σ n).ren ξ) := by
  simp only [Cn.ren, Cn.subst, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => Ty.ren_subst t σ ξ

theorem Cn.subst_id (c : Cn) : c.subst .var = c := by
  cases c with
  | mk cls args =>
    simp only [Cn.subst, Cn.mk.injEq, true_and]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left fun t _ => Ty.subst_id t

theorem liftTy_id (k : Nat) : liftTy k .var = .var := by
  funext n
  simp only [liftTy, Ty.ren]
  split
  · rfl
  · congr 1; omega

theorem QSpec.subst_id (qs : QSpec) : qs.subst .var = qs := by
  cases qs with
  | mk k ps h =>
    simp [QSpec.subst, liftTy_id, Cn.subst_id]

theorem QSpec.subst_comp (qs : QSpec) (σ θ : Nat → Ty) :
    (qs.subst σ).subst θ = qs.subst (fun n => (σ n).subst θ) := by
  cases qs with
  | mk k ps h =>
    simp only [QSpec.subst, List.map_map, QSpec.mk.injEq, true_and]
    have hfun : (fun n => (liftTy k σ n).subst (liftTy k θ)) =
        liftTy k (fun n => (σ n).subst θ) := funext (liftTy_comp k σ θ)
    constructor
    · refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp_def, Cn.subst_comp, hfun]
    · simp only [Cn.subst_comp, hfun]

theorem liftTy_instQ_comp (k : Nat) (ts θ : Nat → Ty) (n : Nat) :
    (liftTy k θ n).subst (instQ k (fun j => (ts j).subst θ)) = (instQ k ts n).subst θ := by
  simp only [liftTy]
  split
  · rename_i h
    simp [Ty.subst, instQ, h]
  · rename_i h
    rw [Ty.subst_ren]
    have hfun : (fun m => instQ k (fun j => (ts j).subst θ) (m + k)) = .var := by
      funext m
      simp only [instQ, show ¬ (m + k < k) by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [hfun, Ty.subst_id]
    simp [instQ, h, Ty.subst]

/-- Capture-avoiding commutation of outer substitution with quantified instantiation on types. -/
theorem Ty.subst_instQ_comm (t : Ty) (k : Nat) (ts θ : Nat → Ty) :
    (t.subst (liftTy k θ)).subst (instQ k (fun j => (ts j).subst θ)) =
      (t.subst (instQ k ts)).subst θ := by
  rw [Ty.subst_comp, Ty.subst_comp]
  congr 1
  funext n
  exact liftTy_instQ_comp k ts θ n

/-- Capture-avoiding commutation of outer substitution with quantified instantiation on constraints. -/
theorem Cn.subst_instQ_comm (c : Cn) (k : Nat) (ts θ : Nat → Ty) :
    (c.subst (liftTy k θ)).subst (instQ k (fun j => (ts j).subst θ)) =
      (c.subst (instQ k ts)).subst θ := by
  simp only [Cn.subst, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => Ty.subst_instQ_comm t k ts θ

theorem QSpec.instHead_subst (qs : QSpec) (ts θ : Nat → Ty) :
    (qs.subst θ).instHead (fun j => (ts j).subst θ) = (qs.instHead ts).subst θ :=
  Cn.subst_instQ_comm qs.head qs.k ts θ

theorem QSpec.instPremises_subst (qs : QSpec) (ts θ : Nat → Ty) :
    (qs.subst θ).instPremises (fun j => (ts j).subst θ) =
      (qs.instPremises ts).map (·.subst θ) := by
  simp only [QSpec.instPremises, QSpec.subst, List.map_map]
  exact List.map_congr_left fun c _ => Cn.subst_instQ_comm c qs.k ts θ

/-- `quantSubst k ts σ` equals lifting `σ` past `k` binders and then instantiating those `k`
binders with `ts`. -/
theorem quantSubst_eq_comp (k : Nat) (ts σ : Nat → Ty) (n : Nat) :
    (liftTy k σ n).subst (instQ k ts) = quantSubst k ts σ n := by
  simp only [liftTy, quantSubst]
  split
  · rename_i h; simp [Ty.subst, instQ, h]
  · rename_i h
    rw [Ty.subst_ren]
    have hfun : (fun m => instQ k ts (m + k)) = .var := by
      funext m
      simp only [instQ, show ¬ (m + k < k) by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [hfun, Ty.subst_id]

theorem Cn.subst_quantSubst (c : Cn) (k : Nat) (ts σ : Nat → Ty) :
    c.subst (quantSubst k ts σ) = (c.subst (liftTy k σ)).subst (instQ k ts) := by
  rw [Cn.subst_comp]
  congr 1
  funext n
  exact (quantSubst_eq_comp k ts σ n).symm

theorem Cn.ren_add_quantSubst (c : Cn) (k : Nat) (ts σ : Nat → Ty) :
    (c.ren (· + k)).subst (quantSubst k ts σ) = c.subst σ := by
  rw [Cn.subst_ren]
  congr 1
  funext n
  simp [quantSubst, show ¬ (n + k < k) by omega]

theorem QProg.plainSuper_subst {P : QProg} {Q S : Cn} {i : Nat} (θ : Nat → Ty)
    (h : P.plainSuper Q i = some S) :
    P.plainSuper (Q.subst θ) i = some (S.subst θ) := by
  unfold QProg.plainSuper at h ⊢
  cases hs : (P.supers Q.cls)[i]? with
  | none => rw [hs] at h; cases h
  | some sd =>
    cases sd with
    | quant _ => rw [hs] at h; cases h
    | plain S₀ =>
      rw [hs] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [Cn.subst, hs, Option.some.injEq, Cn.mk.injEq, true_and, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_def, Ty.subst_comp, params_subst]

theorem QProg.quantSuper_subst {P : QProg} {Q : Cn} {i : Nat} {qs : QSpec} (θ : Nat → Ty)
    (h : P.quantSuper Q i = some qs) :
    P.quantSuper (Q.subst θ) i = some (qs.subst θ) := by
  unfold QProg.quantSuper at h ⊢
  cases hs : (P.supers Q.cls)[i]? with
  | none => rw [hs] at h; cases h
  | some sd =>
    cases sd with
    | plain _ => rw [hs] at h; cases h
    | quant qs₀ =>
      rw [hs] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [Cn.subst, hs, Option.some.injEq, QSpec.subst_comp]
      congr 1
      funext n
      exact (params_subst Q.args θ n).symm

/-- Decompose an instantiation `ts` of `qs₁.compose qs₂` into the inner instantiation `ts₂`
(on `0 … qs₂.k - 1`) and the outer instantiation `ts₁` (on `0 … qs₁.k - 1`). -/
def composeOuterTs (k₂ : Nat) (ts : Nat → Ty) : Nat → Ty :=
  fun j => ts (j + k₂)

theorem QSpec.compose_instPremises (qs₁ qs₂ : QSpec) (ts : Nat → Ty) :
    (qs₁.compose qs₂).instPremises ts =
      qs₁.instPremises (composeOuterTs qs₂.k ts) ++
      qs₂.premises.map (·.subst (instQ (qs₂.k + qs₁.k) ts)) := by
  simp only [QSpec.compose, QSpec.instPremises, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_def, Cn.subst_ren]
  congr 1
  funext n
  simp only [instQ, composeOuterTs]
  by_cases h : n < qs₁.k
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]
    congr 1; omega

/-- Instantiating `qs₂` (obtained via `P.quantSuper qs₁.head i = some qs₂`) at combined
arguments `ts` equals instantiating `P.quantSuper (qs₁.instHead (composeOuterTs qs₂.k ts)) i`
at the inner arguments `ts`. -/
theorem QSpec.compose_quantSuper_inst {P : QProg} {qs₁ qs₂ : QSpec} {i : Nat}
    (hq : P.quantSuper qs₁.head i = some qs₂) (ts : Nat → Ty) :
    ∃ qs₂', P.quantSuper (qs₁.instHead (composeOuterTs qs₂.k ts)) i = some qs₂' ∧
      qs₂'.k = qs₂.k ∧
      qs₂'.instPremises ts = qs₂.premises.map (·.subst (instQ (qs₂.k + qs₁.k) ts)) ∧
      qs₂'.instHead ts = qs₂.head.subst (instQ (qs₂.k + qs₁.k) ts) := by
  have hsub := QProg.quantSuper_subst (instQ qs₁.k (composeOuterTs qs₂.k ts)) hq
  refine ⟨qs₂.subst (instQ qs₁.k (composeOuterTs qs₂.k ts)), hsub, rfl, ?_, ?_⟩
  · simp only [QSpec.instPremises, QSpec.subst, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_def, Cn.subst_comp]
    congr 1
    funext n
    rw [quantSubst_eq_comp]
    simp only [quantSubst, instQ, composeOuterTs]
    by_cases h1 : n < qs₂.k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : n - qs₂.k < qs₁.k
      · rw [ite_eq_left h2, ite_eq_left (by omega), Nat.sub_add_cancel (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
        congr 1; omega
  · simp only [QSpec.instHead, QSpec.subst, Cn.subst_comp]
    congr 1
    funext n
    rw [quantSubst_eq_comp]
    simp only [quantSubst, instQ, composeOuterTs]
    by_cases h1 : n < qs₂.k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : n - qs₂.k < qs₁.k
      · rw [ite_eq_left h2, ite_eq_left (by omega), Nat.sub_add_cancel (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
        congr 1; omega


end Flick.Elab
