import Formal.Elab.QuantHeld.Ent

/-!
# Held quantified constraints: type substitution on forms

Composition of substitutions on premises, rank-2 quantified constraints and forms; commutation of
an outer substitution with instantiating a quantified constraint; and the types of the
assumptions of a dictionary lambda's body once its binders are instantiated.
-/

namespace Flick.Elab

theorem Prem.subst_id (p : Prem) : p.subst .var = p := by
  cases p <;> simp [Prem.subst, Cn.subst_id, QSpec.subst_id]

theorem HF.subst_id (F : HF) : F.subst .var = F := by
  cases F with
  | plain c => simp [HF.subst, Cn.subst_id]
  | quant qs =>
    obtain ⟨k, ps, h⟩ := qs
    simp [HF.subst, QSpec2.subst, liftTy_id, Cn.subst_id, Prem.subst_id]

theorem QSpec.toQ2_subst (qs : QSpec) (θ : Nat → Ty) : (qs.subst θ).toQ2 = qs.toQ2.subst θ := by
  simp [QSpec.toQ2, QSpec.subst, QSpec2.subst, Prem.subst, Function.comp_def]

theorem Prem.toHF_subst (p : Prem) (θ : Nat → Ty) : (p.subst θ).toHF = p.toHF.subst θ := by
  cases p <;> simp [Prem.subst, Prem.toHF, HF.subst, QSpec.toQ2_subst]

theorem Prem.subst_comp (p : Prem) (σ θ : Nat → Ty) :
    (p.subst σ).subst θ = p.subst (fun n => (σ n).subst θ) := by
  cases p <;> simp [Prem.subst, Cn.subst_comp, QSpec.subst_comp]

theorem QSpec2.subst_comp (qs : QSpec2) (σ θ : Nat → Ty) :
    (qs.subst σ).subst θ = qs.subst (fun n => (σ n).subst θ) := by
  cases qs with
  | mk k ps h =>
    simp only [QSpec2.subst, List.map_map, QSpec2.mk.injEq, true_and]
    have hfun : (fun n => (liftTy k σ n).subst (liftTy k θ)) =
        liftTy k (fun n => (σ n).subst θ) := funext (liftTy_comp k σ θ)
    constructor
    · refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp_def, Prem.subst_comp, hfun]
    · simp only [Cn.subst_comp, hfun]

theorem HF.subst_comp (F : HF) (σ θ : Nat → Ty) :
    (F.subst σ).subst θ = F.subst (fun n => (σ n).subst θ) := by
  cases F <;> simp [HF.subst, Cn.subst_comp, QSpec2.subst_comp]

theorem Prem.subst_instQ_comm (p : Prem) (k : Nat) (ts θ : Nat → Ty) :
    (p.subst (liftTy k θ)).subst (instQ k (fun j => (ts j).subst θ)) =
      (p.subst (instQ k ts)).subst θ := by
  rw [Prem.subst_comp, Prem.subst_comp]
  congr 1
  funext n
  exact liftTy_instQ_comp k ts θ n

theorem QSpec2.instPrems_subst (qs : QSpec2) (ts θ : Nat → Ty) :
    (qs.subst θ).instPrems (fun j => (ts j).subst θ) = (qs.instPrems ts).map (·.subst θ) := by
  simp only [QSpec2.instPrems, QSpec2.subst, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  show ((p.subst (liftTy qs.k θ)).subst (instQ qs.k _)).toHF = ((p.subst (instQ qs.k ts)).toHF).subst θ
  rw [Prem.subst_instQ_comm, Prem.toHF_subst]

theorem QSpec2.instHead_subst (qs : QSpec2) (ts θ : Nat → Ty) :
    (qs.subst θ).instHead (fun j => (ts j).subst θ) = (qs.instHead ts).subst θ :=
  Cn.subst_instQ_comm qs.head qs.k ts θ

theorem QSpec.toQ2_instPrems (qs : QSpec) (ts : Nat → Ty) :
    qs.toQ2.instPrems ts = (qs.instPremises ts).map .plain := by
  simp [QSpec2.instPrems, QSpec.toQ2, QSpec.instPremises, Prem.subst, Prem.toHF]

theorem QSpec.toQ2_instHead (qs : QSpec) (ts : Nat → Ty) :
    qs.toQ2.instHead ts = qs.instHead ts := rfl

theorem Prem.subst_quantSubst (p : Prem) (k : Nat) (ts σ : Nat → Ty) :
    p.subst (quantSubst k ts σ) = (p.subst (liftTy k σ)).subst (instQ k ts) := by
  rw [Prem.subst_comp]
  congr 1
  funext n
  exact (quantSubst_eq_comp k ts σ n).symm

theorem HF.shift_quantSubst (F : HF) (k : Nat) (ts σ : Nat → Ty) :
    (F.subst fun n => .var (n + k)).subst (quantSubst k ts σ) = F.subst σ := by
  rw [HF.subst_comp]
  congr 1
  funext n
  simp [Ty.subst, quantSubst, show ¬ (n + k < k) by omega]

/-- The assumptions of a body solving `qs`, once its binders are instantiated with `ts` and its
outer variables with `θ`: the premises of `qs.subst θ` at `ts`, then the outer assumptions at
`θ`. -/
theorem QSpec2.bodyGivens_form (qs : QSpec2) (Δ : List HG) (ts θ : Nat → Ty) (k : Nat) (g : HG)
    (h : (qs.bodyGivens Δ)[k]? = some g) :
    (k < qs.prems.length ∧ ((qs.subst θ).instPrems ts)[k]? = some (g.form.subst
      (quantSubst qs.k ts θ))) ∨
    (qs.prems.length ≤ k ∧ ∃ g', Δ[k - qs.prems.length]? = some g' ∧
      g.form.subst (quantSubst qs.k ts θ) = g'.form.subst θ) := by
  simp only [QSpec2.bodyGivens, QSpec2.premGivens] at h
  by_cases hk : k < qs.prems.length
  · left
    refine ⟨hk, ?_⟩
    rw [List.getElem?_append_left (by simpa using hk)] at h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    simp only [QSpec2.instPrems, QSpec2.subst, List.map_map, List.getElem?_map, hp,
      Option.map_some, Function.comp_def, Option.some.injEq]
    rw [← Prem.toHF_subst, Prem.subst_quantSubst]
  · right
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hk)] at h
    simp only [List.length_map, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨g', hg', rfl⟩ := h
    exact ⟨g', hg', HF.shift_quantSubst _ _ _ _⟩

theorem QSpec2.head_quantSubst (qs : QSpec2) (ts θ : Nat → Ty) :
    qs.head.subst (quantSubst qs.k ts θ) = (qs.subst θ).instHead ts :=
  Cn.subst_quantSubst qs.head qs.k ts θ

end Flick.Elab
