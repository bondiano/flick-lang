import Formal.TyReach

/-!
# How substitutions of types compose, and congruence under substitution

Substitutions and renamings of types compose (`Ty.substT_comp`, `Ty.ren_ren`), the identity
changes nothing (`Ty.substT_ident`), and the congruence `Ty.Equiv` survives a substitution
(`Ty.Equiv.substT`). The laws go through renamings first: `Ty.substT_ren` and `Ty.ren_substT`
before `Ty.substT_comp`. Two substitutions are compared at what they put for each atom
(`Atom.substTy`), since none moves `o`.
-/

namespace Flick

/-- Substituting after a renaming: the chain to `Ty.substT_comp` under a binder. -/
theorem Ty.substT_ren (t : Ty) (ξ : Atom → Atom) (σ : Atom → Ty) :
    (t.ren ξ).substT σ = t.substT fun a => (ξ a).substTy σ := by
  induction t generalizing ξ σ with
  | tvar | rg => exact Atom.ty_substT _ _
  | all k t ih =>
    simp only [Ty.ren, Ty.substT, ih]
    congr 1
    apply Ty.substT_congr'
    intro a
    rcases liftA_cases k ξ a with ⟨i, hi, rfl, he⟩ | ⟨c, rfl⟩
    · simp [Atom.substTy, he, liftT, hi]
    · cases c with
      | o => rfl
      | v i =>
        show Atom.substTy (liftT k σ) (liftA k ξ (.v (i + k))) =
          liftT k (fun a => (ξ a).substTy σ) (.v (i + k))
        rw [liftA_v, Atom.up_substTy_liftT, liftT_v]
      | r p =>
        show Atom.substTy (liftT k σ) ((ξ (.r p)).up k) = ((ξ (.r p)).substTy σ).up k
        rw [Atom.up_substTy_liftT]
  | arrow a φ b C iha ihφ ihb =>
    cases h : φ.isStage <;>
      simp [Ty.ren, Ty.substS, Caps.substT_comp, Atom.ty_substT, h, Ty.isStage_ren, iha, ihφ, ihb]
  | _ => simp_all [Ty.ren, Ty.substT, Caps.substT_comp, Atom.ty_substT]

theorem Ty.ren_ren (t : Ty) (ξ ξ' : Atom → Atom) :
    (t.ren ξ).ren ξ' = t.ren fun a => (ξ a).renA ξ' := by
  rw [Ty.ren_eq (t.ren ξ), Ty.substT_ren, Ty.ren_eq t]
  simp only [Atom.substTy_ty]

/-- A renaming reads only what it puts for each variable and run-time region. -/
theorem Ty.ren_congr' {ξ ξ' : Atom → Atom} (h : ∀ a : Atom, a.renA ξ = a.renA ξ') (t : Ty) :
    t.ren ξ = t.ren ξ' := by
  rw [Ty.ren_eq, Ty.ren_eq]
  exact Ty.substT_congr' (fun a => by rw [Atom.substTy_ty, Atom.substTy_ty, h]) t

/-- Renaming under `k` binders what was shifted past them. -/
theorem Ty.up_ren_liftA (T : Ty) (k : Nat) (ξ : Atom → Atom) :
    (T.up k).ren (liftA k ξ) = (T.ren ξ).up k := by
  simp only [Ty.up, Ty.ren_ren]
  apply Ty.ren_congr'
  intro a
  cases a with
  | o => rfl
  | v i => exact (Atom.up_renA k ξ (.v i)).trans (Atom.renA_up k _).symm
  | r p => exact (Atom.up_renA k ξ (.r p)).trans (Atom.renA_up k _).symm

theorem Ty.ren_substT (t : Ty) (σ : Atom → Ty) (ξ : Atom → Atom) :
    (t.substT σ).ren ξ = t.substT fun a => (σ a).ren ξ := by
  induction t generalizing σ ξ with
  | all k t ih =>
    simp only [Ty.ren, Ty.substT, ih]
    congr 1
    apply Ty.substT_congr'
    intro a
    rcases liftA_cases k ξ a with ⟨i, hi, rfl, -⟩ | ⟨c, rfl⟩
    · simp [Atom.substTy, liftT, hi, Ty.ren, liftA, Atom.ty]
    · cases c with
      | o => rfl
      | v i =>
        simp only [Atom.up, Atom.substTy]
        rw [liftT_v, liftT_v]
        exact Ty.up_ren_liftA _ k ξ
      | r p =>
        simp only [Atom.up, Atom.substTy, liftT]
        exact Ty.up_ren_liftA _ k ξ
  | arrow a φ b C iha ihφ ihb =>
    cases h : φ.isStage <;>
      simp_all [Ty.substT, Caps.substT_comp, Ty.ren_eq, Ty.isStage_substT]
  | _ => simp_all [Ty.substT, Caps.substT_comp, Ty.ren_eq]

theorem Ty.up_comm (t : Ty) (k : Nat) (σ : Atom → Ty) :
    (t.up k).substT (liftT k σ) = (t.substT σ).up k := by
  simp only [Ty.up, Ty.substT_ren, Ty.ren_substT]
  apply Ty.substT_congr'
  intro c
  cases c with
  | o => rfl
  | v i => exact liftT_up k σ (.v i)
  | r p => exact liftT_up k σ (.r p)

theorem liftT_comp (k : Nat) (σ σ' : Atom → Ty) (a : Atom) :
    (liftT k σ a).substT (liftT k σ') = liftT k (fun b => (σ b).substT σ') a := by
  cases a with
  | v i =>
    by_cases hi : i < k
    · simp [liftT, hi, Ty.substT]
    · simp only [liftT, hi, ite_false]; exact Ty.up_comm _ k σ'
  | r p => simp only [liftT]; exact Ty.up_comm _ k σ'
  | o => simp only [liftT]; exact Ty.up_comm _ k σ'

theorem Ty.substT_comp (t : Ty) (σ σ' : Atom → Ty) :
    (t.substT σ).substT σ' = t.substT fun a => (σ a).substT σ' := by
  induction t generalizing σ σ' with
  | all k t ih =>
    simp only [Ty.substT, ih]
    congr 2; funext a
    exact liftT_comp k σ σ' a
  | arrow a φ b C iha ihφ ihb =>
    cases h : φ.isStage <;>
      simp [Ty.substS, Caps.substT_comp, h, Ty.isStage_substT, iha, ihφ, ihb]
  | _ => simp_all [Ty.substT, Caps.substT_comp]

theorem Ty.substS_comp (φ : Ty) (σ σ' : Atom → Ty) :
    (φ.substS σ).substS σ' = φ.substS fun a => (σ a).substT σ' := by
  cases h : φ.isStage <;> simp [Ty.substS, h, Ty.isStage_substT, Ty.substT_comp]

theorem liftT_ident (k : Nat) : liftT k Ty.ident = Ty.ident := by
  funext a
  cases a with
  | v i =>
    simp only [liftT]
    split
    · rfl
    · simp only [Ty.ident, Ty.up, Ty.ren, Atom.up, Atom.ty]; congr 1; omega
  | r p => rfl
  | o => exact Ty.up_oty k

theorem Ty.substT_ident (t : Ty) : t.substT Ty.ident = t := by
  induction t with
  | all k t ih => simp [Ty.substT, liftT_ident, ih]
  | arrow a φ b C iha ihφ ihb => simp [Ty.substS, Caps.substT_ident, iha, ihφ, ihb]
  | _ => simp_all [Ty.substT, Ty.ident, Caps.substT_ident]

theorem Ty.substS_ident (φ : Ty) : φ.substS Ty.ident = φ := by
  simp [Ty.substS, Ty.substT_ident]

/-! ## Congruence under substitution -/

theorem Ty.Equiv.reach {a b : Ty} (h : Ty.Equiv a b) : a.reach = b.reach := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | run_comm r s => funext x; simp [Ty.reach, or_comm]
  | run_assoc r s t => funext x; simp [Ty.reach, or_assoc]
  | run_idem r _ => funext x; simp [Ty.reach]
  | run_nil r _ => funext x; simp [Ty.reach, Caps.none]
  | _ => simp_all [Ty.reach]

/-- Congruence keeps a stage term one, and anything else no stage. -/
theorem Ty.Equiv.isStage {a b : Ty} (h : Ty.Equiv a b) : a.isStage = b.isStage := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | run_idem r hr | run_nil r hr | rless_none r hr => exact hr.isStage.symm
  | _ => rfl

theorem Ty.Equiv.substS {φ φ' : Ty} (h : Ty.Equiv φ φ') {σ : Atom → Ty}
    (ih : Ty.Equiv (φ.substT σ) (φ'.substT σ)) : Ty.Equiv (φ.substS σ) (φ'.substS σ) := by
  unfold Ty.substS; rw [h.isStage]; split
  · exact ih
  · exact h

theorem Ty.Equiv.substT {a b : Ty} (h : Ty.Equiv a b) (σ : Atom → Ty) :
    Ty.Equiv (a.substT σ) (b.substT σ) := by
  induction h generalizing σ with
  | refl => exact .refl
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ σ) (ih₂ σ)
  | arrow _ hφ _ ih₁ ih₂ ih₃ => exact .arrow (ih₁ σ) (hφ.substS (ih₂ σ)) (ih₃ σ)
  | ref _ ih => exact .ref (ih σ)
  | funcRef _ ih => exact .funcRef (ih σ)
  | tapp _ _ ih₁ ih₂ => exact .tapp (ih₁ σ) (ih₂ σ)
  | rcons _ _ ih₁ ih₂ => exact .rcons (ih₁ σ) (ih₂ σ)
  | eff _ _ _ ih₁ ih₂ ih₃ => exact .eff (ih₁ σ) (ih₂ σ) (ih₃ σ)
  | errors _ ih => exact .errors (ih σ)
  | lazy _ _ _ ih₁ ih₂ ih₃ => exact .lazy (ih₁ σ) (ih₂ σ) (ih₃ σ)
  | lazyCell _ _ _ ih₁ ih₂ ih₃ => exact .lazyCell (ih₁ σ) (ih₂ σ) (ih₃ σ)
  | hnd _ ih => exact .hnd (ih σ)
  | owner _ ih => exact .owner (ih σ)
  | dict _ ih => exact .dict (ih σ)
  | @all k _ _ _ ih => exact .all (ih (liftT k σ))
  | rnm _ ih => exact .rnm (ih σ)
  | run _ _ ih₁ ih₂ => exact .run (ih₁ σ) (ih₂ σ)
  | rless G _ ih => exact .rless G (ih σ)
  | rt _ _ ih₁ ih₂ => exact .rt (ih₁ σ) (ih₂ σ)
  | rtob _ _ _ ih₁ ih₂ ih₃ => exact .rtob (ih₁ σ) (ih₂ σ) (ih₃ σ)
  | run_comm r s => exact .run_comm (r.substT σ) (s.substT σ)
  | run_assoc r s t => exact .run_assoc (r.substT σ) (s.substT σ) (t.substT σ)
  | run_idem r hr => exact .run_idem (r.substT σ) (hr.substT σ)
  | run_nil r hr => exact .run_nil (r.substT σ) (hr.substT σ)
  | rless_nil G => exact .rless_nil G
  | rless_none r hr => exact .rless_none (r.substT σ) (hr.substT σ)
  | rless_run G r s => exact .rless_run G (r.substT σ) (s.substT σ)
  | rless_merge G H r => exact .rless_merge G H (r.substT σ)
  | rless_keep G N a h => exact .rless_keep G N (a.substT σ) h
  | rless_drop G N a h =>
    simpa only [Ty.substT, Caps.substT_reach] using Ty.Equiv.rless_drop G N (a.substT σ) h
  | caps_nil => simpa only [Ty.substT, Caps.none_substT] using Ty.Equiv.caps_nil
  | caps_union C D =>
    simpa only [Ty.substT, Caps.union_substT] using Ty.Equiv.caps_union (C.substT σ) (D.substT σ)
  | rless_caps G C => exact .rless_caps G (C.substT σ)

theorem Ty.Equiv.ren {a b : Ty} (h : Ty.Equiv a b) (ξ : Atom → Atom) :
    Ty.Equiv (a.ren ξ) (b.ren ξ) := by
  simpa only [Ty.ren_eq] using h.substT (fun a => (ξ a).ty)

theorem Ty.Equiv.up {a b : Ty} (h : Ty.Equiv a b) (k : Nat) :
    Ty.Equiv (a.up k) (b.up k) := h.ren (Atom.up k)

end Flick
