import Formal.Equiv.ListFuse.Terms

namespace Flick.Equiv

/-! ## Operational join relation and `ctxEquiv_of_pure_join` -/

section PureJoin

open Flick.Elab

/-- A `.drec` spine node that cannot type as `.dfs` regardless of substitution. -/
def _root_.Flick.Tm.BadDrecSpine : Tm → Prop
  | .rnil | .var _ => False
  | .rcons _ _ r => r.BadDrecSpine
  | _ => True

/-- `e` contains an ill-formed `.drec` spine outside any `.acons` branch body. -/
def _root_.Flick.Tm.HasBadDrecOuter : Tm → Prop
  | .var _ | .lit _ | .loc _ | .const _ | .ctor _ | .rnil | .anil | .todo
  | .cap _ | .own _ | .glob _ | .kont _ _ | .hole _ => False
  | .lam b | .fix b | .task b | .await b | .lazy b | .force b | .raise b
  | .scope b | .inside _ b | .proj b _ | .hdone _ b | .unw _ _ b | .settle _ b =>
      b.HasBadDrecOuter
  | .drec _ r => r.BadDrecSpine ∨ r.HasBadDrecOuter
  | .app a b | .let_ a b | .letrec a b | .rcons _ a b | .update a _ b
  | .match_ a b | .try_ a b | .handle a b | .hres _ _ a b | .hkeep _ _ _ a b =>
      a.HasBadDrecOuter ∨ b.HasBadDrecOuter
  | .acons _ _ r => r.HasBadDrecOuter
  | .aguard _ g b r => g.HasBadDrecOuter ∨ b.HasBadDrecOuter ∨ r.HasBadDrecOuter
  | .hdl _ a b c | .hwith _ _ _ a b c | .hkarm _ _ _ a b c =>
      a.HasBadDrecOuter ∨ b.HasBadDrecOuter ∨ c.HasBadDrecOuter
  | .hctl _ _ _ _ _ a b c d =>
      a.HasBadDrecOuter ∨ b.HasBadDrecOuter ∨ c.HasBadDrecOuter ∨ d.HasBadDrecOuter

theorem BadDrecSpine.rename {r : Tm} (h : r.BadDrecSpine) (ξ : Nat → Nat) :
    (r.rename ξ).BadDrecSpine := by
  induction r with
  | rnil | var => cases h
  | rcons _ _ _ _ ih => exact ih h
  | _ => simp [Tm.rename, Tm.BadDrecSpine]

theorem BadDrecSpine.subst {r : Tm} (h : r.BadDrecSpine) (σ : Nat → Tm) :
    (r.subst σ).BadDrecSpine := by
  induction r with
  | rnil | var => cases h
  | rcons _ _ _ _ ih => exact ih h
  | _ => simp [Tm.subst, Tm.BadDrecSpine]

theorem HasBadDrecOuter.rename {e : Tm} (h : e.HasBadDrecOuter) (ξ : Nat → Nat) :
    (e.rename ξ).HasBadDrecOuter := by
  induction e generalizing ξ with
  | var | lit | loc | const | ctor | rnil | anil | todo | cap | own | glob | kont | hole =>
    cases h
  | drec _ r ih =>
    rcases h with h | h
    · exact .inl (BadDrecSpine.rename h ξ)
    · exact .inr (ih h ξ)
  | acons _ _ _ _ ihr => exact ihr h ξ
  | lam _ ih => exact ih h (liftR 1 ξ)
  | fix _ ih => exact ih h (liftR 2 ξ)
  | scope _ ih => exact ih h (liftR 1 ξ)
  | task _ ih | await _ ih | lazy _ ih | force _ ih | raise _ ih
  | inside _ _ ih | proj _ _ ih | hdone _ _ ih | unw _ _ _ ih | settle _ _ ih =>
    exact ih h ξ
  | let_ _ _ ih₁ ih₂ => exact h.elim (fun h => .inl (ih₁ h ξ)) (fun h => .inr (ih₂ h (liftR 1 ξ)))
  | letrec _ _ ih₁ ih₂ =>
    exact h.elim (fun h => .inl (ih₁ h (liftR 2 ξ))) (fun h => .inr (ih₂ h (liftR 1 ξ)))
  | app _ _ ih₁ ih₂ | rcons _ _ _ ih₁ ih₂ | update _ _ _ ih₁ ih₂ | match_ _ _ ih₁ ih₂
  | try_ _ _ ih₁ ih₂ | handle _ _ ih₁ ih₂ | hres _ _ _ _ ih₁ ih₂ | hkeep _ _ _ _ _ ih₁ ih₂ =>
    exact h.elim (fun h => .inl (ih₁ h ξ)) (fun h => .inr (ih₂ h ξ))
  | aguard p _ _ _ ih₁ ih₂ ih₃ =>
    rcases h with h | h | h
    · exact .inl (ih₁ h (liftR p.binds ξ))
    · exact .inr (.inl (ih₂ h (liftR p.binds ξ)))
    · exact .inr (.inr (ih₃ h ξ))
  | hdl _ _ _ _ ih₁ ih₂ ih₃ | hwith _ _ _ _ _ _ ih₁ ih₂ ih₃ | hkarm _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    rcases h with h | h | h
    · exact .inl (ih₁ h ξ)
    · exact .inr (.inl (ih₂ h ξ))
    · exact .inr (.inr (ih₃ h ξ))
  | hctl _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    rcases h with h | h | h | h
    · exact .inl (ih₁ h ξ)
    · exact .inr (.inl (ih₂ h ξ))
    · exact .inr (.inr (.inl (ih₃ h ξ)))
    · exact .inr (.inr (.inr (ih₄ h ξ)))

theorem HasBadDrecOuter.subst {e : Tm} (h : e.HasBadDrecOuter) (σ : Nat → Tm) :
    (e.subst σ).HasBadDrecOuter := by
  induction e generalizing σ with
  | var | lit | loc | const | ctor | rnil | anil | todo | cap | own | glob | kont | hole =>
    cases h
  | drec _ r ih =>
    rcases h with h | h
    · exact .inl (BadDrecSpine.subst h σ)
    · exact .inr (ih h σ)
  | acons _ _ _ _ ihr => exact ihr h σ
  | lam _ ih => exact ih h (liftS 1 σ)
  | fix _ ih => exact ih h (liftS 2 σ)
  | scope _ ih => exact ih h (liftS 1 σ)
  | task _ ih | await _ ih | lazy _ ih | force _ ih | raise _ ih
  | inside _ _ ih | proj _ _ ih | hdone _ _ ih | unw _ _ _ ih | settle _ _ ih =>
    exact ih h σ
  | let_ _ _ ih₁ ih₂ => exact h.elim (fun h => .inl (ih₁ h σ)) (fun h => .inr (ih₂ h (liftS 1 σ)))
  | letrec _ _ ih₁ ih₂ =>
    exact h.elim (fun h => .inl (ih₁ h (liftS 2 σ))) (fun h => .inr (ih₂ h (liftS 1 σ)))
  | app _ _ ih₁ ih₂ | rcons _ _ _ ih₁ ih₂ | update _ _ _ ih₁ ih₂ | match_ _ _ ih₁ ih₂
  | try_ _ _ ih₁ ih₂ | handle _ _ ih₁ ih₂ | hres _ _ _ _ ih₁ ih₂ | hkeep _ _ _ _ _ ih₁ ih₂ =>
    exact h.elim (fun h => .inl (ih₁ h σ)) (fun h => .inr (ih₂ h σ))
  | aguard p _ _ _ ih₁ ih₂ ih₃ =>
    rcases h with h | h | h
    · exact .inl (ih₁ h (liftS p.binds σ))
    · exact .inr (.inl (ih₂ h (liftS p.binds σ)))
    · exact .inr (.inr (ih₃ h σ))
  | hdl _ _ _ _ ih₁ ih₂ ih₃ | hwith _ _ _ _ _ _ ih₁ ih₂ ih₃ | hkarm _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    rcases h with h | h | h
    · exact .inl (ih₁ h σ)
    · exact .inr (.inl (ih₂ h σ))
    · exact .inr (.inr (ih₃ h σ))
  | hctl _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    rcases h with h | h | h | h
    · exact .inl (ih₁ h σ)
    · exact .inr (.inl (ih₂ h σ))
    · exact .inr (.inr (.inl (ih₃ h σ)))
    · exact .inr (.inr (.inr (ih₄ h σ)))

theorem Frame.plug_hasBadDrecOuter {F : Frame} {x y : Tm} (hx : ¬ x.HasBadDrecOuter)
    (hy : (F.plug x).HasBadDrecOuter) : (F.plug y).HasBadDrecOuter := by
  cases F <;> simp only [Frame.plug, Tm.HasBadDrecOuter] at hy ⊢ <;> grind

theorem plug_hasBadDrecOuter {E : List Frame} {x y : Tm} (hx : ¬ x.HasBadDrecOuter) :
    (plug E x).HasBadDrecOuter → (plug E y).HasBadDrecOuter := by
  induction E generalizing x y with
  | nil => exact fun h => (hx h).elim
  | cons F E ih =>
    intro h
    simp only [Flick.plug] at h ⊢
    by_cases hFx : (F.plug x).HasBadDrecOuter
    · have hFy : (F.plug y).HasBadDrecOuter := Frame.plug_hasBadDrecOuter hx hFx
      exact plug_hasBadDrecOuter_mono (F.plug y) hFy
    · exact ih hFx h
where
  plug_hasBadDrecOuter_mono {E : List Frame} (z : Tm) (hz : z.HasBadDrecOuter) :
      (plug E z).HasBadDrecOuter := by
    induction E generalizing z with
    | nil => exact hz
    | cons F E ih =>
      apply ih
      cases F <;> simp only [Frame.plug, Tm.HasBadDrecOuter] <;> simp [hz]

theorem dfs_noBadDrecSpine {S : Sig} {Ψ Θ Γ r fs} (h : Typ S Ψ Θ Γ r (.dfs fs)) :
    ¬ r.BadDrecSpine := by
  generalize hj : J.dfs fs = j at h
  induction h generalizing fs with
  | dnil => cases hj; exact id
  | dcons _ _ _ ih => cases hj; exact ih rfl
  | _ => cases hj

theorem typ_noBadDrecOuter {S : Sig} :
    ∀ {Ψ Θ Γ e j}, Typ S Ψ Θ Γ e j → ¬ e.HasBadDrecOuter := by
  intro Ψ Θ Γ e j h
  induction h with
  | drec _ _ hr _ _ ihr =>
    intro hb; exact hb.elim (dfs_noBadDrecSpine hr) ihr
  | hctl _ _ _ _ _ _ _ _ _ hk _ _ _ _ _ _ _ _ _ ih_al ih_rf ih_pt ih_a =>
    intro hb
    rcases hb with h | h | h | h
    · exact ih_al h
    · exact ih_rf h
    · exact ih_a h
    · rw [hk] at h
      exact ih_pt (plug_hasBadDrecOuter (by simp [Tm.HasBadDrecOuter]) h)
  | hres _ _ _ ha _ _ _ _ _ ih_b ih_a =>
    intro hb
    rcases hb with h | h
    · rw [ha] at h
      exact ih_a (plug_hasBadDrecOuter (by simp [Tm.HasBadDrecOuter]) h)
    · exact ih_b h
  | hkarm _ _ _ _ _ hk _ _ _ _ _ _ _ _ ih_al ih_pt ih_a =>
    intro hb
    rcases hb with h | h | h
    · exact ih_al h
    · exact ih_a h
    · rw [hk] at h
      exact ih_pt (plug_hasBadDrecOuter (by simp [Tm.HasBadDrecOuter]) h)
  | _ =>
    intro hb; simp_all [Tm.HasBadDrecOuter]

end PureJoin

end Flick.Equiv
