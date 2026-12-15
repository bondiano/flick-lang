import Formal.Equiv.ListFuse.RHead

namespace Flick.Equiv

section PureJoin

open Flick.Elab

theorem step_join_performAbort {v : Tm} (hv : Value v)
    {root : Roots} {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {e₂ : Tm}
    {E : List Frame} {p ℓ : Nat} {al r : Tm} {EfN : Name} {Ei : List Frame} {o : Name} {v₁ b : Tm}
    (ht : TypAt S (Flick.plug E (Tm.hwith p ℓ EfN al r (Flick.plug Ei (.app (.const (.perform EfN o .abort)) v₁)))))
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v (Flick.plug E (Tm.hwith p ℓ EfN al r (Flick.plug Ei (.app (.const (.perform EfN o .abort)) v₁)))) e₂)
    (hE : OkE E) (hEi : OkE Ei)
    (hno : ∀ G ∈ Ei, G.handles EfN o = none) (harm : al.armOf o = some b) (hv₁ : Value v₁) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ Λ₁ = Λ₁ ∧ μ₁ = μ₁) ∨
        Step root .rt Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) Λ₁ Λ₂' ∧ All2 (MemJoin v) μ₁ μ₂' ∧
      JoinTm v (Flick.plug E (.hwith p ℓ EfN al r (Flick.plug Ei (.unw p ℓ (b.subst (inst [v₁])))))) e₂' := by
  have hok_w : Frame.ok (.hwith p ℓ EfN al r) := trivial
  have hplug_w : ∀ {E₀ : List Frame} {Ei₀ : List Frame} {x : Tm} {al₀ r₀ : Tm},
      Flick.plug E₀ (Tm.hwith p ℓ EfN al₀ r₀ (Flick.plug Ei₀ x)) =
        Flick.plug (Ei₀ ++ Frame.hwith p ℓ EfN al₀ r₀ :: E₀) x := fun {E₀ Ei₀ x al₀ r₀} => by
    rw [plug_append]; rfl
  have hnv : ∀ {c i a}, ¬ Value (.app (.const (.perform c i .abort)) a) := fun h => by
    cases h with | ctorApp _ hk _ => simp [Tm.head] at hk | constApp hc _ => cases hc
  have hnp : ∀ {c i a}, Value a → ∀ b', PStep emptyRoots (.app (.const (.perform c i .abort)) a) b' → False :=
    fun ha _ => not_pstep_app_vals .const ha (fun _ hh => by cases hh)
  rw [hplug_w] at hje
  rcases hje.decomp_nonval (hEi.append' (hE.cons' hok_w)) hnv with
    ⟨E₂_all, r₂, hrel_all, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
  · have hE₂_all := RelFrames.ok hrel_all (hEi.append' (hE.cons' hok_w))
    obtain ⟨_, hwf_all⟩ := plug_hole_typ _ (hplug_w.symm ▸ ht)
    have hgood : ArmsGood al := (hwf_all _ (List.mem_append_right _ (List.mem_cons_self ..))).2
    obtain ⟨Ei₂, F₂, E₂, hE₂_eq, hrelEi, hrelF, hrelE⟩ := all2_split3 hrel_all
    subst hE₂_eq
    cases hrelF with
    | hwith hjal hjr' =>
      have hE₂ : OkE E₂ := fun G hG => hE₂_all G (by simp [hG])
      have hEi₂ : OkE Ei₂ := fun G hG => hE₂_all G (by simp [hG])
      obtain ⟨b₂, harm₂, hjb⟩ := JoinTm.armOf_some hv hjal hgood harm
      cases hjr with
      | pair _ _ _ hpa _ =>
        cases hpa with
        | refl => exact (hnv hv).elim
        | step hs' _ => exact (hnp hv₁ _ hs').elim
      | app hjc hjv =>
        cases hjc with
        | pair _ _ hna _ _ => exact (hna .const).elim
        | const =>
          refine ⟨Λ₂, μ₂, Flick.plug E₂ (.hwith p ℓ EfN _ _ (Flick.plug Ei₂ (.unw p ℓ (b₂.subst (inst [_]))))),
            .inr ?_, hΛ, hμ,
            RelFrames.plug hrelE (.hwith hjal hjr' (RelFrames.plug hrelEi (.unw (hjb.subst (JoinValSubst.inst (by simp [hv₁]) (.cons hjv .nil))))))⟩
          rw [← hplug_w]
          exact .performAbort hE₂ hEi₂ (RelFrames.handles_none hv hrelEi (fun F hF => hwf_all F (by simp [hF])) _ _ hno) harm₂ (hjv.val hv₁)
  · cases hpa with
    | refl => exact (hna hv).elim
    | step hs' _ =>
      rw [hpair₁] at hs'
      exact (no_pstep_inner hEin (Flick.Elab.perform_redex hv₁) (hnp hv₁) hs').elim

theorem step_join_performTail {v : Tm} (hv : Value v)
    {root : Roots} {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {e₂ : Tm}
    {E : List Frame} {p ℓ : Nat} {EfN o : Name} {al r : Tm} {Ei : List Frame} {v₁ b : Tm}
    (ht : TypAt S (Flick.plug E (Tm.hwith p ℓ EfN al r (Flick.plug Ei (.app (.const (.perform EfN o .tail)) v₁)))))
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v (Flick.plug E (Tm.hwith p ℓ EfN al r (Flick.plug Ei (.app (.const (.perform EfN o .tail)) v₁)))) e₂)
    (hE : OkE E) (hEi : OkE Ei)
    (hno : ∀ G ∈ Ei, G.handles EfN o = none) (harm : al.armOf o = some b) (hv₁ : Value v₁) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ Λ₁ = Λ₁ ∧ μ₁ = μ₁) ∨
        Step root .rt Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) Λ₁ Λ₂' ∧ All2 (MemJoin v) μ₁ μ₂' ∧
      JoinTm v (Flick.plug E (.hctl p ℓ 0 true EfN al r (b.subst (inst [v₁])) (Flick.plug Ei (.hole p)))) e₂' := by
  have hok_w : Frame.ok (.hwith p ℓ EfN al r) := trivial
  have hplug_w : ∀ {E₀ : List Frame} {Ei₀ : List Frame} {x al₀ r₀ : Tm},
      Flick.plug E₀ (Tm.hwith p ℓ EfN al₀ r₀ (Flick.plug Ei₀ x)) =
        Flick.plug (Ei₀ ++ Frame.hwith p ℓ EfN al₀ r₀ :: E₀) x := fun {E₀ Ei₀ x al₀ r₀} => by
    rw [plug_append]; rfl
  have hnv : ∀ {c i a}, ¬ Value (.app (.const (.perform c i .tail)) a) := fun h => by
    cases h with | ctorApp _ hk _ => simp [Tm.head] at hk | constApp hc _ => cases hc
  have hnp : ∀ {c i a}, Value a → ∀ b', PStep emptyRoots (.app (.const (.perform c i .tail)) a) b' → False :=
    fun ha _ => not_pstep_app_vals .const ha (fun _ hh => by cases hh)
  rw [hplug_w] at hje
  rcases hje.decomp_nonval (hEi.append' (hE.cons' hok_w)) hnv with
    ⟨E₂_all, r₂, hrel_all, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
  · have hE₂_all := RelFrames.ok hrel_all (hEi.append' (hE.cons' hok_w))
    obtain ⟨_, hwf_all⟩ := plug_hole_typ _ (hplug_w.symm ▸ ht)
    have hgood : ArmsGood al := (hwf_all _ (List.mem_append_right _ (List.mem_cons_self ..))).2
    obtain ⟨Ei₂, F₂, E₂, hE₂_eq, hrelEi, hrelF, hrelE⟩ := all2_split3 hrel_all
    subst hE₂_eq
    cases hrelF with
    | hwith hjal hjr' =>
      have hE₂ : OkE E₂ := fun G hG => hE₂_all G (by simp [hG])
      have hEi₂ : OkE Ei₂ := fun G hG => hE₂_all G (by simp [hG])
      obtain ⟨b₂, harm₂, hjb⟩ := JoinTm.armOf_some hv hjal hgood harm
      cases hjr with
      | pair _ _ _ hpa _ =>
        cases hpa with
        | refl => exact (hnv hv).elim
        | step hs' _ => exact (hnp hv₁ _ hs').elim
      | app hjc hjv =>
        cases hjc with
        | pair _ _ hna _ _ => exact (hna .const).elim
        | const =>
          refine ⟨Λ₂, μ₂, Flick.plug E₂ (.hctl p ℓ 0 true EfN _ _ (b₂.subst (inst [_])) (Flick.plug Ei₂ (.hole p))),
            .inr ?_, hΛ, hμ,
            RelFrames.plug hrelE (.hctl hjal hjr' (hjb.subst (JoinValSubst.inst (by simp [hv₁]) (.cons hjv .nil))) (RelFrames.plug hrelEi .hole))⟩
          rw [← hplug_w]
          exact .performTail hE₂ hEi₂ (RelFrames.handles_none hv hrelEi (fun F hF => hwf_all F (by simp [hF])) _ _ hno) harm₂ (hjv.val hv₁)
  · cases hpa with
    | refl => exact (hna hv).elim
    | step hs' _ =>
      rw [hpair₁] at hs'
      exact (no_pstep_inner hEin (Flick.Elab.perform_redex hv₁) (hnp hv₁) hs').elim

theorem step_join_performKept {v : Tm} (hv : Value v)
    {root : Roots} {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {e₂ : Tm}
    {E : List Frame} {q ℓ : Nat} {EfN o : Name} {al : Tm} {Ei : List Frame} {v₁ b : Tm}
    (ht : TypAt S (Flick.plug E (Tm.hkeep q ℓ EfN al (Flick.plug Ei (.app (.const (.perform EfN o .tail)) v₁)))))
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v (Flick.plug E (Tm.hkeep q ℓ EfN al (Flick.plug Ei (.app (.const (.perform EfN o .tail)) v₁)))) e₂)
    (hE : OkE E) (hEi : OkE Ei)
    (hno : ∀ G ∈ Ei, G.handles EfN o = none) (harm : al.armOf o = some b) (hv₁ : Value v₁) (hlive : Live Λ₁ q) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ Λ₁ = Λ₁ ∧ μ₁ = μ₁) ∨
        Step root .rt Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) Λ₁ Λ₂' ∧ All2 (MemJoin v) μ₁ μ₂' ∧
      JoinTm v (Flick.plug E (.hkarm q ℓ EfN al (b.subst (inst [v₁])) (Flick.plug Ei (.hole q)))) e₂' := by
  have hok_k : Frame.ok (.hkeep q ℓ EfN al) := trivial
  have hplug_k : ∀ {E₀ Ei₀ : List Frame} {x al₀ : Tm},
      Flick.plug E₀ (Tm.hkeep q ℓ EfN al₀ (Flick.plug Ei₀ x)) =
        Flick.plug (Ei₀ ++ Frame.hkeep q ℓ EfN al₀ :: E₀) x := fun {E₀ Ei₀ x al₀} => by
    rw [plug_append]; rfl
  have hnv : ∀ {c i a}, ¬ Value (.app (.const (.perform c i .tail)) a) := fun h => by
    cases h with | ctorApp _ hk _ => simp [Tm.head] at hk | constApp hc _ => cases hc
  have hnp : ∀ {c i a}, Value a → ∀ b', PStep emptyRoots (.app (.const (.perform c i .tail)) a) b' → False :=
    fun ha _ => not_pstep_app_vals .const ha (fun _ hh => by cases hh)
  rw [hplug_k] at hje
  rcases hje.decomp_nonval (hEi.append' (hE.cons' hok_k)) hnv with
    ⟨E₂_all, r₂, hrel_all, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
  · have hE₂_all := RelFrames.ok hrel_all (hEi.append' (hE.cons' hok_k))
    obtain ⟨_, hwf_all⟩ := plug_hole_typ _ (hplug_k.symm ▸ ht)
    have hgood : ArmsGood al := (hwf_all _ (List.mem_append_right _ (List.mem_cons_self ..))).2
    obtain ⟨Ei₂, F₂, E₂, hE₂_eq, hrelEi, hrelF, hrelE⟩ := all2_split3 hrel_all
    subst hE₂_eq
    cases hrelF with
    | hkeep hjal =>
      have hE₂ : OkE E₂ := fun G hG => hE₂_all G (by simp [hG])
      have hEi₂ : OkE Ei₂ := fun G hG => hE₂_all G (by simp [hG])
      obtain ⟨b₂, harm₂, hjb⟩ := JoinTm.armOf_some hv hjal hgood harm
      obtain ⟨g₁, hp₁, hl₁⟩ := hlive
      obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hΛ _ _ hp₁
      have hlive₂ : Live Λ₂ _ := ⟨g₂, hp₂, hg.live ▸ hl₁⟩
      cases hjr with
      | pair _ _ _ hpa _ =>
        cases hpa with
        | refl => exact (hnv hv).elim
        | step hs' _ => exact (hnp hv₁ _ hs').elim
      | app hjc hjv =>
        cases hjc with
        | pair _ _ hna _ _ => exact (hna .const).elim
        | const =>
          refine ⟨Λ₂, μ₂, Flick.plug E₂ (.hkarm q ℓ EfN _ (b₂.subst (inst [_])) (Flick.plug Ei₂ (.hole q))),
            .inr ?_, hΛ, hμ,
            RelFrames.plug hrelE (.hkarm hjal (hjb.subst (JoinValSubst.inst (by simp [hv₁]) (.cons hjv .nil))) (RelFrames.plug hrelEi .hole))⟩
          rw [← hplug_k]
          exact .performKept hE₂ hEi₂ (RelFrames.handles_none hv hrelEi (fun F hF => hwf_all F (by simp [hF])) _ _ hno) harm₂ (hjv.val hv₁) hlive₂
  · cases hpa with
    | refl => exact (hna hv).elim
    | step hs' _ =>
      rw [hpair₁] at hs'
      exact (no_pstep_inner hEin (Flick.Elab.perform_redex hv₁) (hnp hv₁) hs').elim

theorem step_join_performCtl {v : Tm} (hv : Value v)
    {root : Roots} {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {e₂ : Tm}
    {E : List Frame} {p ℓ : Nat} {EfN o : Name} {al r : Tm} {Ei : List Frame} {v₁ b : Tm}
    (ht : TypAt S (Flick.plug E (Tm.hwith p ℓ EfN al r (Flick.plug Ei (.app (.const (.perform EfN o .control)) v₁)))))
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v (Flick.plug E (Tm.hwith p ℓ EfN al r (Flick.plug Ei (.app (.const (.perform EfN o .control)) v₁)))) e₂)
    (hE : OkE E) (hEi : OkE Ei)
    (hno : ∀ G ∈ Ei, G.handles EfN o = none) (harm : al.armOf o = some b) (hv₁ : Value v₁) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ Λ₁ = Λ₁ ∧ μ₁ ++ [.lam .todo] = μ₁) ∨
        Step root .rt Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) Λ₁ Λ₂' ∧ All2 (MemJoin v) (μ₁ ++ [.lam .todo]) μ₂' ∧
      JoinTm v (Flick.plug E (.hctl p ℓ μ₁.length false EfN al r (b.subst (inst [v₁, .kont p μ₁.length])) (Flick.plug Ei (.hole p)))) e₂' := by
  have hok_w : Frame.ok (.hwith p ℓ EfN al r) := trivial
  have hplug_w : ∀ {E₀ Ei₀ : List Frame} {x al₀ r₀ : Tm},
      Flick.plug E₀ (Tm.hwith p ℓ EfN al₀ r₀ (Flick.plug Ei₀ x)) =
        Flick.plug (Ei₀ ++ Frame.hwith p ℓ EfN al₀ r₀ :: E₀) x := fun {E₀ Ei₀ x al₀ r₀} => by
    rw [plug_append]; rfl
  have hnv : ∀ {c i a}, ¬ Value (.app (.const (.perform c i .control)) a) := fun h => by
    cases h with | ctorApp _ hk _ => simp [Tm.head] at hk | constApp hc _ => cases hc
  have hnp : ∀ {c i a}, Value a → ∀ b', PStep emptyRoots (.app (.const (.perform c i .control)) a) b' → False :=
    fun ha _ => not_pstep_app_vals .const ha (fun _ hh => by cases hh)
  rw [hplug_w] at hje
  rcases hje.decomp_nonval (hEi.append' (hE.cons' hok_w)) hnv with
    ⟨E₂_all, r₂, hrel_all, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
  · have hE₂_all := RelFrames.ok hrel_all (hEi.append' (hE.cons' hok_w))
    obtain ⟨_, hwf_all⟩ := plug_hole_typ _ (hplug_w.symm ▸ ht)
    have hgood : ArmsGood al := (hwf_all _ (List.mem_append_right _ (List.mem_cons_self ..))).2
    obtain ⟨Ei₂, F₂, E₂, hE₂_eq, hrelEi, hrelF, hrelE⟩ := all2_split3 hrel_all
    subst hE₂_eq
    cases hrelF with
    | hwith hjal hjr' =>
      have hE₂ : OkE E₂ := fun G hG => hE₂_all G (by simp [hG])
      have hEi₂ : OkE Ei₂ := fun G hG => hE₂_all G (by simp [hG])
      obtain ⟨b₂, harm₂, hjb⟩ := JoinTm.armOf_some hv hjal hgood harm
      cases hjr with
      | pair _ _ _ hpa _ =>
        cases hpa with
        | refl => exact (hnv hv).elim
        | step hs' _ => exact (hnp hv₁ _ hs').elim
      | app hjc hjv =>
        cases hjc with
        | pair _ _ hna _ _ => exact (hna .const).elim
        | const =>
          have hlen := all2_length hμ
          rw [hlen]
          refine ⟨Λ₂, μ₂ ++ [.lam .todo],
            Flick.plug E₂ (.hctl p ℓ μ₂.length false EfN _ _
              (b₂.subst (inst [_, .kont p μ₂.length])) (Flick.plug Ei₂ (.hole p))),
            .inr ?_, hΛ, all2_append hμ (.cons (.lam .todo) .nil),
            RelFrames.plug hrelE (.hctl hjal hjr'
              (hjb.subst (JoinValSubst.inst (fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact hv₁
                · rcases List.mem_cons.mp hw with rfl | hw
                  · exact .kont
                  · cases hw) (.cons hjv (.cons .kont .nil))))
              (RelFrames.plug hrelEi .hole))⟩
          rw [← hplug_w]
          exact .performCtl hE₂ hEi₂ (RelFrames.handles_none hv hrelEi (fun F hF => hwf_all F (by simp [hF])) _ _ hno) harm₂ (hjv.val hv₁)
  · cases hpa with
    | refl => exact (hna hv).elim
    | step hs' _ =>
      rw [hpair₁] at hs'
      exact (no_pstep_inner hEin (Flick.Elab.perform_redex hv₁) (hnp hv₁) hs').elim


end PureJoin

end Flick.Equiv
