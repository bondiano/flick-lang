import Formal.Equiv.ListFuse.StepPerform

namespace Flick.Equiv

section PureJoin

open Flick.Elab

private theorem step_join_resume {v : Tm} (hv : Value v)
    {root : Roots} {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {e₂ : Tm}
    {E A Ei : List Frame} {p ℓh ℓ : Nat} {EfN : Name} {al r k u : Tm}
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v (Flick.plug E (Tm.hctl p ℓh ℓ false EfN al r (Flick.plug A (.app (.kont p ℓ) u)) k)) e₂)
    (hE : OkE E) (hA : OkE A) (hEi : OkE Ei) (hk : k = Flick.plug Ei (.hole p))
    (hnres : ∀ G ∈ A, ¬ G.resumes p) (hu₁ : Value u) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ Λ₁ = Λ₁ ∧ μ₁ = μ₁) ∨
        Step root .rt Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) Λ₁ Λ₂' ∧ All2 (MemJoin v) μ₁ μ₂' ∧
      JoinTm v (Flick.plug E (.hres p ℓh (Flick.plug A (.hole p)) (.hwith p ℓh EfN al r (Flick.plug Ei u)))) e₂' := by
  have hok_c : Frame.ok (.hctlA p ℓh ℓ false EfN al r k) := trivial
  have hplug_c : ∀ {E₀ A₀ : List Frame} {x al₀ r₀ k₀ : Tm},
      Flick.plug E₀ (Tm.hctl p ℓh ℓ false EfN al₀ r₀ (Flick.plug A₀ x) k₀) =
        Flick.plug (A₀ ++ Frame.hctlA p ℓh ℓ false EfN al₀ r₀ k₀ :: E₀) x := fun {E₀ A₀ x al₀ r₀ k₀} => by
    rw [plug_append]; rfl
  have hnv : ∀ {s ka a}, ¬ Value (.app (.kont s ka) a) := fun h => by
    cases h with | ctorApp _ hh _ => simp [Tm.head] at hh
  have hnp : ∀ {s ka a}, Value a → ∀ b', PStep emptyRoots (.app (.kont s ka) a) b' → False :=
    fun ha _ => not_pstep_app_vals .kont ha (fun _ hh => by cases hh)
  rw [hplug_c] at hje
  rcases hje.decomp_nonval (hA.append' (hE.cons' hok_c)) hnv with
    ⟨E₂_all, r₂, hrel_all, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
  · have hE₂_all := RelFrames.ok hrel_all (hA.append' (hE.cons' hok_c))
    obtain ⟨Ei₂, F₂, E₂, hE₂_eq, hrelA, hrelF, hrelE⟩ := all2_split3 hrel_all
    subst hE₂_eq
    cases hrelF with
    | hctlA hjal hjr' hjk =>
      have hE₂ : OkE E₂ := fun G hG => hE₂_all G (by simp [hG])
      have hA₂ : OkE Ei₂ := fun G hG => hE₂_all G (by simp [hG])
      obtain ⟨Ei₂', hrelEi, rfl⟩ := JoinTm.decomp_hole hv hEi (hk ▸ hjk)
      cases hjr with
      | pair _ _ _ hpa _ =>
        cases hpa with
        | refl => exact (hnv hv).elim
        | step hs' _ => exact (hnp hu₁ _ hs').elim
      | app hjk' hju =>
        cases hjk' with
        | pair _ _ hna _ _ => exact (hna .kont).elim
        | kont =>
          refine ⟨Λ₂, μ₂,
            Flick.plug E₂ (.hres p ℓh (Flick.plug Ei₂ (.hole p)) (.hwith p ℓh EfN _ _ (Flick.plug Ei₂' _))),
            .inr ?_, hΛ, hμ,
            RelFrames.plug hrelE (.hres (RelFrames.plug hrelA .hole) (.hwith hjal hjr' (RelFrames.plug hrelEi hju)))⟩
          rw [← hplug_c]
          exact .resume hE₂ hA₂ (RelFrames.ok hrelEi hEi) rfl (RelFrames.not_resumes hrelA hnres) (hju.val hu₁)
  · cases hpa with
    | refl => exact (hna hv).elim
    | step hs' _ =>
      rw [hpair₁] at hs'
      exact (no_pstep_inner hEin (Flick.Elab.kont_redex hu₁) (hnp hu₁) hs').elim

private theorem step_join_addFin {v : Tm} (hv : Value v)
    {root : Roots} {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {e₂ : Tm}
    {E : List Frame} {p : Nat} {g : Rgn} {t : Tm}
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v (Flick.plug E (.app (.app (.const .addFin) (.own p)) t)) e₂)
    (hE : OkE E) (hp₁ : Λ₁[p]? = some g) (hl₁ : g.live = true) (hvt₁ : Value t) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ setRgn Λ₁ p ⟨g.live, g.kids, g.fins ++ [withs p E (.await t)]⟩ = Λ₁ ∧ μ₁ = μ₁) ∨
        Step root .rt Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) (setRgn Λ₁ p ⟨g.live, g.kids, g.fins ++ [withs p E (.await t)]⟩) Λ₂' ∧
      All2 (MemJoin v) μ₁ μ₂' ∧ JoinTm v (Flick.plug E (.lit .unit)) e₂' := by
  have hnv : ∀ {p₀ t₀}, ¬ Value (.app (.app (.const .addFin) (.own p₀)) t₀) := fun h => by
    cases h with | ctorApp _ hk _ => simp [Tm.head] at hk
  rcases hje.decomp_nonval hE hnv with
    ⟨E₂, r₂, hrel, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
  · have hE₂ := RelFrames.ok hrel hE
    have hnp : ∀ {p₀ t₀ b}, Value t₀ → PStep emptyRoots (.app (.app (.const .addFin) (.own p₀)) t₀) b → False :=
      fun ht₀ => not_pstep_app_vals (.constApp rfl .own) ht₀ (fun _ hh => by cases hh)
    cases hjr with
    | pair _ _ _ hpa _ =>
      cases hpa with
      | refl => exact (hnv hv).elim
      | step hs' _ => exact (hnp hvt₁ hs').elim
    | app hj1 hjt =>
      cases hj1 with
      | pair _ _ hna _ _ => exact (hna (.constApp rfl .own)).elim
      | app hjc hjo =>
        cases hjc with
        | pair _ _ hna _ _ => exact (hna .const).elim
        | const =>
          obtain rfl := hjo.own_right_of_val
          obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hΛ _ _ hp₁
          exact ⟨setRgn Λ₂ _ ⟨g₂.live, g₂.kids, g₂.fins ++ [withs _ E₂ (.await _)]⟩, μ₂,
            Flick.plug E₂ (.lit .unit), .inr (.addFin hE₂ hp₂ (hg.live ▸ hl₁) (hjt.val hvt₁)),
            all2_set _ hΛ ⟨hg.live, hg.kids, all2_append hg.fins (.cons (RelFrames.withs hrel (.await hjt)) .nil)⟩,
            hμ, RelFrames.plug hrel .lit⟩
  · exact (pair_not_step hv (fun h => by cases h) hpa hna (hpair₁ ▸ Step.addFin (root := root) (μ := μ₁) hEin hp₁ hl₁ hvt₁)).elim

private theorem step_join_spawn {v : Tm} (hv : Value v)
    {root : Roots} {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {e₂ : Tm}
    {E : List Frame} {p : Nat} {g : Rgn} {t : Tm}
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v (Flick.plug E (.app (.app (.const .spawn) (.own p)) t)) e₂)
    (hE : OkE E) (hp₁ : Λ₁[p]? = some g) (hl₁ : g.live = true) (hvt₁ : Value t) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ setRgn Λ₁ p ⟨g.live, g.kids ++ [withs p E (.await t)], g.fins⟩ = Λ₁ ∧ μ₁ = μ₁) ∨
        Step root .rt Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) (setRgn Λ₁ p ⟨g.live, g.kids ++ [withs p E (.await t)], g.fins⟩) Λ₂' ∧
      All2 (MemJoin v) μ₁ μ₂' ∧ JoinTm v (Flick.plug E (.lit .unit)) e₂' := by
  have hnv : ∀ {p₀ t₀}, ¬ Value (.app (.app (.const .spawn) (.own p₀)) t₀) := fun h => by
    cases h with | ctorApp _ hk _ => simp [Tm.head] at hk
  rcases hje.decomp_nonval hE hnv with
    ⟨E₂, r₂, hrel, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
  · have hE₂ := RelFrames.ok hrel hE
    have hnp : ∀ {p₀ t₀ b}, Value t₀ → PStep emptyRoots (.app (.app (.const .spawn) (.own p₀)) t₀) b → False :=
      fun ht₀ => not_pstep_app_vals (.constApp rfl .own) ht₀ (fun _ hh => by cases hh)
    cases hjr with
    | pair _ _ _ hpa _ =>
      cases hpa with
      | refl => exact (hnv hv).elim
      | step hs' _ => exact (hnp hvt₁ hs').elim
    | app hj1 hjt =>
      cases hj1 with
      | pair _ _ hna _ _ => exact (hna (.constApp rfl .own)).elim
      | app hjc hjo =>
        cases hjc with
        | pair _ _ hna _ _ => exact (hna .const).elim
        | const =>
          obtain rfl := hjo.own_right_of_val
          obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hΛ _ _ hp₁
          exact ⟨setRgn Λ₂ _ ⟨g₂.live, g₂.kids ++ [withs _ E₂ (.await _)], g₂.fins⟩, μ₂,
            Flick.plug E₂ (.lit .unit), .inr (.spawn hE₂ hp₂ (hg.live ▸ hl₁) (hjt.val hvt₁)),
            all2_set _ hΛ ⟨hg.live, all2_append hg.kids (.cons (RelFrames.withs hrel (.await hjt)) .nil), hg.fins⟩,
            hμ, RelFrames.plug hrel .lit⟩
  · exact (pair_not_step hv (fun h => by cases h) hpa hna (hpair₁ ▸ Step.spawn (root := root) (μ := μ₁) hEin hp₁ hl₁ hvt₁)).elim

private theorem step_join_performRoot {v : Tm} (hv : Value v)
    {root : Roots} (hroot : RootTy S root) {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {e₂ : Tm}
    {E : List Frame} {Ef o : Name} {w f v₁ : Tm}
    (ht : TypAt S (Flick.plug E (.app (.const (.perform Ef o .tail)) v₁)))
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v (Flick.plug E (.app (.const (.perform Ef o .tail)) v₁)) e₂)
    (hE : OkE E) (hno : ∀ G ∈ E, G.handles Ef o = none) (hr₀ : root.svc Ef = some w)
    (hf : w.field o = some f) (hv₁ : Value v₁) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ Λ₁ = Λ₁ ∧ μ₁ = μ₁) ∨
        Step root (.root Ef) Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) Λ₁ Λ₂' ∧ All2 (MemJoin v) μ₁ μ₂' ∧ JoinTm v (Flick.plug E (.app f v₁)) e₂' := by
  have hnv : ∀ {c i a}, ¬ Value (.app (.const (.perform c i .tail)) a) := fun h => by
    cases h with | ctorApp _ hk _ => simp [Tm.head] at hk | constApp hc _ => cases hc
  rcases hje.decomp_nonval hE hnv with
    ⟨E₂, r₂, hrel, rfl, hjr⟩ | ⟨E_in, _, _, _, _, hEeq, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
  · have hE₂ := RelFrames.ok hrel hE
    have hnp : ∀ {c i a b}, Value a → PStep emptyRoots (.app (.const (.perform c i .tail)) a) b → False :=
      fun ha => not_pstep_app_vals .const ha (fun _ hh => by cases hh)
    cases hjr with
    | pair _ _ _ hpa _ =>
      cases hpa with
      | refl => exact (hnv hv).elim
      | step hs' _ => exact (hnp hv₁ hs').elim
    | app hjc hjv =>
      cases hjc with
      | pair _ _ hna _ _ => exact (hna .const).elim
      | const =>
        have hnbw := typ_noBadDrecOuter (hroot.svc _ _ hr₀).2
        have hnbf := field_noBadDrecOuter hf hnbw
        exact ⟨Λ₂, μ₂, Flick.plug E₂ (.app _ _),
          .inr (.performRoot hE₂ (RelFrames.handles_none hv hrel (plug_hole_typ _ ht).2 _ _ hno) hr₀ hf (hjv.val hv₁)),
          hΛ, hμ, RelFrames.plug hrel (.app (JoinTm.refl v _ hnbf) hjv)⟩
  · exact (pair_not_step hv (fun h => by cases h) hpa hna
      (hpair₁ ▸ Step.performRoot (root := root) (Λ := Λ₁) (μ := μ₁) hEin (fun G hG => hno G (hEeq ▸ List.mem_append_left _ hG)) hr₀ hf hv₁)).elim

theorem step_join {v : Tm} (hv : Value v) (hnbv : ¬ v.HasBadDrecOuter)
    {root : Roots} (hroot : RootTy S root) {l : Lbl}
    {Λ₁ Λ₂ Λ₁' : List Rgn} {μ₁ μ₂ μ₁' : List Tm} {e₁ e₂ e₁' : Tm}
    (ht : TypAt S e₁) (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hje : JoinTm v e₁ e₂) (hs : Step root l Λ₁ μ₁ e₁ (.cfg Λ₁' μ₁' e₁')) :
    ∃ Λ₂' μ₂' e₂',
      ((Λ₂' = Λ₂ ∧ μ₂' = μ₂ ∧ PSteps emptyRoots e₂ e₂' ∧ Λ₁' = Λ₁ ∧ μ₁' = μ₁) ∨
        Step root l Λ₂ μ₂ e₂ (.cfg Λ₂' μ₂' e₂')) ∧
      All2 (RgnJoin v) Λ₁' Λ₂' ∧ All2 (MemJoin v) μ₁' μ₂' ∧ JoinTm v e₁' e₂' := by
  cases hs with
  | pure hE hh =>
    rcases hje.decomp_nonval hE hh.not_value with
      ⟨E₂, r₂, hrel, rfl, hjr⟩ | ⟨E_in, E_out, E_out₂, pair₁, pair₂, hEeq, hEin, hEout, hrelOut, rfl, hpair₁, _, hc₂, hna, hpa, hpb⟩
    · have hE₂ := RelFrames.ok hrel hE
      obtain ⟨htr, _⟩ := plug_hole_typ _ ht
      obtain ⟨r₂', hps, hjr'⟩ := phead_join hv hnbv htr hjr hh
      exact ⟨Λ₂, μ₂, Flick.plug E₂ r₂',
        .inl ⟨rfl, rfl, PSteps.plug hps hE₂, rfl, rfl⟩, hΛ, hμ, RelFrames.plug hrel hjr'⟩
    · have hEout₂ := RelFrames.ok hrelOut hEout
      have hte : TypAt S (Flick.plug E_out pair₁) := by
        rw [hpair₁, ← plug_append, ← hEeq]; exact ht
      obtain ⟨ht_in, _⟩ := plug_hole_typ E_out hte
      obtain ⟨pair₂', hps, hj'⟩ :=
        pair_pstep_catchup hv hnbv ht_in hc₂ hna hpa hpb (hpair₁ ▸ PStep.head hEin hh)
      refine ⟨Λ₂, μ₂, Flick.plug E_out₂ pair₂', .inl ⟨rfl, rfl, PSteps.plug hps hEout₂, rfl, rfl⟩,
        hΛ, hμ, ?_⟩
      rw [hEeq, plug_append]
      exact RelFrames.plug hrelOut hj'
  | rt hE hh =>
    rcases hje.decomp_nonval hE hh.not_value with
      ⟨E₂, r₂, hrel, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
    · have hE₂ := RelFrames.ok hrel hE
      obtain ⟨htr, _⟩ := plug_hole_typ _ ht
      obtain ⟨Λ₂', μ₂', r₂', hr', hΛ', hμ', hjr'⟩ := rhead_join (root := root) hv htr hΛ hμ hjr hh
      exact ⟨Λ₂', μ₂', Flick.plug E₂ r₂', .inr (.rt hE₂ hr'), hΛ', hμ', RelFrames.plug hrel hjr'⟩
    · exact (pair_not_step hv (fun h => by cases h) hpa hna (hpair₁ ▸ Step.rt (root := root) hEin hh)).elim
  | addFin hE hp₁ hl₁ hvt₁ =>
    exact step_join_addFin hv hΛ hμ hje hE hp₁ hl₁ hvt₁
  | spawn hE hp₁ hl₁ hvt₁ =>
    exact step_join_spawn hv hΛ hμ hje hE hp₁ hl₁ hvt₁
  | performRoot hE hno hr₀ hf hv₁ =>
    exact step_join_performRoot hv hroot ht hΛ hμ hje hE hno hr₀ hf hv₁
  | raise hE hF hnt hni hnc hv₁ =>
    have hE' : OkE (_ :: _) := fun G hG => (List.mem_cons.mp hG).elim (fun he => he ▸ hF) (hE G)
    have hnv : ∀ {u}, ¬ Value (.raise u) := fun h => by cases h
    change JoinTm v (Flick.plug (_ :: _) (.raise _)) e₂ at hje
    rcases hje.decomp_nonval hE' hnv with
      ⟨E₂', r₂, hrel', rfl, hjr⟩ | ⟨E_in, _, _, _, _, hEeq, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
    · have hE₂' := RelFrames.ok hrel' hE'
      cases hrel' with
      | cons hrelF hrelE =>
        have hF₂ := hE₂' _ (List.mem_cons_self ..)
        have hE₂ : OkE _ := fun G hG => hE₂' G (List.mem_cons_of_mem _ hG)
        obtain ⟨u₂, rfl, hju⟩ := hjr.raise_right hv hv₁
        exact ⟨Λ₂, μ₂, Flick.plug _ (.raise u₂),
          .inr (.raise hE₂ hF₂ (fun h => hnt (hrelF.isTry_iff.mpr h))
            (fun h => hni (hrelF.isInside_iff.mpr h)) (fun h => hnc (hrelF.isCtl_iff.mpr h)) (hju.val hv₁)),
          hΛ, hμ, RelFrames.plug hrelE (.raise hju)⟩
    · cases hpa with
      | refl => exact (hna hv).elim
      | step hs' _ =>
        rw [hpair₁] at hs'
        exact (no_pstep_inner hEin (Flick.Elab.raise_redex hv₁) (fun _ => not_pstep_raise_val hv₁) hs').elim
  | unw hE hF hni hnc hncat =>
    have hE' : OkE (_ :: _) := fun G hG => (List.mem_cons.mp hG).elim (fun he => he ▸ hF) (hE G)
    have hnv : ∀ {p ℓ a}, ¬ Value (.unw p ℓ a) := fun h => by cases h
    change JoinTm v (Flick.plug (_ :: _) (.unw _ _ _)) e₂ at hje
    rcases hje.decomp_nonval hE' hnv with
      ⟨E₂', r₂, hrel', rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
    · have hE₂' := RelFrames.ok hrel' hE'
      cases hrel' with
      | cons hrelF hrelE =>
        have hF₂ := hE₂' _ (List.mem_cons_self ..)
        have hE₂ : OkE _ := fun G hG => hE₂' G (List.mem_cons_of_mem _ hG)
        obtain ⟨a₂, rfl, hja⟩ := hjr.unw_right hv
        exact ⟨Λ₂, μ₂, Flick.plug _ (.unw _ _ a₂),
          .inr (.unw hE₂ hF₂ (fun h => hni (hrelF.isInside_iff.mpr h))
            (fun h => hnc (hrelF.isCtl_iff.mpr h)) (fun h => hncat (hrelF.catches_iff.mpr h))),
          hΛ, hμ, RelFrames.plug hrelE (.unw hja)⟩
    · cases hpa with
      | refl => exact (hna hv).elim
      | step hs' _ =>
        rw [hpair₁] at hs'
        exact (no_pstep_inner hEin (Flick.Elab.unw_redex _ _ _) (fun _ => not_pstep_unw) hs').elim
  | performAbort hE hEi hno harm hv₁ =>
    exact step_join_performAbort hv ht hΛ hμ hje hE hEi hno harm hv₁
  | performTail hE hEi hno harm hv₁ =>
    exact step_join_performTail hv ht hΛ hμ hje hE hEi hno harm hv₁
  | performKept hE hEi hno harm hv₁ hlive =>
    exact step_join_performKept hv ht hΛ hμ hje hE hEi hno harm hv₁ hlive
  | performCtl hE hEi hno harm hv₁ =>
    exact step_join_performCtl hv ht hΛ hμ hje hE hEi hno harm hv₁
  | resume hE hA hEi hk hnres hu₁ =>
    exact step_join_resume hv hΛ hμ hje hE hA hEi hk hnres hu₁
  | glob hE hg =>
    have hnv : ∀ {g}, ¬ Value (.glob g) := fun h => by cases h
    rcases hje.decomp_nonval hE hnv with
      ⟨E₂, r₂, hrel, rfl, hjr⟩ | ⟨E_in, _, _, _, _, _, hEin, _, _, _, hpair₁, _, _, hna, hpa, _⟩
    · have hE₂ := RelFrames.ok hrel hE
      cases hjr with
      | pair _ _ _ hpa _ =>
        cases hpa with
        | refl => exact (hnv hv).elim
        | step hs' _ => exact (not_pstep_glob hs').elim
      | glob =>
        obtain ⟨_, -, htg⟩ := (hroot.glob _ _ hg).2
        have hnbg := typ_noBadDrecOuter htg
        exact ⟨Λ₂, μ₂, Flick.plug E₂ _, .inr (.glob hE₂ hg), hΛ, hμ,
          RelFrames.plug hrel (JoinTm.refl v _ hnbg)⟩
    · cases hpa with
      | refl => exact (hna hv).elim
      | step hs' _ =>
        rw [hpair₁] at hs'
        exact (no_pstep_inner hEin (glob_redex _) (fun _ => not_pstep_glob) hs').elim


end PureJoin

end Flick.Equiv
