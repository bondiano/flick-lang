import Formal.Equiv.ListFuse.NoDrec

namespace Flick.Equiv

section PureJoin

open Flick.Elab

theorem PStep.to_step {root : Roots} {Λ : List Rgn} {μ : List Tm} {a b : Tm}
    (h : PStep emptyRoots a b) : Step root .pure Λ μ a (.cfg Λ μ b) := by
  cases h with
  | head hE hh => exact .pure hE hh
  | glob _ hg => simp [emptyRoots] at hg

theorem CSteps.trans {root : Roots} {c₁ c₂ c₃ : Cfg}
    (h₁ : CSteps root c₁ c₂) (h₂ : CSteps root c₂ c₃) : CSteps root c₁ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem CSteps.main_psteps {root : Roots} {Λ : List Rgn} {μ : List Tm} {a b : Tm}
    (h : PSteps emptyRoots a b) : CSteps root ⟨Λ, μ, a⟩ ⟨Λ, μ, b⟩ := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (.main (PStep.to_step hs)) ih

private theorem setKid_self (Λ : List Rgn) (p j : Nat) (g : Rgn) (k : Tm)
    (hp : Λ[p]? = some g) (hk : g.kids[j]? = some k) :
    Flick.setKid Λ p j k = Λ := by
  simp only [Flick.setKid, hp, Flick.setRgn]
  have h1 : g.kids.set j k = g.kids := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_set]
      split
      · subst_vars
        have := (List.getElem?_eq_some_iff.mp hk).2
        simp [this]
      · rfl
  have hg : ({ live := g.live, kids := g.kids.set j k, fins := g.fins } : Rgn) = g := by
    cases g; simp only [h1]
  rw [hg]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_set]
    split
    · subst_vars
      have := (List.getElem?_eq_some_iff.mp hp).2
      simp [this]
    · rfl

private theorem setKid_idem (Λ : List Rgn) (p j : Nat) (g : Rgn) (k₁ k₂ : Tm)
    (hp : Λ[p]? = some g) :
    Flick.setKid (Flick.setKid Λ p j k₁) p j k₂ = Flick.setKid Λ p j k₂ := by
  have hp_lt : p < Λ.length := (List.getElem?_eq_some_iff.mp hp).1
  simp only [Flick.setKid, hp, Flick.setRgn]
  rw [List.getElem?_set_self (by simp [hp_lt])]
  simp only []
  have hset : (g.kids.set j k₁).set j k₂ = g.kids.set j k₂ := List.set_set ..
  rw [hset]
  exact List.set_set ..

theorem CSteps.kid_psteps {root : Roots} {Λ : List Rgn} {μ : List Tm} {m : Tm}
    {p j : Nat} {g : Rgn} (hp : Λ[p]? = some g) (hl : g.live = true)
    {k k' : Tm} (hk : g.kids[j]? = some k) (hps : PSteps emptyRoots k k') :
    CSteps root ⟨Λ, μ, m⟩ ⟨Flick.setKid Λ p j k', μ, m⟩ := by
  induction hps generalizing Λ g with
  | refl =>
    rw [setKid_self Λ p j g _ hp hk]
    exact .refl
  | @step _ b _ hs _ ih =>
    have hp_lt : p < Λ.length := (List.getElem?_eq_some_iff.mp hp).1
    have hj_lt : j < g.kids.length := (List.getElem?_eq_some_iff.mp hk).1
    have hc1 : CStep root .pure ⟨Λ, μ, m⟩ ⟨Flick.setKid Λ p j b, μ, m⟩ :=
      .kid hp hl hk (PStep.to_step hs)
    have hp' : (Flick.setKid Λ p j b)[p]? = some ⟨g.live, g.kids.set j b, g.fins⟩ := by
      simp only [Flick.setKid, hp, Flick.setRgn]
      exact List.getElem?_set_self hp_lt
    have hk' : (⟨g.live, g.kids.set j b, g.fins⟩ : Rgn).kids[j]? = some b := by
      simp [List.getElem?_set_self hj_lt]
    have hc2 := ih hp' hl hk'
    rw [setKid_idem Λ p j g b _ hp] at hc2
    exact .step hc1 hc2

theorem pair_not_step {v r₁ Λ₁ μ₁ Λ₁' μ₁' r₁' l} {root : Roots}
    (hv : Value v) (hl : l ≠ .pure) (hpa : PSteps emptyRoots r₁ v) (hna : ¬ Value r₁)
    (hs : Step root l Λ₁ μ₁ r₁ (.cfg Λ₁' μ₁' r₁')) : False := by
  cases hpa with
  | refl => exact hna hv
  | step hps _ => exact hl (PStep.step_det hps hs).1

theorem JoinTm.raise_right {v w₁ t₂ : Tm} (hv : Value v) (hw : Value w₁)
    (h : JoinTm v (.raise w₁) t₂) : ∃ w₂, t₂ = .raise w₂ ∧ JoinTm v w₁ w₂ := by
  cases h with
  | raise hw' => exact ⟨_, rfl, hw'⟩
  | pair _ _ _ hpa _ =>
    cases hpa with
    | refl => cases hv
    | step hs _ => exact (not_pstep_raise_val hw hs).elim

theorem JoinTm.unw_right {v a₁ t₂ : Tm} {p ℓ : Nat} (hv : Value v) (h : JoinTm v (.unw p ℓ a₁) t₂) :
    ∃ a₂, t₂ = .unw p ℓ a₂ ∧ JoinTm v a₁ a₂ := by
  cases h with
  | unw ha => exact ⟨_, rfl, ha⟩
  | pair _ _ _ hpa _ =>
    cases hpa with
    | refl => cases hv
    | step hs _ => exact (not_pstep_unw hs).elim

theorem not_pstep_app_vals {root : Roots} {a₁ a₂ b : Tm} (hv₁ : Value a₁) (hv₂ : Value a₂)
    (hno : ∀ r, PHead (.app a₁ a₂) r → False) (h : PStep root (.app a₁ a₂) b) : False := by
  obtain ⟨E, r, r', hE, _, hq, _, hs⟩ := h.inv
  rcases snoc_or E with rfl | ⟨E', F, rfl⟩
  · simp only [Flick.plug] at hq; subst hq
    rcases hs with hh | ⟨_, he, _⟩
    · exact hno _ hh
    · cases he
  · rw [plug_snoc] at hq
    have hE' : OkE E' := fun G hG => hE G (List.mem_append_left _ hG)
    have hp : PStep root (Flick.plug E' r) (Flick.plug E' r') := by
      rcases hs with hh | ⟨g, rfl, hg⟩
      · exact PStep.head hE' hh
      · exact PStep.glob hE' hg
    cases F <;> simp only [Frame.plug] at hq <;> cases hq
    · exact not_pstep_value hv₁ hp
    · exact not_pstep_value hv₂ hp

theorem not_pstep_glob {g : Nat} {b : Tm} (h : PStep emptyRoots (.glob g) b) : False := by
  obtain ⟨E, r, _, _, _, hq, _, hs⟩ := h.inv
  rcases snoc_or E with rfl | ⟨E', F, rfl⟩
  · simp only [Flick.plug] at hq; subst hq
    rcases hs with hh | ⟨_, _, hg⟩
    · cases hh
    · simp [emptyRoots] at hg
  · rw [plug_snoc] at hq
    cases F <;> simp only [Frame.plug] at hq <;> cases hq

theorem JoinTm.loc_right_of_val {v t₂ : Tm} {l : Nat} (h : JoinTm v (.loc l) t₂) :
    t₂ = .loc l := by
  cases h with
  | loc => rfl
  | pair _ _ hna _ _ => exact (hna .loc).elim

theorem JoinTm.own_right_of_val {v t₂ : Tm} {p : Nat} (h : JoinTm v (.own p) t₂) :
    t₂ = .own p := by
  cases h with
  | own => rfl
  | pair _ _ hna _ _ => exact (hna .own).elim

theorem JoinTm.cap_right_of_val {v t₂ : Tm} {p : Nat} (h : JoinTm v (.cap p) t₂) :
    t₂ = .cap p := by
  cases h with
  | cap => rfl
  | pair _ _ hna _ _ => exact (hna .cap).elim

theorem all2_final_right {v : Tm} (hv : Value v) :
    ∀ {xs ys : List Tm}, All2 (JoinTm v) xs ys → (∀ x ∈ xs, Final x) → ∀ y ∈ ys, Final y
  | [], [], .nil, _, _, hy => by cases hy
  | _ :: xs, _ :: ys, .cons h ht, hfx, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.final hv (hfx _ (List.mem_cons_self ..))
    · exact all2_final_right hv ht (fun z hz => hfx z (List.mem_cons_of_mem _ hz)) y hy

theorem no_pstep_inner {E_in : List Frame} {r₁ b : Tm}
    (hEin : OkE E_in) (hr₁ : Redex r₁) (hno : ∀ b', PStep emptyRoots r₁ b' → False)
    (h : PStep emptyRoots (Flick.plug E_in r₁) b) : False := by
  obtain ⟨E₀, r₀, _, hE₀, hr₀, hq₀, -, rhs₀⟩ := h.inv
  obtain ⟨E', -, hE', hr'⟩ := decomp_plug_nonval hr₀ hr₁.1 hE₀ hEin hq₀.symm
  rcases rhs₀ with hh | ⟨g, rfl, hg⟩
  · exact hno _ (hr' ▸ PStep.head hE' hh)
  · exact hno _ (hr' ▸ PStep.glob hE' hg)

theorem all2_split3 {α β : Type} {R : α → β → Prop} {xs₁ ys₁ : List α} {x : α} {zs : List β}
    (h : All2 R (xs₁ ++ x :: ys₁) zs) :
    ∃ xs₂ y ys₂, zs = xs₂ ++ y :: ys₂ ∧ All2 R xs₁ xs₂ ∧ R x y ∧ All2 R ys₁ ys₂ := by
  induction xs₁ generalizing zs with
  | nil =>
    cases h with
    | cons r ht => exact ⟨[], _, _, rfl, .nil, r, ht⟩
  | cons a xs₁ ih =>
    cases h with
    | cons ha ht =>
      obtain ⟨xs₂, y, ys₂, rfl, hxs, hx, hys⟩ := ih ht
      exact ⟨_ :: xs₂, y, ys₂, rfl, .cons ha hxs, hx, hys⟩

theorem RelFrame.isTry_iff {v : Tm} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) :
    F₁.isTry ↔ F₂.isTry := by cases h <;> simp [Frame.isTry]

theorem RelFrame.isInside_iff {v : Tm} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) :
    F₁.isInside ↔ F₂.isInside := by cases h <;> simp [Frame.isInside]

theorem RelFrame.isCtl_iff {v : Tm} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) :
    F₁.isCtl ↔ F₂.isCtl := by cases h <;> simp [Frame.isCtl]

theorem RelFrame.catches_iff {v : Tm} {p ℓ : Nat} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) :
    F₁.catches p ℓ ↔ F₂.catches p ℓ := by cases h <;> simp [Frame.catches]

theorem RelFrame.resumes_iff {v : Tm} {p : Nat} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) :
    F₁.resumes p ↔ F₂.resumes p := by cases h <;> simp [Frame.resumes]

theorem RelFrames.not_resumes {v : Tm} {p : Nat} {E₁ E₂ : List Frame}
    (hrel : All2 (RelFrame v) E₁ E₂) (hn : ∀ G ∈ E₁, ¬ G.resumes p) :
    ∀ G ∈ E₂, ¬ G.resumes p := by
  induction hrel with
  | nil => intro G hG; cases hG
  | cons r _ ih =>
    intro G hG
    rcases List.mem_cons.mp hG with rfl | hG
    · exact fun hr => hn _ (List.mem_cons_self ..) (r.resumes_iff.mpr hr)
    · exact ih (fun H hH => hn H (List.mem_cons_of_mem _ hH)) G hG


end PureJoin

end Flick.Equiv
