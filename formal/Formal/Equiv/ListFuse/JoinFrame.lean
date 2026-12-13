import Formal.Equiv.ListFuse.JoinNorm

namespace Flick.Equiv

section PureJoin

open Flick.Elab

abbrev MemJoin (v : Tm) : Tm → Tm → Prop := JoinTm v

structure RgnJoin (v : Tm) (g₁ g₂ : Rgn) : Prop where
  live : g₁.live = g₂.live
  kids : All2 (JoinTm v) g₁.kids g₂.kids
  fins : All2 (JoinTm v) g₁.fins g₂.fins

inductive RelFrame (v : Tm) : Frame → Frame → Prop
  | appL {a₁ a₂} : JoinTm v a₁ a₂ → RelFrame v (.appL a₁) (.appL a₂)
  | appR {w₁ w₂} : Value w₁ → JoinTm v w₁ w₂ → RelFrame v (.appR w₁) (.appR w₂)
  | let_ {b₁ b₂} : JoinTm v b₁ b₂ → RelFrame v (.let_ b₁) (.let_ b₂)
  | match_ {al₁ al₂} : JoinTm v al₁ al₂ → RelFrame v (.match_ al₁) (.match_ al₂)
  | rconsL {l r₁ r₂} : JoinTm v r₁ r₂ → RelFrame v (.rconsL l r₁) (.rconsL l r₂)
  | rconsR {l w₁ w₂} : Value w₁ → JoinTm v w₁ w₂ → RelFrame v (.rconsR l w₁) (.rconsR l w₂)
  | proj {l} : RelFrame v (.proj l) (.proj l)
  | updL {l e₁ e₂} : JoinTm v e₁ e₂ → RelFrame v (.updL l e₁) (.updL l e₂)
  | updR {w₁ w₂ l} : Value w₁ → JoinTm v w₁ w₂ → RelFrame v (.updR w₁ l) (.updR w₂ l)
  | await : RelFrame v .await .await
  | try_ {al₁ al₂} : JoinTm v al₁ al₂ → RelFrame v (.try_ al₁) (.try_ al₂)
  | raise : RelFrame v .raise .raise
  | inside {p} : RelFrame v (.inside p) (.inside p)
  | hwith {p ℓ E al₁ al₂ r₁ r₂} : JoinTm v al₁ al₂ → JoinTm v r₁ r₂ →
      RelFrame v (.hwith p ℓ E al₁ r₁) (.hwith p ℓ E al₂ r₂)
  | hctlA {p ℓ κ tl E al₁ al₂ r₁ r₂ k₁ k₂} :
      JoinTm v al₁ al₂ → JoinTm v r₁ r₂ → JoinTm v k₁ k₂ →
      RelFrame v (.hctlA p ℓ κ tl E al₁ r₁ k₁) (.hctlA p ℓ κ tl E al₂ r₂ k₂)
  | hresB {p ℓ a₁ a₂} : JoinTm v a₁ a₂ → RelFrame v (.hresB p ℓ a₁) (.hresB p ℓ a₂)
  | hdone {p} : RelFrame v (.hdone p) (.hdone p)
  | hkeep {q ℓ E al₁ al₂} : JoinTm v al₁ al₂ →
      RelFrame v (.hkeep q ℓ E al₁) (.hkeep q ℓ E al₂)
  | hkarmA {q ℓ E al₁ al₂ k₁ k₂} : JoinTm v al₁ al₂ → JoinTm v k₁ k₂ →
      RelFrame v (.hkarmA q ℓ E al₁ k₁) (.hkarmA q ℓ E al₂ k₂)
  | force : RelFrame v .force .force
  | settle {ℓ} : RelFrame v (.settle ℓ) (.settle ℓ)

theorem RelFrame.ok {v : Tm} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) : F₁.ok → F₂.ok := by
  intro hk
  cases h with
  | appR hw hj => exact hj.val hw
  | rconsR hw hj => exact hj.val hw
  | updR hw hj => exact hj.val hw
  | _ => trivial

theorem RelFrames.ok {v : Tm} {E₁ E₂ : List Frame} (h : All2 (RelFrame v) E₁ E₂) :
    OkE E₁ → OkE E₂ := by
  induction h with
  | nil => intro _; exact OkE.nil
  | cons hf _ ih =>
    intro hE
    exact (ih hE.cons.2).cons' (hf.ok hE.cons.1)

theorem RelFrame.plug {v : Tm} {F₁ F₂ : Frame} {x₁ x₂ : Tm}
    (hf : RelFrame v F₁ F₂) (hx : JoinTm v x₁ x₂) : JoinTm v (F₁.plug x₁) (F₂.plug x₂) := by
  cases hf with
  | appL ha => exact .app hx ha
  | appR _ hw => exact .app hw hx
  | let_ hb => exact .let_ hx hb
  | match_ hal => exact .match_ hx hal
  | rconsL hr => exact .rcons hx hr
  | rconsR _ hj => exact .rcons hj hx
  | proj => exact .proj hx
  | updL he => exact .update hx he
  | updR _ hw => exact .update hw hx
  | await => exact .await hx
  | try_ hal => exact .try_ hx hal
  | raise => exact .raise hx
  | inside => exact .inside hx
  | hwith hal hr => exact .hwith hal hr hx
  | hctlA hal hr hk => exact .hctl hal hr hx hk
  | hresB ha => exact .hres ha hx
  | hdone => exact .hdone hx
  | hkeep hal => exact .hkeep hal hx
  | hkarmA hal hk => exact .hkarm hal hx hk
  | force => exact .force hx
  | settle => exact .settle hx

theorem RelFrames.plug {v : Tm} {E₁ E₂ : List Frame} {x₁ x₂ : Tm}
    (hE : All2 (RelFrame v) E₁ E₂) (hx : JoinTm v x₁ x₂) :
    JoinTm v (Flick.plug E₁ x₁) (Flick.plug E₂ x₂) := by
  induction hE generalizing x₁ x₂ with
  | nil => exact hx
  | cons hf _ ih => exact ih (hf.plug hx)

theorem RelFrame.isTry {v : Tm} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) : F₁.isTry ↔ F₂.isTry := by
  cases h <;> simp [Frame.isTry]

theorem RelFrame.isInside {v : Tm} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) :
    F₁.isInside ↔ F₂.isInside := by
  cases h <;> simp [Frame.isInside]

theorem RelFrame.isCtl {v : Tm} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) : F₁.isCtl ↔ F₂.isCtl := by
  cases h <;> simp [Frame.isCtl]

theorem RelFrame.catches {v : Tm} {p ℓ : Nat} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) :
    F₁.catches p ℓ ↔ F₂.catches p ℓ := by
  cases h <;> simp [Frame.catches]

theorem RelFrame.resumes {v : Tm} {p : Nat} {F₁ F₂ : Frame} (h : RelFrame v F₁ F₂) :
    F₁.resumes p ↔ F₂.resumes p := by
  cases h <;> simp [Frame.resumes]

theorem RelFrame.wrap {v : Tm} {p : Nat} {F₁ F₂ : Frame} {x₁ x₂ : Tm}
    (hf : RelFrame v F₁ F₂) (hx : JoinTm v x₁ x₂) :
    JoinTm v (F₁.wrap p x₁) (F₂.wrap p x₂) := by
  cases hf with
  | hwith hal _ =>
    simp only [Frame.wrap]; split; exact .hkeep hal hx; exact hx
  | hkeep hal =>
    simp only [Frame.wrap]; split; exact .hkeep hal hx; exact hx
  | _ => exact hx

theorem RelFrames.withs {v : Tm} {p : Nat} {E₁ E₂ : List Frame} {x₁ x₂ : Tm}
    (hE : All2 (RelFrame v) E₁ E₂) (hx : JoinTm v x₁ x₂) :
    JoinTm v (Flick.withs p E₁ x₁) (Flick.withs p E₂ x₂) := by
  induction hE generalizing x₁ x₂ with
  | nil => exact hx
  | cons hf _ ih => exact ih (hf.wrap hx)

def AltsOk (al : Tm) : Prop := AllAlts al ∧ ArmsGood al

def frameAltsWF : Frame → Prop
  | .hwith _ _ _ al _ => AltsOk al
  | .hctlA _ _ _ _ _ al _ _ => AltsOk al
  | .hkeep _ _ _ al => AltsOk al
  | .hkarmA _ _ _ al _ => AltsOk al
  | _ => True

theorem RelFrame.handles_eq {v : Tm} (hv : Value v) {F₁ F₂ : Frame}
    (hf : RelFrame v F₁ F₂) (hwf : frameAltsWF F₁) (Ef o : Name) :
    F₁.handles Ef o = F₂.handles Ef o := by
  cases hf with
  | @hwith p ℓ E al₁ al₂ r₁ r₂ hal _ =>
    simp only [Frame.handles]
    by_cases he : E = Ef
    · by_cases hnone : al₁.armOf o = none
      · have hnone2 := hal.armOf_none hv hwf.1 o hnone
        simp [he, hnone, hnone2]
      · cases hs : al₁.armOf o with
        | none => exact (hnone hs).elim
        | some b₁ =>
          obtain ⟨b₂, hs₂, _⟩ := hal.armOf_some hv hwf.2 hs
          simp [he, hs₂]
    · simp [he]
  | @hkeep q ℓ E al₁ al₂ hal =>
    simp only [Frame.handles]
    by_cases he : E = Ef
    · by_cases hnone : al₁.armOf o = none
      · have hnone2 := hal.armOf_none hv hwf.1 o hnone
        simp [he, hnone, hnone2]
      · cases hs : al₁.armOf o with
        | none => exact (hnone hs).elim
        | some b₁ =>
          obtain ⟨b₂, hs₂, _⟩ := hal.armOf_some hv hwf.2 hs
          simp [he, hs₂]
    · simp [he]
  | _ => rfl

theorem RelFrames.handles_none {v : Tm} (hv : Value v) {E₁ E₂ : List Frame}
    (hE : All2 (RelFrame v) E₁ E₂) (hwf : ∀ F ∈ E₁, frameAltsWF F) (Ef o : Name)
    (hn : ∀ G ∈ E₁, G.handles Ef o = none) : ∀ G ∈ E₂, G.handles Ef o = none := by
  induction hE with
  | nil => intro _ h; cases h
  | cons hf _ ih =>
    intro G hG
    rcases List.mem_cons.mp hG with rfl | hG'
    · rw [← hf.handles_eq hv (hwf _ (by simp)) Ef o]
      exact hn _ (by simp)
    · exact ih (fun F hF => hwf F (by simp [hF])) (fun G' hG' => hn G' (by simp [hG'])) G hG'

private theorem rhead_ne_phead {Λ Λ' : List Rgn} {μ μ' : List Tm} {e e' e'' : Tm}
    (hr : RHead Λ μ e Λ' μ' e') (hp : PHead e e'') : False := by
  cases hr with
  | tryRaise hv => cases hp with | tryVal hv' => cases hv'
  | hctlRaise _ _ hv | hresRaise _ _ hv | hkarmRaise _ _ hv =>
    cases hp <;> cases (‹Value _› : Value (.raise _))
  | hctlUnw | hresUnw | hkarmUnw | hwithCatch =>
    cases hp <;> cases (‹Value _› : Value (.unw _ _ _))
  | _ => cases hp

theorem PStep.step_det {root : Roots} {l : Lbl} {Λ Λ' : List Rgn} {μ μ' : List Tm}
    {a b a' : Tm} (hp : PStep emptyRoots a b) (hs : Step root l Λ μ a (.cfg Λ' μ' a')) :
    l = .pure ∧ Λ' = Λ ∧ μ' = μ ∧ a' = b := by
  have no_raise : ∀ {E : List Frame} {F : Frame} {v : Tm}, OkE E → F.ok → Value v →
      a = Flick.plug E (F.plug (.raise v)) → False := by
    intro E F v hE hF hv hq
    rw [hq] at hp
    obtain ⟨E₀, r, _, hE₀, hr, hq', -, hrhs⟩ := hp.inv
    obtain ⟨E', -, hE', hraise⟩ := decomp_plug_nonval hr (Flick.Elab.raise_redex hv).1 hE₀ (hE.cons' hF) hq'.symm
    have hpr : PStep emptyRoots (.raise v) (Flick.plug E' _) := hraise ▸ PStep.mk hE' hrhs
    exact not_pstep_raise_val hv hpr
  have no_unw : ∀ {E : List Frame} {F : Frame} {p ℓ : Nat} {u : Tm}, OkE E → F.ok →
      a = Flick.plug E (F.plug (.unw p ℓ u)) → False := by
    intro E F p ℓ u hE hF hq
    rw [hq] at hp
    obtain ⟨E₀, r, _, hE₀, hr, hq', -, hrhs⟩ := hp.inv
    obtain ⟨E', -, hE', hunw⟩ := decomp_plug_nonval hr (Flick.Elab.unw_redex p ℓ u).1 hE₀ (hE.cons' hF) hq'.symm
    have hpu : PStep emptyRoots (.unw p ℓ u) (Flick.plug E' _) := hunw ▸ PStep.mk hE' hrhs
    exact not_pstep_unw hpu
  have no_redex : ∀ {E : List Frame} {r : Tm}, OkE E → Redex r → a = Flick.plug E r →
      (∀ r', PHead r r' → False) → False := by
    intro E r hE hr hq hno
    rw [hq] at hp
    obtain ⟨E₀, r₀, _, hE₀, hr₀, hq', -, hrhs⟩ := hp.inv
    obtain ⟨rfl, hr_eq⟩ := decomp_eq hr₀ hr hE₀ hE hq'.symm
    rcases hrhs with hph | ⟨_, _, hg⟩
    · exact hno _ (hr_eq ▸ hph)
    · simp [emptyRoots] at hg
  cases hs with
  | pure hE hh =>
    have hp' : PStep emptyRoots (Flick.plug _ _) (Flick.plug _ _) := .head hE hh
    exact ⟨rfl, rfl, rfl, (hp.det hp').symm⟩
  | glob hE _ =>
    exact (no_redex hE (glob_redex _) rfl (fun _ hh => by cases hh)).elim
  | rt hE hh =>
    rcases hh.redex' with hr | ⟨F, v, hF, hv, rfl⟩ | ⟨F, p, ℓ, u, hF, rfl⟩
    · exact (no_redex hE hr rfl (fun _ hp' => rhead_ne_phead hh hp')).elim
    · exact (no_raise hE hF hv rfl).elim
    · exact (no_unw hE hF rfl).elim
  | addFin hE _ _ hv =>
    exact (no_redex hE (Flick.Elab.fin_redex (.inl rfl) hv) rfl (fun _ hh => by cases hh)).elim
  | spawn hE _ _ hv =>
    exact (no_redex hE (Flick.Elab.fin_redex (.inr rfl) hv) rfl (fun _ hh => by cases hh)).elim
  | performRoot hE _ _ _ hv =>
    exact (no_redex hE (Flick.Elab.perform_redex hv) rfl (fun _ hh => by cases hh)).elim
  | raise hE hF _ _ _ hv => exact (no_raise hE hF hv rfl).elim
  | unw hE hF => exact (no_unw hE hF rfl).elim
  | performAbort hE hEi _ _ hv | performTail hE hEi _ _ hv | performCtl hE hEi _ _ hv =>
    exact (no_redex (hEi.append' (hE.cons' (F := .hwith _ _ _ _ _) trivial))
      (Flick.Elab.perform_redex hv) (plug_append _ (.hwith _ _ _ _ _ :: _) _).symm
      (fun _ hh => by cases hh)).elim
  | performKept hE hEi _ _ hv _ =>
    exact (no_redex (hEi.append' (hE.cons' (F := .hkeep _ _ _ _) trivial))
      (Flick.Elab.perform_redex hv) (plug_append _ (.hkeep _ _ _ _ :: _) _).symm
      (fun _ hh => by cases hh)).elim
  | resume hE hA _ _ _ hu =>
    exact (no_redex (hA.append' (hE.cons' (F := .hctlA _ _ _ _ _ _ _ _) trivial))
      (Flick.Elab.kont_redex hu) (plug_append _ (.hctlA _ _ _ _ _ _ _ _ :: _) _).symm
      (fun _ hh => by cases hh)).elim


end PureJoin

end Flick.Equiv
