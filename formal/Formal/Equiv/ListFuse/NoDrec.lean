import Formal.Equiv.ListFuse.JoinPHead

namespace Flick.Equiv

section PureJoin

open Flick.Elab

/-! ### Runtime steps, configurations, `ctxEquiv_of_pure_join`, and `CtxEquiv` laws -/

def _root_.Flick.Tm.NoDrec : Tm → Prop
  | .var _ | .lit _ | .loc _ | .const _ | .ctor _ | .rnil | .anil | .todo
  | .cap _ | .own _ | .glob _ | .kont _ _ | .hole _ => True
  | .lam b | .fix b | .task b | .await b | .lazy b | .force b | .raise b
  | .scope b | .proj b _ | .inside _ b | .hdone _ b | .unw _ _ b | .settle _ b => b.NoDrec
  | .app a b | .let_ a b | .letrec a b | .rcons _ a b | .update a _ b
  | .match_ a b | .acons _ a b | .try_ a b | .handle a b | .hres _ _ a b
  | .hkeep _ _ _ a b => a.NoDrec ∧ b.NoDrec
  | .aguard _ a b c | .hdl _ a b c | .hwith _ _ _ a b c | .hkarm _ _ _ a b c =>
      a.NoDrec ∧ b.NoDrec ∧ c.NoDrec
  | .hctl _ _ _ _ _ a b c d => a.NoDrec ∧ b.NoDrec ∧ c.NoDrec ∧ d.NoDrec
  | .drec _ _ => False

theorem _root_.Flick.Tm.NoDrec.rename : ∀ {e : Tm}, e.NoDrec → ∀ (ξ : Nat → Nat), (e.rename ξ).NoDrec := by
  intro e
  induction e <;> intro h ξ <;> simp_all [Tm.NoDrec, Tm.rename]

theorem _root_.Flick.Tm.NoDrec.subst : ∀ {e : Tm} {σ : Nat → Tm},
    e.NoDrec → (∀ i, (σ i).NoDrec) → (e.subst σ).NoDrec := by
  have lift : ∀ {n : Nat} {σ : Nat → Tm},
      (∀ i, (σ i).NoDrec) → (∀ i, (Flick.liftS n σ i).NoDrec) := by
    intro n σ hσ i
    dsimp [Flick.liftS]
    split
    · exact trivial
    · exact (hσ _).rename _
  intro e
  induction e with
  | var _ => intro σ _ hσ; exact hσ _
  | lam _ ih | fix _ ih | scope _ ih =>
    intro σ h hσ; exact ih h (lift hσ)
  | app _ _ ih₁ ih₂ | rcons _ _ _ ih₁ ih₂ | update _ _ _ ih₁ ih₂ | match_ _ _ ih₁ ih₂
  | try_ _ _ ih₁ ih₂ | handle _ _ ih₁ ih₂ | hres _ _ _ _ ih₁ ih₂ | hkeep _ _ _ _ _ ih₁ ih₂ =>
    intro σ h hσ; exact ⟨ih₁ h.1 hσ, ih₂ h.2 hσ⟩
  | let_ _ _ ih₁ ih₂ =>
    intro σ h hσ; exact ⟨ih₁ h.1 hσ, ih₂ h.2 (lift hσ)⟩
  | letrec _ _ ih₁ ih₂ =>
    intro σ h hσ; exact ⟨ih₁ h.1 (lift hσ), ih₂ h.2 (lift hσ)⟩
  | acons _ _ _ ih₁ ih₂ =>
    intro σ h hσ; exact ⟨ih₁ h.1 (lift hσ), ih₂ h.2 hσ⟩
  | aguard _ _ _ _ ih₁ ih₂ ih₃ =>
    intro σ h hσ; exact ⟨ih₁ h.1 (lift hσ), ih₂ h.2.1 (lift hσ), ih₃ h.2.2 hσ⟩
  | hdl _ _ _ _ ih₁ ih₂ ih₃ | hwith _ _ _ _ _ _ ih₁ ih₂ ih₃ | hkarm _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    intro σ h hσ; exact ⟨ih₁ h.1 hσ, ih₂ h.2.1 hσ, ih₃ h.2.2 hσ⟩
  | hctl _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro σ h hσ; exact ⟨ih₁ h.1 hσ, ih₂ h.2.1 hσ, ih₃ h.2.2.1 hσ, ih₄ h.2.2.2 hσ⟩
  | proj _ _ ih | task _ ih | await _ ih | lazy _ ih | force _ ih | raise _ ih | inside _ _ ih
  | hdone _ _ ih | unw _ _ _ ih | settle _ _ ih =>
    intro σ h hσ; exact ih h hσ
  | drec _ _ => intro _ h _; cases h
  | lit | loc | const | ctor | rnil | anil | todo | cap | own | glob | kont | hole =>
    intro _ _ _; exact trivial

theorem _root_.Flick.Tm.NoDrec.noBadDrecOuter : ∀ {e : Tm}, e.NoDrec → ¬ e.HasBadDrecOuter := by
  intro e
  induction e <;> intro h hb <;> simp_all [Tm.NoDrec, Tm.HasBadDrecOuter]

private theorem _root_.Flick.Tm.NoDrec.field {w f : Tm} {l : Label} (hw : w.NoDrec) (hf : w.field l = some f) :
    f.NoDrec := by
  induction w with
  | rcons l' e r _ ihr =>
    simp only [Tm.field] at hf
    split at hf
    · cases hf; exact hw.1
    · exact ihr hw.2 hf
  | drec _ _ => cases hw
  | _ => simp [Tm.field] at hf

private theorem _root_.Flick.Tm.NoDrec.setField {v w v' : Tm} {l : Label} (hv : v.NoDrec) (hw : w.NoDrec)
    (hsf : v.setField l w = some v') : v'.NoDrec := by
  induction v generalizing v' with
  | rcons l' e r _ ihr =>
    simp only [Tm.setField] at hsf
    split at hsf
    · cases hsf; exact ⟨hw, hv.2⟩
    · cases h' : r.setField l w with
      | none => rw [h'] at hsf; simp at hsf
      | some r' =>
        rw [h'] at hsf; simp only [Option.map_some, Option.some.injEq] at hsf; subst hsf
        exact ⟨hv.1, ihr hv.2 h'⟩
  | _ => simp [Tm.setField] at hsf

private theorem _root_.Flick.Tm.NoDrec.matchP_binds : ∀ (p : Pat) {w : Tm} {δ : List Tm},
    w.NoDrec → Flick.matchP p w = some δ → ∀ u ∈ δ, u.NoDrec
  | .wild, _, _, _, h, u, hu => by simp [Flick.matchP] at h; subst h; cases hu
  | .var, _, _, hw, h, u, hu => by
    simp [Flick.matchP] at h; subst h; rcases List.mem_cons.mp hu with rfl | hu
    · exact hw
    · cases hu
  | .lit _, w, _, _, h, u, hu => by cases w <;> simp [Flick.matchP] at h; rcases h with ⟨_, rfl⟩; cases hu
  | .ctor _, w, _, _, h, u, hu => by cases w <;> simp [Flick.matchP] at h; rcases h with ⟨_, rfl⟩; cases hu
  | .app p q, w, _, hw, h, u, hu => by
    cases w with
    | app f e =>
      obtain ⟨δ₁, δ₂, h1, h2, rfl⟩ := Flick.matchP_app.mp h
      rcases List.mem_append.mp hu with hu | hu
      · exact Tm.NoDrec.matchP_binds p hw.1 h1 u hu
      · exact Tm.NoDrec.matchP_binds q hw.2 h2 u hu
    | _ => simp [Flick.matchP] at h
  | .rany, w, _, _, h, u, hu => by cases w <;> simp [Flick.matchP] at h <;> subst h <;> cases hu
  | .rfield l p r, w, _, hw, h, u, hu => by
    obtain ⟨x, δ₁, δ₂, hx, h1, h2, rfl⟩ := Flick.matchP_rfield.mp h
    rcases List.mem_append.mp hu with hu | hu
    · exact Tm.NoDrec.matchP_binds p (hw.field hx) h1 u hu
    · exact Tm.NoDrec.matchP_binds r hw h2 u hu
  | .or p q, w, _, hw, h, u, hu => by
    rcases Flick.matchP_or.mp h with h1 | ⟨_, h2⟩
    · exact Tm.NoDrec.matchP_binds p hw h1 u hu
    · exact Tm.NoDrec.matchP_binds q hw h2 u hu

private def frameNoDrec : Frame → Prop
  | .appL a | .appR a | .rconsL _ a | .rconsR _ a | .updL _ a | .updR a _ | .hresB _ _ a => a.NoDrec
  | .let_ b | .match_ b | .try_ b | .hkeep _ _ _ b => b.NoDrec
  | .hwith _ _ _ al r => al.NoDrec ∧ r.NoDrec
  | .hctlA _ _ _ _ _ al r k => al.NoDrec ∧ r.NoDrec ∧ k.NoDrec
  | .hkarmA _ _ _ al k => al.NoDrec ∧ k.NoDrec
  | _ => True

private theorem _root_.Flick.Tm.NoDrec.frame_iff (F : Frame) (x : Tm) :
    (F.plug x).NoDrec ↔ frameNoDrec F ∧ x.NoDrec := by
  cases F <;> simp only [Frame.plug, frameNoDrec, Tm.NoDrec] <;> constructor <;> intro h
  all_goals first
    | exact ⟨trivial, h⟩
    | exact h.2
    | exact ⟨h.2, h.1⟩
    | exact ⟨h.1, h.2⟩
    | exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    | exact ⟨h.1.1, h.1.2, h.2⟩
    | exact ⟨⟨h.1, h.2.1, h.2.2.2⟩, h.2.2.1⟩
    | exact ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩
    | exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
    | exact ⟨h.1.1, h.2, h.1.2⟩

private theorem plug_noDrec_iff (E : List Frame) (x : Tm) :
    (Flick.plug E x).NoDrec ↔ (∀ F ∈ E, frameNoDrec F) ∧ x.NoDrec := by
  induction E generalizing x with
  | nil => simp [Flick.plug]
  | cons F E ih =>
    simp only [Flick.plug]
    rw [ih, Tm.NoDrec.frame_iff]
    constructor
    · rintro ⟨hE, hF, hx⟩
      exact ⟨fun G hG => (List.mem_cons.mp hG).elim (fun he => he ▸ hF) (hE G), hx⟩
    · rintro ⟨hFE, hx⟩
      exact ⟨fun G hG => hFE G (by simp [hG]), hFE F (by simp), hx⟩

theorem PHead.noDrec {a b : Tm} (ha : a.NoDrec) (hh : PHead a b) : b.NoDrec := by
  have inst_nd : ∀ {b : Tm} {δ : List Tm}, b.NoDrec → (∀ u ∈ δ, u.NoDrec) → (b.subst (inst δ)).NoDrec := by
    intro b δ hb hδ
    apply hb.subst
    intro i
    dsimp [inst]
    split
    · exact hδ _ (List.getElem_mem _)
    · exact trivial
  cases hh with
  | beta => exact inst_nd ha.1 (by intro u hu; simp at hu; subst hu; exact ha.2)
  | fix => exact inst_nd ha.1 (by intro u hu; simp at hu; rcases hu with rfl | rfl; exact ha.2; exact ha.1)
  | let_ => exact inst_nd ha.2 (by intro u hu; simp at hu; subst hu; exact ha.1)
  | letrec => exact inst_nd ha.2 (by intro u hu; simp at hu; subst hu; exact ha.1)
  | proj _ hf =>
    have hw : _ := ha
    dsimp only [Tm.NoDrec] at hw
    exact Tm.NoDrec.field hw hf
  | update _ _ hsf => exact ha.1.setField ha.2 hsf
  | matchYes _ hm => exact inst_nd ha.2.1 (Tm.NoDrec.matchP_binds _ ha.1 hm)
  | matchNo => exact ⟨ha.1, ha.2.2⟩
  | guardYes _ hm =>
    refine ⟨inst_nd ha.2.1 (Tm.NoDrec.matchP_binds _ ha.1 hm),
      inst_nd ha.2.2.1 (Tm.NoDrec.matchP_binds _ ha.1 hm), ⟨ha.1, ha.2.2.2⟩, trivial⟩
  | guardNo => exact ⟨ha.1, ha.2.2.2⟩
  | tryVal => exact ha.1
  | intEq => exact trivial
  | funcRef => exact ha.2
  | hwithVal => exact ⟨ha.2.1, ha.2.2⟩
  | hctlTail hEi hk _ =>
    subst hk
    have hEiN := (plug_noDrec_iff _ _).mp ha.2.2.2
    exact ⟨ha.1, ha.2.1, (plug_noDrec_iff _ _).mpr ⟨hEiN.1, ha.2.2.1⟩⟩
  | hctlDisc hEi hk _ =>
    subst hk
    have hEiN := (plug_noDrec_iff _ _).mp ha.2.2.2
    exact ⟨ha.1, ha.2.1, (plug_noDrec_iff _ _).mpr ⟨hEiN.1, ha.2.2.1⟩⟩
  | hresVal hA ha' _ =>
    subst ha'
    have hAN := (plug_noDrec_iff _ _).mp ha.1
    exact (plug_noDrec_iff _ _).mpr ⟨hAN.1, ha.2⟩
  | hdoneVal => exact ha
  | hkeepVal => exact ha.2
  | hkarmVal hEi hk _ =>
    subst hk
    have hEiN := (plug_noDrec_iff _ _).mp ha.2.2
    exact ⟨ha.1, (plug_noDrec_iff _ _).mpr ⟨hEiN.1, ha.2.1⟩⟩

theorem PStep.noDrec {a b : Tm} (ha : a.NoDrec) (h : PStep emptyRoots a b) : b.NoDrec := by
  cases h with
  | head _ hh =>
    rw [plug_noDrec_iff] at ha ⊢
    exact ⟨ha.1, PHead.noDrec ha.2 hh⟩
  | glob _ hg => simp [emptyRoots] at hg

theorem PSteps.noDrec {a b : Tm} (ha : a.NoDrec) (h : PSteps emptyRoots a b) : b.NoDrec := by
  induction h with
  | refl => exact ha
  | step hs _ ih => exact ih (PStep.noDrec ha hs)


end PureJoin

end Flick.Equiv
