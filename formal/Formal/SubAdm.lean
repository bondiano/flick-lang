import Formal.Weaken
import Formal.Order

/-!
# (Sub) is admissible (core.md §2.3)

Raising the result type along `≤` and the stage along `⊑` keeps a derivation.
-/

namespace Flick

variable {S : Sig}

/-- Subsumption between judgment forms. -/
def JLe (S : Sig) : J → J → Prop
  | .ex t φ, .ex t' φ' => LeLive S t t' ∧ φ.le φ'
  | .alts t r φ, .alts t' r' φ' => t = t' ∧ LeLive S r r' ∧ φ.le φ'
  | .halts ε H r φ, .halts ε' H' r' φ' => ε = ε' ∧ H = H' ∧ LeLive S r r' ∧ φ.le φ'
  | .dfs fs, .dfs fs' => fs = fs'
  | .harms E us t φ s, .harms E' us' t' φ' s' => E = E' ∧ us = us' ∧ t = t' ∧ φ = φ' ∧ s = s'
  | _, _ => False

theorem JLe.ex {t φ J'} (h : JLe S (.ex t φ) J') :
    ∃ t' φ', J' = .ex t' φ' ∧ LeLive S t t' ∧ φ.le φ' := by
  cases J' <;> simp only [JLe] at h
  exact ⟨_, _, rfl, h⟩

theorem JLe.alts {t r φ J'} (h : JLe S (.alts t r φ) J') :
    ∃ r' φ', J' = .alts t r' φ' ∧ LeLive S r r' ∧ φ.le φ' := by
  cases J' <;> simp only [JLe] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨_, _, rfl, h⟩

theorem JLe.halts {ε H r φ J'} (h : JLe S (.halts ε H r φ) J') :
    ∃ r' φ', J' = .halts ε H r' φ' ∧ LeLive S r r' ∧ φ.le φ' := by
  cases J' <;> simp only [JLe] at h
  obtain ⟨rfl, rfl, h⟩ := h
  exact ⟨_, _, rfl, h⟩

theorem JLe.dfs {fs J'} (h : JLe S (.dfs fs) J') : J' = .dfs fs := by
  cases J' <;> simp only [JLe] at h
  rw [h]

theorem JLe.st {t φ φ'} (h : φ.le φ') : JLe S (.ex t φ) (.ex t φ') := ⟨.refl, h⟩

theorem Ty.field_rcons {R : Ty} {l t} (h : R.field l = some t) :
    ∃ l' t' R', R = .rcons l' t' R' := by
  cases R <;> simp [Ty.field] at h
  exact ⟨_, _, _, rfl⟩

/-- A supertype of a record is a record with the same labels. -/
theorem LeLive.isRec {R R' : Ty} (hR : R.IsRec) (h : LeLive S R R') :
    R'.IsRec ∧ R'.labels = R.labels := by
  induction R generalizing R' with
  | rnil => obtain rfl := (h.eq_plain rfl).rnil_right; exact ⟨hR, rfl⟩
  | rcons l t r _ ih =>
    obtain ⟨_, _, rfl, _, hr, _⟩ := h.rcons_left
    obtain ⟨h₁, h₂⟩ := ih hR hr
    exact ⟨h₁, by simp [Ty.labels, h₂]⟩
  | _ => exact hR.elim

/-- A field of a supertype of a record is a supertype of the field. -/
theorem LeLive.field {R R' : Ty} {l t} (h : LeLive S R R') (hf : R.field l = some t) :
    ∃ t', R'.field l = some t' ∧ LeLive S t t' := by
  induction R generalizing R' with
  | rcons l' u r _ ih =>
    obtain ⟨u', _, rfl, hu, hr, _⟩ := h.rcons_left
    simp only [Ty.field] at hf ⊢
    split at hf
    · cases hf; exact ⟨u', by simp [*], hu⟩
    · simp only [*, ite_false]
  | _ => simp [Ty.field] at hf

theorem Typ.sub {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) : ∀ {J'}, JLe S J J' → Typ S Ψ Θ Γ e J' := by
  induction h with
  | conv _ he ih =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact ih ⟨(LeLive.equiv he).trans h₁, h₂⟩
  | var hi hts hH hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .var hi hts hH (hT.trans (·.trans h₁))
  | allVar hi hk hc => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .conv (.allVar hi hk hc) (h₁.eq_plain rfl).symm
  | allI hv he => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .conv (.allI hv he) (h₁.eq_plain rfl).symm
  | lam hb hn hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .lam hb hn (hT.trans h₁)
  | app _ _ hψ hT ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .app (ih₁ (.st h₂)) (ih₂ (.st h₂)) (Stage.le_trans hψ h₂) (hT.trans h₁)
  | let_ _ _ ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .let_ (ih₁ (.st h₂)) (ih₂ ⟨h₁, h₂⟩)
  | letGen he _ _ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .letGen he (ih₂ ⟨h₁, h₂⟩)
  | letrec hf hn _ _ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .letrec hf hn (ih₂ ⟨h₁, h₂⟩)
  | fix hf hn hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .fix hf hn (hT.trans h₁)
  | lit => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; obtain rfl := (h₁.eq_plain rfl).base_right; exact .lit
  | loc hl => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .conv (.loc hl) (h₁.eq_plain rfl).symm
  | const hc hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .const hc (hT.trans h₁)
  | ctor hK hk hH hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .ctor hK hk hH (hT.trans h₁)
  | rnil => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; obtain rfl := (h₁.eq_plain rfl).rnil_right; exact .rnil
  | rcons hR hl _ _ ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    obtain ⟨_, _, rfl, ht, hr, _⟩ := h₁.rcons_left
    obtain ⟨hR', hl'⟩ := hr.isRec hR
    exact .rcons hR' (hl' ▸ hl) (ih₁ ⟨ht, h₂⟩) (ih₂ ⟨hr, h₂⟩)
  | proj _ hf hT ih =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .proj (ih (.st h₂)) hf (hT.trans h₁)
  | update _ hf _ ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    obtain ⟨_, hf', ht⟩ := h₁.field hf
    exact .update (ih₁ ⟨h₁, h₂⟩) hf' (ih₂ ⟨ht, h₂⟩)
  | match_ _ _ hc ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .match_ (ih₁ (.st h₂)) (ih₂ ⟨rfl, h₁, h₂⟩) hc
  | anil => intro _ hJ; obtain ⟨_, _, rfl, _, _⟩ := hJ.alts; exact .anil
  | acons hp _ _ ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.alts
    exact .acons hp (ih₁ ⟨h₁, h₂⟩) (ih₂ ⟨rfl, h₁, h₂⟩)
  | aguard hp _ _ _ ih₁ ih₂ ih₃ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.alts
    exact .aguard hp (ih₁ (.st h₂)) (ih₂ ⟨h₁, h₂⟩) (ih₃ ⟨rfl, h₁, h₂⟩)
  | aref hK hU hn hfr hlc hpA _ _ ihA ihr =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.alts
    exact .aref hK hU hn hfr hlc hpA
      (fun θ hθ hu => ihA θ hθ hu ⟨by
        simp only [Ty.up_def]; exact (h₁.substT _).substT θ, Stage.le_substT θ (Stage.le_substT _ h₂)⟩)
      (ihr ⟨rfl, h₁, h₂⟩)
  | todo => intro _ hJ; obtain ⟨_, _, rfl, _, _⟩ := hJ.ex; exact .todo
  | task he hψ hn hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .task he hψ hn (hT.trans h₁)
  | await _ hφ hT ih =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .await (ih (.st h₂)) (Stage.le_trans hφ h₂) (hT.trans h₁)
  | lazy he hψ hn hφ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .conv (.lazy he hψ hn (Stage.le_trans hφ h₂)) (h₁.eq_plain rfl).symm
  | force _ hφ hT ih =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .force (ih (.st h₂)) (Stage.le_trans hφ h₂) (hT.trans h₁)
  | lazyLoc hl => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .conv (.lazyLoc hl) (h₁.eq_plain rfl).symm
  | settle hl he hψ hφ hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .settle hl he hψ (Stage.le_trans hφ h₂) (hT.trans h₁)
  | raise _ hφ ih =>
    intro _ hJ; obtain ⟨_, _, rfl, _, h₂⟩ := hJ.ex
    exact .raise (ih (.st h₂)) (Stage.le_trans hφ h₂)
  | raiseAdt _ hU hφ ih =>
    intro _ hJ; obtain ⟨_, _, rfl, _, h₂⟩ := hJ.ex
    exact .raiseAdt (ih (.st h₂)) hU (Stage.le_trans hφ h₂)
  | errVal _ hU hE ih =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    obtain ⟨_, rfl, he⟩ := (h₁.eq_plain rfl).errors_right
    exact .errVal (ih (.st h₂)) hU (by rw [he.asRow]; exact hE)
  | funcRef _ hc ih =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    obtain ⟨_, rfl, he⟩ := (h₁.eq_plain rfl).funcRef_right
    exact .funcRef ((ih (.st h₂)).conv he.symm) hc
  | tryR _ _ hφ hs ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .tryR (ih₁ ⟨h₁, Stage.le_refl _⟩) (ih₂ ⟨rfl, rfl, h₁, h₂⟩) (Stage.le_trans hφ h₂) hs
  | tryP _ _ ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .tryP (ih₁ ⟨h₁, Stage.le_refl _⟩) (ih₂ ⟨rfl, rfl, h₁, h₂⟩)
  | handle hv hv' hU hE _ hc ha hφ _ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .handle hv hv' hU hE (ih₂ ⟨rfl, rfl, h₁, h₂⟩) hc ha (Stage.le_trans hφ h₂)
  | hnil hH => intro _ hJ; obtain ⟨_, _, rfl, _, _⟩ := hJ.halts; exact .hnil hH
  | hcons hp _ _ hH ih₁ ih₂ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.halts
    exact .hcons hp (ih₁ ⟨h₁, h₂⟩) (ih₂ ⟨rfl, rfl, h₁, h₂⟩) hH
  | hguard hp _ _ _ hH ih₁ ih₂ ih₃ =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.halts
    exact .hguard hp (ih₁ (.st h₂)) (ih₂ ⟨h₁, h₂⟩) (ih₃ ⟨rfl, rfl, h₁, h₂⟩) hH
  | scope hn hF hb hφ' hφ hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .scope hn hF hb hφ' (Stage.le_trans hφ h₂) (hT.trans h₁)
  | inside hF hb hφ' ht hε hφ hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .inside hF hb hφ' ht hε (Stage.le_trans hφ h₂) (hT.trans h₁)
  | cap => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; obtain rfl := (h₁.eq_plain rfl).hnd_rg_right; exact .cap
  | own => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; obtain rfl := (h₁.eq_plain rfl).owner_rg_right; exact .own
  | drec hc hk hr hn hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .drec hc hk hr hn (hT.trans h₁)
  | dnil => intro _ hJ; rw [hJ.dfs]; exact .dnil
  | dcons he hr => intro _ hJ; rw [hJ.dfs]; exact .dcons he hr
  | dproj _ hc hk hl hts hH hT ih =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .dproj (ih (.st h₂)) hc hk hl hts hH (hT.trans h₁)
  | glob hg hts hH hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .glob hg hts hH (hT.trans h₁)
  | perform hus hop hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .perform hus hop (hT.trans h₁)
  | hanil =>
    intro J' hJ; cases J' <;> simp only [JLe] at hJ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hJ; exact .hanil
  | hatail hus hop hb hr =>
    intro J' hJ; cases J' <;> simp only [JLe] at hJ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hJ; exact .hatail hus hop hb hr
  | haabort hus hop hb hr =>
    intro J' hJ; cases J' <;> simp only [JLe] at hJ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hJ; exact .haabort hus hop hb hr
  | hactl hus hop hb hr =>
    intro J' hJ; cases J' <;> simp only [JLe] at hJ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hJ; exact .hactl hus hop hb hr
  | hdl hus hal hn hrf hψ he hφ₀ hOb hc hφ hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .hdl hus hal hn hrf hψ he hφ₀ hOb hc (Stage.le_trans hφ h₂) (hT.trans h₁)
  | hwith hus hℓ hal hrf hψ he hφ₀ hc hφ hT hat =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .hwith hus hℓ hal hrf hψ he hφ₀ hc (Stage.le_trans hφ h₂) (hT.trans h₁)
      (Stage.atom_le h₂ hat)
  | hctl hus hℓ hal hrf hψ hop hc htl hE hk hno hp hφ₀ ha hl hcm hφ hT hat =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .hctl hus hℓ hal hrf hψ hop hc htl hE hk hno hp hφ₀ ha hl hcm (Stage.le_trans hφ h₂) (hT.trans h₁)
      (Stage.atom_le h₂ hat)
  | hkeep hus hℓ hal he hφ₀ hc hle hφ hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .hkeep hus hℓ hal he hφ₀ hc hle (Stage.le_trans hφ h₂) (hT.trans h₁)
  | hkarm hus hℓ hal hop hE hk hno hp hφ₀ hc ha hle hφ hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .hkarm hus hℓ hal hop hE hk hno hp hφ₀ hc ha hle (Stage.le_trans hφ h₂) (hT.trans h₁)
  | hres hℓ hb hA ha hp hl hcp hφ hT =>
    intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex
    exact .hres hℓ hb hA ha hp hl hcp (Stage.le_trans hφ h₂) (hT.trans h₁)
  | hdone _ ih => intro _ hJ; obtain ⟨_, _, rfl, h₁, h₂⟩ := hJ.ex; exact .hdone (ih ⟨h₁, Stage.use_mono h₂ (Caps.Sub.refl _)⟩)
  | unw hℓ ha hφ => intro _ hJ; obtain ⟨_, _, rfl, _, h₂⟩ := hJ.ex; exact .unw hℓ ha (Stage.le_trans hφ h₂)
  | kont hl hC hT => intro _ hJ; obtain ⟨_, _, rfl, h₁, _⟩ := hJ.ex; exact .kont hl hC (hT.trans h₁)

end Flick
