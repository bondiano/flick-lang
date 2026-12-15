import Formal.Equiv.ListFuse.JoinPat

namespace Flick.Equiv

section PureJoin

open Flick.Elab

theorem not_pstep_value {root : Roots} {v e' : Tm} (hv : Value v) (h : PStep root v e') : False :=
  PStep.not_value h hv

theorem psteps_of_value {root : Roots} {v e : Tm} (hv : Value v) (h : PSteps root v e) : v = e := by
  cases h with
  | refl => rfl
  | step hs _ => exact (not_pstep_value hv hs).elim

theorem pstep_empty_mono {root : Roots} {a b : Tm} (h : PStep emptyRoots a b) : PStep root a b := by
  cases h with
  | head hE hh => exact .head hE hh
  | glob hE hg => simp [emptyRoots] at hg

theorem psteps_empty_mono {root : Roots} {a b : Tm} (h : PSteps emptyRoots a b) : PSteps root a b := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .step (pstep_empty_mono hs) ih

theorem plug_ne_anil : ∀ E x, E ≠ [] → plug E x ≠ .anil
  | [], _, h => (h rfl).elim
  | F :: E, x, _ => by
    by_cases hE : E = []
    · subst hE; cases F <;> simp [plug, Frame.plug]
    · exact plug_ne_anil E (F.plug x) hE

theorem plug_ne_acons : ∀ E x p b rest, E ≠ [] → plug E x ≠ .acons p b rest
  | [], _, _, _, _, h => (h rfl).elim
  | F :: E, x, p, b, rest, _ => by
    by_cases hE : E = []
    · subst hE; cases F <;> simp [plug, Frame.plug]
    · exact plug_ne_acons E (F.plug x) p b rest hE

theorem plug_ne_aguard : ∀ E x p g b rest, E ≠ [] → plug E x ≠ .aguard p g b rest
  | [], _, _, _, _, _, h => (h rfl).elim
  | F :: E, x, p, g, b, rest, _ => by
    by_cases hE : E = []
    · subst hE; cases F <;> simp [plug, Frame.plug]
    · exact plug_ne_aguard E (F.plug x) p g b rest hE

theorem plug_ne_hole : ∀ E x p, E ≠ [] → plug E x ≠ .hole p
  | [], _, _, h => (h rfl).elim
  | F :: E, x, p, _ => by
    by_cases hE : E = []
    · subst hE; cases F <;> simp [plug, Frame.plug]
    · exact plug_ne_hole E (F.plug x) p hE

theorem pstep_plug_decomp {root : Roots} {t e' : Tm} (h : PStep root t e') :
    ∃ E r, t = plug E r ∧ ((∃ r', PHead r r') ∨ ∃ g v, r = .glob g ∧ root.glob g = some v) := by
  cases h with
  | head _ hh => exact ⟨_, _, rfl, .inl ⟨_, hh⟩⟩
  | glob _ hg => exact ⟨_, _, rfl, .inr ⟨_, _, rfl, hg⟩⟩

theorem not_pstep_anil {root : Roots} {e' : Tm} (h : PStep root .anil e') : False := by
  obtain ⟨E, r, he, hh⟩ := pstep_plug_decomp h
  cases E with
  | nil => simp [plug] at he; subst he; rcases hh with ⟨_, hh⟩ | ⟨_, _, he', _⟩ <;> first | cases hh | cases he'
  | cons F tail => exact plug_ne_anil (F :: tail) _ (by simp) he.symm

theorem not_pstep_acons {root : Roots} {p : Pat} {b rest e' : Tm}
    (h : PStep root (.acons p b rest) e') : False := by
  obtain ⟨E, r, he, hh⟩ := pstep_plug_decomp h
  cases E with
  | nil => simp [plug] at he; subst he; rcases hh with ⟨_, hh⟩ | ⟨_, _, he', _⟩ <;> first | cases hh | cases he'
  | cons F tail => exact plug_ne_acons (F :: tail) _ p b rest (by simp) he.symm

theorem not_pstep_aguard {root : Roots} {p : Pat} {g b rest e' : Tm}
    (h : PStep root (.aguard p g b rest) e') : False := by
  obtain ⟨E, r, he, hh⟩ := pstep_plug_decomp h
  cases E with
  | nil => simp [plug] at he; subst he; rcases hh with ⟨_, hh⟩ | ⟨_, _, he', _⟩ <;> first | cases hh | cases he'
  | cons F tail => exact plug_ne_aguard (F :: tail) _ p g b rest (by simp) he.symm

theorem not_pstep_hole {root : Roots} {p : Nat} {e' : Tm}
    (h : PStep root (.hole p) e') : False := by
  obtain ⟨E, r, he, hh⟩ := pstep_plug_decomp h
  cases E with
  | nil => simp [plug] at he; subst he; rcases hh with ⟨_, hh⟩ | ⟨_, _, he', _⟩ <;> first | cases hh | cases he'
  | cons F tail => exact plug_ne_hole (F :: tail) _ p (by simp) he.symm

theorem JoinTm.to_value {v v₁ v₂ : Tm} (h : JoinTm v v₁ v₂) (hv₂ : Value v₂)
    (hnb₂ : ¬ v₂.HasBadDrecOuter) :
    ∃ v₁', PSteps emptyRoots v₁ v₁' ∧ Value v₁' ∧ JoinTm v v₁' v₂ := by
  cases h with
  | pair _ _ _ hpa hpb =>
    have hveq : v₂ = v := psteps_of_value hv₂ hpb
    subst hveq
    exact ⟨v₂, hpa, hv₂, .refl _ v₂ hnb₂⟩
  | lam _ => exact ⟨_, .refl, .lam, .lam ‹_›⟩
  | fix _ => exact ⟨_, .refl, .fix, .fix ‹_›⟩
  | lit => exact ⟨_, .refl, .lit, .lit⟩
  | loc => exact ⟨_, .refl, .loc, .loc⟩
  | const => exact ⟨_, .refl, .const, .const⟩
  | ctor => exact ⟨_, .refl, .ctor, .ctor⟩
  | rnil => exact ⟨_, .refl, .rnil, .rnil⟩
  | cap => exact ⟨_, .refl, .cap, .cap⟩
  | own => exact ⟨_, .refl, .own, .own⟩
  | drec hd => exact ⟨_, .refl, .drec, .drec hd⟩
  | task ht => exact ⟨_, .refl, .task, .task ht⟩
  | kont => exact ⟨_, .refl, .kont, .kont⟩
  | app hf ha =>
    simp only [Tm.HasBadDrecOuter, not_or] at hnb₂
    cases hv₂ with
    | ctorApp hf' hK ha' =>
      obtain ⟨f₁', hpf, hvf₁', hf''⟩ := hf.to_value hf' hnb₂.1
      obtain ⟨a₁', hpa, hva₁', ha''⟩ := ha.to_value ha' hnb₂.2
      exact ⟨.app f₁' a₁', (PSteps.appL hpf).trans (PSteps.appR hvf₁' hpa),
        .ctorApp hvf₁' (hf''.head_ctor_left hvf₁' hK) hva₁', .app hf'' ha''⟩
    | constApp hc ha' =>
      obtain ⟨f₁', hpf, hvf₁', hf''⟩ := hf.to_value .const hnb₂.1
      obtain ⟨a₁', hpa, hva₁', ha''⟩ := ha.to_value ha' hnb₂.2
      have hv_app : Value (f₁'.app a₁') := by
        cases hf'' with
        | const => exact .constApp hc hva₁'
        | pair _ _ hna _ _ => exact (hna hvf₁').elim
      exact ⟨.app f₁' a₁', (PSteps.appL hpf).trans (PSteps.appR hvf₁' hpa), hv_app, .app hf'' ha''⟩
  | rcons he hr =>
    simp only [Tm.HasBadDrecOuter, not_or] at hnb₂
    cases hv₂ with
    | rcons hve₂ hvr₂ =>
      obtain ⟨e₁', hpe, hve₁', he'⟩ := he.to_value hve₂ hnb₂.1
      obtain ⟨r₁', hpr, hvr₁', hr'⟩ := hr.to_value hvr₂ hnb₂.2
      exact ⟨.rcons _ e₁' r₁',
        (PSteps.plug hpe (E := [Frame.rconsL _ _]) (OkE.cons' OkE.nil trivial)).trans
          (PSteps.plug hpr (E := [Frame.rconsR _ _]) (OkE.cons' OkE.nil hve₁')),
        .rcons hve₁' hvr₁', .rcons he' hr'⟩
  | _ => cases hv₂

theorem JoinTm.norm_anil {v al₂ : Tm} (hv : Value v) (h : JoinTm v .anil al₂) :
    al₂ = .anil := by
  match h with
  | .pair _ _ _ hpa _ =>
    cases hpa with
    | refl => cases hv
    | step hs _ => exact (not_pstep_anil hs).elim
  | .anil => rfl

theorem JoinTm.norm_acons {v : Tm} {p : Pat} {b₁ rest₁ al₂ : Tm}
    (hv : Value v) (h : JoinTm v (.acons p b₁ rest₁) al₂) :
    ∃ b₂ rest₂, al₂ = .acons p b₂ rest₂ ∧
      ((JoinTm v b₁ b₂ ∧ JoinTm v rest₁ rest₂) ∨
       (b₁.HasBadDrecOuter ∧ JoinTm v rest₁ rest₂)) := by
  match h with
  | .pair _ _ _ hpa _ =>
    cases hpa with
    | refl => cases hv
    | step hs _ => exact (not_pstep_acons hs).elim
  | .acons hb hr => exact ⟨_, _, rfl, .inl ⟨hb, hr⟩⟩
  | .aconsD hbd hr => exact ⟨_, _, rfl, .inr ⟨hbd, hr⟩⟩

theorem JoinTm.norm_aguard {v : Tm} {p : Pat} {g₁ b₁ rest₁ al₂ : Tm}
    (hv : Value v) (h : JoinTm v (.aguard p g₁ b₁ rest₁) al₂) :
    ∃ g₂ b₂ rest₂, al₂ = .aguard p g₂ b₂ rest₂ ∧
      JoinTm v g₁ g₂ ∧ JoinTm v b₁ b₂ ∧ JoinTm v rest₁ rest₂ := by
  match h with
  | .pair _ _ _ hpa _ =>
    cases hpa with
    | refl => cases hv
    | step hs _ => exact (not_pstep_aguard hs).elim
  | .aguard hg hb hr => exact ⟨_, _, _, rfl, hg, hb, hr⟩

theorem JoinTm.norm_hole {v : Tm} {p : Nat} {t₂ : Tm} (hv : Value v)
    (h : JoinTm v (.hole p) t₂) : t₂ = .hole p := by
  match h with
  | .pair _ _ _ hpa _ =>
    cases hpa with
    | refl => cases hv
    | step hs _ => exact (not_pstep_hole hs).elim
  | .hole => rfl

def AllAlts : Tm → Prop
  | .anil => True
  | .acons _ _ r => AllAlts r
  | .aguard _ _ _ r => AllAlts r
  | _ => False

theorem harms_allAlts {Ψ Θ Γ al E us t φ s} (h : Typ S Ψ Θ Γ al (.harms E us t φ s)) :
    AllAlts al := by
  generalize hJ : J.harms E us t φ s = J₀ at h
  induction h with
  | hanil => cases hJ; exact trivial
  | hatail => cases hJ; rename_i ih; exact ih rfl
  | haabort => cases hJ; rename_i ih; exact ih rfl
  | hactl => cases hJ; rename_i ih; exact ih rfl
  | _ => cases hJ

theorem alts_allAlts {Ψ Θ Γ al a t φ} (h : Typ S Ψ Θ Γ al (.alts a t φ)) :
    AllAlts al := by
  generalize hJ : J.alts a t φ = J₀ at h
  induction h with
  | anil => cases hJ; exact trivial
  | acons => cases hJ; rename_i ih; exact ih rfl
  | aref => cases hJ; rename_i ih; exact ih rfl
  | aguard => cases hJ; rename_i ih; exact ih rfl
  | _ => cases hJ

theorem JoinTm.armOf_none {v al₁ al₂ : Tm} (hv : Value v) (h : JoinTm v al₁ al₂)
    (ha : AllAlts al₁) (o : Name) (hn : al₁.armOf o = none) : al₂.armOf o = none := by
  match al₁ with
  | .anil => rw [h.norm_anil hv]; exact hn
  | .acons p b₁ rest₁ =>
    obtain ⟨b₂, rest₂, rfl, hcase⟩ := h.norm_acons hv
    simp only [Tm.armOf] at hn ⊢
    split at hn
    · cases hn
    · next hne =>
      simp only [hne, ↓reduceIte]
      exact (match hcase with
        | .inl ⟨_, hr⟩ => hr
        | .inr ⟨_, hr⟩ => hr).armOf_none hv ha o hn
  | .aguard _ _ _ _ =>
    obtain ⟨g₂, b₂, rest₂, rfl, _, _, _⟩ := h.norm_aguard hv
    simp [Tm.armOf]
  | .var _ | .lam _ | .app _ _ | .let_ _ _ | .letrec _ _ | .fix _ | .lit _ | .loc _ | .const _
  | .ctor _ | .rnil | .rcons _ _ _ | .proj _ _ | .update _ _ _ | .match_ _ _
  | .todo | .task _ | .await _ | .raise _ | .try_ _ _ | .handle _ _ | .scope _ | .inside _ _
  | .cap _ | .own _ | .drec _ _ | .glob _ | .hdl _ _ _ _ | .hwith _ _ _ _ _ _
  | .hctl _ _ _ _ _ _ _ _ _ | .hres _ _ _ _ | .hdone _ _ | .hkeep _ _ _ _ _ | .hkarm _ _ _ _ _ _
  | .unw _ _ _ | .kont _ _ | .hole _ | .lazy _ | .force _ | .settle _ _ =>
    cases ha

def ArmsGood : Tm → Prop
  | .anil => True
  | .acons _ b r => ¬ b.HasBadDrecOuter ∧ ArmsGood r
  | .aguard _ _ _ r => ArmsGood r
  | _ => False

theorem harms_armsGood {Ψ Θ Γ al E us t φ s} (h : Typ S Ψ Θ Γ al (.harms E us t φ s)) :
    ArmsGood al := by
  generalize hJ : J.harms E us t φ s = J₀ at h
  induction h with
  | hanil => cases hJ; exact trivial
  | hatail =>
    cases hJ
    rename_i ih
    exact ⟨typ_noBadDrecOuter ‹Typ _ _ _ _ _ (.ex _ _)›, ih rfl⟩
  | haabort =>
    cases hJ
    rename_i ih
    exact ⟨typ_noBadDrecOuter ‹Typ _ _ _ _ _ (.ex _ _)›, ih rfl⟩
  | hactl =>
    cases hJ
    rename_i ih
    exact ⟨typ_noBadDrecOuter ‹Typ _ _ _ _ _ (.ex _ _)›, ih rfl⟩
  | _ => cases hJ

theorem JoinTm.armOf_some {v al₁ al₂ : Tm} (hv : Value v) (h : JoinTm v al₁ al₂)
    (hg : ArmsGood al₁) {o : Name} {b₁ : Tm} (hs : al₁.armOf o = some b₁) :
    ∃ b₂, al₂.armOf o = some b₂ ∧ JoinTm v b₁ b₂ := by
  match al₁ with
  | .anil => simp [Tm.armOf] at hs
  | .acons p b rest =>
    obtain ⟨b₂, rest₂, rfl, hcase⟩ := h.norm_acons hv
    simp only [Tm.armOf] at hs ⊢
    split at hs
    · next heq =>
      cases hs
      simp only [heq, ↓reduceIte]
      rcases hcase with ⟨hb, _⟩ | ⟨hbd, _⟩
      · exact ⟨b₂, rfl, hb⟩
      · exact (hg.1 hbd).elim
    · next hne =>
      simp only [hne, ↓reduceIte]
      exact (match hcase with
        | .inl ⟨_, hr⟩ => hr
        | .inr ⟨_, hr⟩ => hr).armOf_some hv hg.2 hs
  | .aguard _ _ _ _ => simp [Tm.armOf] at hs
  | .var _ | .lam _ | .app _ _ | .let_ _ _ | .letrec _ _ | .fix _ | .lit _ | .loc _ | .const _
  | .ctor _ | .rnil | .rcons _ _ _ | .proj _ _ | .update _ _ _ | .match_ _ _
  | .todo | .task _ | .await _ | .raise _ | .try_ _ _ | .handle _ _ | .scope _ | .inside _ _
  | .cap _ | .own _ | .drec _ _ | .glob _ | .hdl _ _ _ _ | .hwith _ _ _ _ _ _
  | .hctl _ _ _ _ _ _ _ _ _ | .hres _ _ _ _ | .hdone _ _ | .hkeep _ _ _ _ _ | .hkarm _ _ _ _ _ _
  | .unw _ _ _ | .kont _ _ | .hole _ | .lazy _ | .force _ | .settle _ _ =>
    cases hg

theorem not_pstep_raise_val {root : Roots} {w e' : Tm} (hw : Value w)
    (h : PStep root (.raise w) e') : False := by
  obtain ⟨E, r, _, hE, hr, hq, -, hs⟩ := h.inv
  obtain ⟨_, hr'⟩ := decomp_eq hr (Flick.Elab.raise_redex hw) hE OkE.nil hq.symm
  rw [hr'] at hs
  rcases hs with hh | ⟨_, he, _⟩
  · cases hh
  · cases he

theorem not_pstep_unw {root : Roots} {p ℓ : Nat} {a e' : Tm}
    (h : PStep root (.unw p ℓ a) e') : False := by
  obtain ⟨E, r, _, hE, hr, hq, -, hs⟩ := h.inv
  obtain ⟨_, hr'⟩ := decomp_eq hr (Flick.Elab.unw_redex p ℓ a) hE OkE.nil hq.symm
  rw [hr'] at hs
  rcases hs with hh | ⟨_, he, _⟩
  · cases hh
  · cases he

theorem JoinTm.final {v w₁ w₂ : Tm} (hv : Value v) (hf : Final w₁) (h : JoinTm v w₁ w₂) :
    Final w₂ := by
  rcases hf with hv₁ | ⟨u₁, hvu₁, rfl⟩ | ⟨p, ℓ, a₁, rfl⟩
  · exact .inl (h.val hv₁)
  · cases h with
    | pair _ _ _ hpa _ =>
      cases hpa with
      | refl => cases hv
      | step hs _ => exact (not_pstep_raise_val hvu₁ hs).elim
    | raise hu => exact .inr (.inl ⟨_, hu.val hvu₁, rfl⟩)
  · cases h with
    | pair _ _ _ hpa _ =>
      cases hpa with
      | refl => cases hv
      | step hs _ => exact (not_pstep_unw hs).elim
    | unw ha => exact .inr (.inr ⟨_, _, _, rfl⟩)

end PureJoin

end Flick.Equiv
