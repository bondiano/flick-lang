import Formal.Equiv.TopTyped
import Formal.CanonForms
import Formal.SpineTyping
import Formal.SpineMatch

/-!
# Contextual equivalence: what typing says of eta

A pair of eta relates a λ to the head it expands (`Formal/Equiv/Sim.lean`). Untyped, a pattern or
an operation could tell the two apart: a constructor pattern matches a constructor but not its
expansion, a record pattern a record but not a λ. Typing keeps them apart from such places
(`Tm.EtaInv`): the head an expansion applies is a function (`Typ.etaOk`, from the canonical forms
of arrows), and a pattern meets a λ only where its type is a function's, where it binds or reads a
record (`PatLam`).
-/

namespace Flick.Equiv

variable {S : Sig}

theorem not_value_app_var {g : Tm} {j : Nat} : ¬ Value (.app g (.var j)) := by
  intro h
  cases h with
  | ctorApp _ _ he => cases he
  | constApp _ he => cases he

/-- **The head an expansion applies is a function**: a value applied has the form of one. -/
theorem fnShape_of_applied {Ψ Θ Γ g j J} (h : Typ S Ψ Θ Γ (.app g (.var j)) J) (hJ : ∃ T φ, J = .ex T φ)
    (hv : Value g) : g.FnShape := by
  obtain ⟨T, φ, rfl⟩ := hJ
  obtain ⟨a, ψ, t, C, hg, -⟩ := h.app_nonvalue g (.var j) T φ rfl rfl not_value_app_var
  rcases canonical_arrow hv hg with ⟨b, rfl⟩ | ⟨f, rfl⟩ | ⟨K, hK⟩ | ⟨c, rfl⟩ |
    ⟨c, w, rfl, -, hl, -⟩ | ⟨p, ℓ, rfl⟩
  · trivial
  · trivial
  · cases g <;> simp_all [Tm.head, Tm.FnShape]
    rintro rfl; simp [Tm.head] at hK
  · trivial
  · exact fun h => hl (by cases h; rfl)
  · trivial

theorem _root_.Flick.Tm.EtaOk.frame_swap {F : Frame} {x y : Tm} (h : (F.plug x).EtaOk)
    (hy : y.EtaOk) : (F.plug y).EtaOk := by
  cases F <;> simp only [Frame.plug, Tm.EtaOk] at h ⊢ <;> simp_all

theorem _root_.Flick.Tm.EtaOk.plug_swap : ∀ {E : List Frame} {x y : Tm}, (plug E x).EtaOk →
    y.EtaOk → (plug E y).EtaOk
  | [], _, _, _, hy => hy
  | F :: E, x, _, h, hy => Tm.EtaOk.plug_swap (E := E) (x := F.plug x) h
      ((Tm.EtaOk.plug_inner (E := E) h).frame_swap hy)

/-- The record of a typed dictionary is a spine of fields. -/
theorem _root_.Flick.Typ.dspine {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) : ∀ fs, J = .dfs fs → e.DSpine := by
  induction h with
  | dnil => intro _ _; trivial
  | dcons _ _ _ ih₂ => intro _ hJ; cases hJ; exact ih₂ _ rfl
  | _ => intro _ hJ; cases hJ

/-- **Typing keeps the expansions of a term**: each expands a function. -/
theorem _root_.Flick.Typ.etaOk {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) : e.EtaOk := by
  induction h with
  | lam hb _ _ ih =>
    refine ⟨fun g he hv => ?_, ih⟩
    subst he
    exact fnShape_of_applied hb ⟨_, _, rfl⟩ hv
  | hctl _ _ _ _ _ _ _ _ _ hk _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    subst hk
    exact ⟨ih₁, ih₂, ih₄, ih₃.plug_swap trivial⟩
  | hres _ _ _ ha _ _ _ _ _ ihb ihp =>
    subst ha
    exact ⟨ihp.plug_swap trivial, ihb⟩
  | hkarm _ _ _ _ _ hk _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    subst hk
    exact ⟨ih₁, ih₃, ih₂.plug_swap trivial⟩
  | drec _ _ hr _ _ ih => exact ⟨ih, hr.dspine _ rfl⟩
  | _ =>
    try simp only [Tm.EtaOk]
    all_goals first
      | trivial
      | assumption
      | exact ⟨‹_›, ‹_›⟩
      | exact ⟨‹_›, ‹_›, ‹_›⟩
      | exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

/-! ## Patterns read no λ as data -/

theorem patLam_wild {p : Pat} (h : p = .wild ∨ p = .var ∨ (∃ l, p = .lit l) ∨ p = .rany) (v : Tm) :
    PatLam p v := by
  rcases h with rfl | rfl | ⟨l, rfl⟩ | rfl <;> cases v <;> simp [PatLam]

theorem matchP_headName {K : Name} : ∀ {p : Pat}, p.headName = some K → ∀ {v : Tm} {δ : List Tm},
    matchP p v = some δ → v.head = .ctor K
  | .ctor K', h, v, δ, hm => by
    simp only [Pat.headName, Option.some.injEq] at h; subst h
    cases v <;> simp [matchP] at hm; simp [Tm.head, hm.1]
  | .app p q, h, v, δ, hm => by
    cases v with
    | app f e =>
      obtain ⟨δ₁, _, h₁, -⟩ := matchP_app.mp hm
      simp only [Tm.head]; exact matchP_headName (p := p) h h₁
    | _ => simp [matchP] at hm
  | .wild, h, _, _, _ | .var, h, _, _, _ | .lit _, h, _, _, _ | .rany, h, _, _, _
  | .rfield _ _ _, h, _, _, _ | .or _ _, h, _, _, _ => by simp [Pat.headName] at h

theorem value_app_fun_not_lam {f e : Tm} (hv : Value (.app f e)) : ∀ b, f ≠ .lam b := by
  rintro b rfl
  cases hv with
  | ctorApp _ hK _ => simp [Tm.head] at hK

/-- **A constructor spine reads no λ in a value it does not match**: its arguments are read once
its head matched. -/
theorem patLam_head_other {K : Name} : ∀ {p : Pat}, p.headName = some K → ∀ {v : Tm}, Value v →
    (∀ b, v ≠ .lam b) → v.head ≠ .ctor K → PatLam p v
  | .ctor K₀, _, v, _, hnl, _ => by
    cases v with
    | lam b => exact (hnl b rfl).elim
    | _ => simp [PatLam]
  | .app p q, hp, v, hv, hnl, hne => by
    cases v with
    | app f e =>
      simp only [Tm.head] at hne
      exact ⟨patLam_head_other (p := p) hp (app_value_parts hv).1 (value_app_fun_not_lam hv) hne,
        fun δ hm => (hne (matchP_headName (p := p) hp hm)).elim⟩
    | lam b => exact (hnl b rfl).elim
    | _ => simp [PatLam]
  | .wild, h, _, _, _, _ | .var, h, _, _, _, _ | .lit _, h, _, _, _, _ | .rany, h, _, _, _, _
  | .rfield _ _ _, h, _, _, _, _ | .or _ _, h, _, _, _, _ => by simp [Pat.headName] at h

theorem headName_spine (K : Name) : ∀ (qs : List Pat) (p : Pat), p.headName = some K →
    (qs.foldl .app p).headName = some K
  | [], _, h => h
  | _ :: qs, p, h => headName_spine K qs (.app p _) (by simpa [Pat.headName] using h)

/-- The head of a constructor pattern, by name, with its constructor and the final type of its
spine. -/
theorem _root_.Flick.PatTy.headName {fl p t Δ} (hp : PatTy S fl p t Δ) (hf : fl = false) :
    ∃ K k ts T us, p.headName = some K ∧ S.ctor K = some (k, ts, T) ∧ us.length = k ∧
      t.res = Ty.tcon T ((S.res K).map (Ty.substT (instT us))) := by
  induction hp with
  | head hK _ hk => exact ⟨_, _, _, _, _, rfl, hK, hk, Sig.ctorTyR_res _ _ _ _⟩
  | app _ _ ih _ =>
    obtain ⟨K, k, ts, T, us, hn, hK, hk, hr⟩ := ih rfl
    exact ⟨K, k, ts, T, us, by simpa [Pat.headName] using hn, hK, hk, hr⟩
  | _ => cases hf

/-- A value at an error type: no λ, and a pattern of an error without parameters reads it as the
error it is (`PatTy.err_match`). -/
theorem _root_.Flick.PatTy.patLam_err {Ψ Θ Γ p T Δ v ε} (hp : PatTy S false p (.adt T) Δ)
    (ih : ∀ {v t'}, Value v → Typ S Ψ Θ Γ v (.ex t' .pure) → (false = true → t' = .adt T) →
      (false = false → ((t'.kind ≠ 7 ∧ t'.kind ≠ 17) ∧ ResBelow S t' (.adt T)) ∧ ∀ b, v ≠ .lam b) →
      PatLam p v)
    (hvv : Value v) (hv : Typ S Ψ Θ Γ v (.ex (.errors ε) .pure)) : PatLam p v := by
  obtain ⟨T', U, hh, _, hU, hv', _⟩ := canonical_errors hvv hv
  obtain ⟨K', k', ts', T'', us, hn, hS', hk', hr⟩ := hp.headName rfl
  -- a lease has no constructor at its head
  rcases hh with ⟨K, k, ts, hK, hS⟩ | hl
  rotate_left
  · exact patLam_head_other hn hvv (by rintro b rfl; simp [Tm.head] at hl)
      fun h => by rw [hl] at h; cases h
  by_cases hKK : K = K'
  · subst hKK
    rw [hS] at hS'; cases hS'
    have hU7 : U.kind ≠ 7 ∧ U.kind ≠ 17 := by rw [Ty.kind_of_hd hU]; decide
    obtain ⟨_, _, ws, hr', hw⟩ := hv'.spine_res hvv hK hS rfl hU7 (Ty.not_all_of_hd hU)
    obtain ⟨hnil, rfl⟩ := Ty.tcon_eq_adt hr.symm
    have hrs : S.res K = [] := List.map_eq_nil_iff.mp hnil
    rw [hrs] at hw
    obtain rfl : ws = [] := Sig.Vary.nil hw
    refine ih hvv hv' (fun h => by cases h) (fun _ => ⟨⟨hU7, .inl (by rw [hr']; rfl)⟩, ?_⟩)
    rintro b rfl; simp [Tm.head] at hK
  · refine patLam_head_other hn hvv (by rintro b rfl; simp [Tm.head] at hK) fun h => hKK ?_
    rw [hK] at h; cases h; rfl

/-- **A typed pattern reads no λ as data**: a λ has the type of a function, at which a pattern
binds or reads a record, and the parts of a value a pattern reads have the types of its parts. -/
theorem _root_.Flick.PatTy.patLam {fl p t Δ} (hp : PatTy S fl p t Δ) :
    ∀ {Ψ Θ Γ v t'}, Value v → Typ S Ψ Θ Γ v (.ex t' .pure) → (fl = true → t' = t) →
      (fl = false → ((t'.kind ≠ 7 ∧ t'.kind ≠ 17) ∧ ResBelow S t' t) ∧ ∀ b, v ≠ .lam b) →
      PatLam p v := by
  induction hp with
  | conv _ he ih =>
    intro Ψ Θ Γ v t' hvv hv ht _
    obtain rfl := ht rfl
    exact ih hvv (hv.conv he.symm) (fun _ => rfl) (fun h => by cases h)
  | wild => intros; exact patLam_wild (.inl rfl) _
  | var => intros; exact patLam_wild (.inr (.inl rfl)) _
  | lit => intros; exact patLam_wild (.inr (.inr (.inl ⟨_, rfl⟩))) _
  | rany => intros; exact patLam_wild (.inr (.inr (.inr rfl))) _
  | head =>
    intro Ψ Θ Γ v t' _ _ _ hk
    obtain ⟨-, hnl⟩ := hk rfl
    cases v with
    | lam b => exact (hnl b rfl).elim
    | _ => simp [PatLam]
  | app hp' _ ih₁ ih₂ =>
    intro Ψ Θ Γ v t' hvv hv _ hk
    obtain ⟨⟨hk7, hres⟩, hnl⟩ := hk rfl
    cases v with
    | lam b => exact (hnl b rfl).elim
    | app f e =>
      obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hp'.spine rfl
      simp only [Ty.res] at hr
      obtain ⟨ws, hw1, hww⟩ := hres.tcon hr
      obtain ⟨_, _, _, _, hf, he, _, hT⟩ :=
        hv.app_type _ _ _ _ rfl rfl (Ty.not_all_of_res_tcon hw1) hk7
      have hvf := app_value_parts hvv
      obtain ⟨ws₀, hres', hw0⟩ := hT.res_tcon' hw1
      have hfl : ∀ b, f ≠ .lam b := by
        intro b hb; subst hb
        cases hvv with
        | ctorApp _ hK _ => simp [Tm.head] at hK
      refine ⟨ih₁ hvf.1 hf (fun h => by cases h)
        (fun _ => ⟨⟨by simp [Ty.kind], .inr ⟨_, _, _, hr, hres', hw0.trans hww⟩⟩, hfl⟩),
        fun δ₁ h1 => ?_⟩
      obtain ⟨⟨Z, hZ, hs⟩, -⟩ := hp'.typ_match hvf.1 hf h1 (fun h => by cases h)
        (fun _ => ⟨by simp [Ty.kind], .inr ⟨_, _, _, hr, hres', hw0.trans hww⟩⟩)
      obtain ⟨_, _, _, _, h, la, Z', lt, hs'⟩ := hs.arrow_step hZ
      cases h
      exact ih₂ hvf.2 (he.sub ⟨la, Stage.le_refl _⟩) (fun _ => rfl)
        (fun h => by cases h)
    | _ => simp [PatLam]
  | adt _ hU ih =>
    intro Ψ Θ Γ v t' hvv hv ht _
    obtain rfl := ht rfl
    have hnl : ∀ b, v ≠ .lam b := by
      rintro b rfl
      have := hv.vkind hvv rfl (Ty.not_all_of_hd hU) (by rw [Ty.kind_of_hd hU]; decide)
      rw [Ty.kind_of_hd hU] at this
      simp [VKind, Tm.head] at this
    exact ih hvv hv (fun h => by cases h)
      (fun _ => ⟨⟨by rw [Ty.kind_of_hd hU]; decide, .inl rfl⟩, hnl⟩)
  | rfield hR _ _ ih₁ ih₂ =>
    intro Ψ Θ Γ v t' hvv hv ht _
    obtain rfl := ht rfl
    exact ⟨fun x hx => ⟨hvv.field hv hx hR, ih₁ (hvv.field hv hx hR) (field_typ hv hx hR) (fun _ => rfl)
      (fun h => by cases h)⟩, ih₂ hvv hv (fun _ => rfl) (fun h => by cases h)⟩
  | or _ _ ih₁ ih₂ =>
    intro Ψ Θ Γ v t' hvv hv ht hk
    exact ⟨ih₁ hvv hv ht hk, ih₂ hvv hv ht hk⟩
  | err hp' _ ih =>
    intro Ψ Θ Γ v t' hvv hv ht _
    obtain rfl := ht rfl
    exact hp'.patLam_err ih hvv hv

/-- A pattern of a `try` arm reads no λ as data. -/
theorem _root_.Flick.HPat.patLam {Ψ Θ Γ ε₀ p θ Δ v} (hp : HPat S ε₀ p θ Δ) (hvv : Value v)
    (hv : Typ S Ψ Θ Γ v (.ex (.errors ε₀) .pure)) : PatLam p v := by
  cases hp with
  | wild => exact patLam_wild (.inl rfl) _
  | var => exact patLam_wild (.inr (.inl rfl)) _
  | ctor hp' => exact hp'.patLam_err (fun hvv hv ht hk => hp'.patLam hvv hv ht hk) hvv hv

/-- **A constructor spine at the instance of its value reads no λ as data** (and matches as
`Typ.spine_match` says). -/
theorem _root_.Flick.Typ.spine_patLam {Ψ Θ Γ v J} (h : Typ S Ψ Θ Γ v J) :
    Value v → ∀ {K k ts T X}, v.head = .ctor K → S.ctor K = some (k, ts, T) →
      J = .ex X .pure → X.kind ≠ 7 ∧ X.kind ≠ 17 → ¬ X.isAll →
      ∃ us, us.length = k ∧
        (∃ ws, X.res = Ty.tcon T ws ∧ S.Vary T ((S.res K).map (Ty.substT (instT us))) ws) ∧
        ∀ {us' p Z Δ}, S.Vary T us us' → SpTy S K us' p Z Δ →
          PatLam p v ∧ ∀ {δ}, matchP p v = some δ →
            (∃ Z', LeLive S Z' X ∧ SpW S Z' Z) ∧ Inst S Ψ Θ Γ δ Δ := by
  induction h with
  | conv _ he ih =>
    intro hv K k ts T X hK hS hJ hk hA; cases hJ
    obtain ⟨us, hl, ⟨ws, hr, hw⟩, hus⟩ := ih hv hK hS rfl
      (by rw [he.kind]; exact hk) (by rw [he.isAll]; exact hA)
    obtain ⟨vs, hv, hev⟩ := he.res_tcon hr
    refine ⟨us, hl, ⟨vs, hv, hw.trans (.of_equiv hev)⟩, fun hwu hp => ⟨(hus hwu hp).1, fun hm => ?_⟩⟩
    obtain ⟨⟨Z, hZ, hs⟩, hδ⟩ := (hus hwu hp).2 hm
    exact ⟨⟨Z, hZ.trans (.equiv he), hs⟩, hδ⟩
  | ctor hK hk _ hT =>
    intro _ _ _ _ _ _ hK' hS hJ _ _
    cases hJ; simp only [Tm.head] at hK'; cases hK'
    rw [hK] at hS; cases hS
    refine ⟨_, hk, LeLive.res_tcon hT (Sig.ctorTyR_res _ _ _ _), fun hw hp => ⟨?_, fun hm => ?_⟩⟩
    · cases hp <;> simp [PatLam]
    · cases hp with
      | head hK'' =>
        rw [hK] at hK''; cases hK''
        simp [matchP] at hm; subst hm
        exact ⟨⟨_, hT, SpW.ctor hK hk hw⟩, .nil⟩
      | app => simp [matchP] at hm
  | app _ he _ hT ih₁ _ =>
    intro hv _ _ _ _ _ hK hS hJ _ _
    cases hJ
    cases hv with
    | ctorApp hvf _ hve =>
      simp only [Tm.head] at hK
      obtain ⟨us, hl, ⟨ws, hr, hw⟩, hus⟩ :=
        ih₁ hvf hK hS rfl (by simp [Ty.kind]) (by simp [Ty.isAll])
      simp only [Ty.res] at hr
      obtain ⟨ws', hr', hw'⟩ := hT.res_tcon hr
      refine ⟨us, hl, ⟨ws', hr', hw.trans hw'⟩, fun hwu hp => ?_⟩
      cases hp with
      | head => exact ⟨by simp [PatLam], fun hm => by simp [matchP] at hm⟩
      | app hp' hq =>
        refine ⟨⟨(hus hwu hp').1, fun δ₁ h1 => ?_⟩, fun hm => ?_⟩
        · obtain ⟨⟨Z, hZ, hs⟩, -⟩ := (hus hwu hp').2 h1
          obtain ⟨_, _, _, _, h, la, Z', lt, hs'⟩ := hs.arrow_step hZ
          cases h
          exact hq.patLam hve (he.sub ⟨la, Stage.le_refl _⟩) (fun _ => rfl)
            (fun h => by cases h)
        · obtain ⟨δ₁, δ₂, h1, h2, rfl⟩ := matchP_app.mp hm
          obtain ⟨⟨Z, hZ, hs⟩, i₁⟩ := (hus hwu hp').2 h1
          obtain ⟨_, _, _, _, h, la, Z', lt, hs'⟩ := hs.arrow_step hZ
          cases h
          exact ⟨⟨Z', lt.trans hT, hs'⟩, i₁.append (hq.inst hve
            (he.sub ⟨la, Stage.le_refl _⟩) h2)⟩
    | constApp => simp [Tm.head] at hK
  | errVal => intro _ _ _ _ _ _ _ _ hJ hk; cases hJ; simp [Ty.kind] at hk
  | funcRef => intro _ _ _ _ _ _ _ _ hJ hk; cases hJ; simp [Ty.kind] at hk
  | allI => intro _ _ _ _ _ _ _ _ hJ _ hA; cases hJ; exact (hA trivial).elim
  | _ => intro hv _ _ _ _ _ hK; cases hv <;> simp [Tm.head] at hK

theorem not_lam_of_kind3 {Ψ Θ Γ v X} (hvv : Value v) (hv : Typ S Ψ Θ Γ v (.ex X .pure))
    {T : Name} (hU : X.hd = .adt T) : ∀ b, v ≠ .lam b := by
  rintro b rfl
  have := hv.vkind hvv rfl (Ty.not_all_of_hd hU) (by rw [Ty.kind_of_hd hU]; decide)
  rw [Ty.kind_of_hd hU] at this
  simp [VKind, Tm.head] at this

/-- An arm on a constructor of a GADT reads no λ of the value it is on as data. -/
theorem aref_patLam {Ψ Θ v t φ K k ts T₀ qs b} {Δ : (Atom → Ty) → List Ty}
    (hv : Value v) (h₁ : Typ S Ψ Θ [] v (.ex t φ)) (hK : S.ctor K = some (k, ts, T₀))
    (hU : t.hd = .adt T₀) (hn : b.NoIns)
    (hpA : ∀ θ, Fits θ b → Ty.Equiv ((Ty.tcon T₀ (S.res K)).substT θ) ((t.up k).substT θ) →
      PatsTy S qs (ts.map (Ty.substT θ)) (Δ θ)) : PatLam (Pat.spine K qs) v := by
  have hU7 : t.kind ≠ 7 ∧ t.kind ≠ 17 := by rw [Ty.kind_of_hd hU]; decide
  by_cases hKv : v.head = .ctor K
  · obtain ⟨us₀, hk₀, ⟨ws, hr, hw⟩, hus⟩ :=
      (h₁.valueAny hv .pure).spine_patLam hv hKv hK rfl hU7 (Ty.not_all_of_hd hU)
    rw [Ty.res_of_hd hU] at hr
    obtain ⟨us, hk, hmap, hwu⟩ := Sig.Vary.lift hK hk₀ hw
    have hF : Fits (instT us) b := ⟨fun _ _ => rfl, fun h => (hn h).elim,
      fun h => (hn h).elim, fun h => (hn h).elim⟩
    have hsp := (hpA (instT us) hF (by
      rw [Ty.up_substT t _ us hk, Ty.tcon_substT, hr]
      exact hmap.tcon _)).spTy (us := us) (.head hK)
    exact (hus hwu hsp).1
  · exact patLam_head_other (headName_spine K _ (.ctor K) rfl) hv
      (not_lam_of_kind3 hv (h₁.valueAny hv .pure) hU) hKv

/-- The pattern of the first arm of a typed `match` or `try` on a value reads no λ as data. -/
private theorem match_head_patLam {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    ∀ {v p b rest t φ}, Γ = [] → J = .ex t φ → Value v →
      (e = .match_ v (.acons p b rest) ∨
       (∃ g, e = .match_ v (.aguard p g b rest)) ∨
       e = .handle v (.acons p b rest) ∨
       (∃ g, e = .handle v (.aguard p g b rest))) →
      PatLam p v := by
  induction h with
  | conv _ _ ih =>
    intro v p b rest t φ hΓ hJ hv he
    cases hJ; exact ih hΓ rfl hv he
  | errVal _ _ _ ih =>
    intro v p b rest t φ hΓ hJ hv he
    cases hJ; exact ih hΓ rfl hv he
  | funcRef _ _ ih =>
    intro v p b rest t φ hΓ hJ hv he
    cases hJ; exact ih hΓ rfl hv he
  | allI hv' =>
    intro _ _ _ _ _ _ _ _ _ he
    rcases he with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> cases hv'
  | @match_ _ _ _ _ ts₀ _ _ _ h₁ hA _ =>
    intro v p b rest t φ hΓ hJ hv he
    cases hΓ; cases hJ
    rcases he with he | ⟨g, he⟩ | he | ⟨g, he⟩
    · cases he
      cases hA with
      | acons hp _ _ => exact hp.patLam hv (h₁.valueAny hv _) (fun _ => rfl) (fun h => by cases h)
      | aref hK hU hn _ _ hpA _ _ => exact aref_patLam hv h₁ hK hU hn hpA
    · cases he
      cases hA with
      | aguard hp _ _ _ => exact hp.patLam hv (h₁.valueAny hv _) (fun _ => rfl) (fun h => by cases h)
    · cases he
    · cases he
  | handle _ hvU hU hE hA _ _ _ =>
    intro v p b rest t φ hΓ hJ hv he
    cases hΓ; cases hJ
    have hv' := Typ.errVal hvU hU hE
    rcases he with he | ⟨g, he⟩ | he | ⟨g, he⟩
    · cases he
    · cases he
    · cases he
      cases hA with
      | hcons hp _ _ _ => exact hp.patLam hv hv'
    · cases he
      cases hA with
      | hguard hp _ _ _ _ => exact hp.patLam hv hv'
  | _ =>
    intro _ _ _ _ _ _ _ _ _ he
    rcases he with he | ⟨_, he⟩ | he | ⟨_, he⟩ <;> cases he

/-- A `try` typed is on a value. -/
private theorem handle_head_value {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    ∀ {v al}, e = .handle v al → Value v := by
  induction h with
  | conv _ _ ih | errVal _ _ _ ih | funcRef _ _ ih => exact ih
  | handle hv => intro _ _ he; cases he; exact hv
  | allI hv => intro _ _ he; cases he; cases hv
  | _ => intro _ _ he; cases he

/-- **Typing keeps a term's invariant of eta**: its expansions expand functions, the patterns of
its redexes read no λ as data, and its `try` frames are on values. -/
theorem _root_.Flick.Typ.etaInv {Ψ Θ e t φ} (h : Typ S Ψ Θ [] e (.ex t φ)) : e.EtaInv := by
  refine ⟨h.etaOk, fun E v p b rest hE hv he => ?_, fun E v al hE he => ?_⟩
  · rcases he with rfl | ⟨g, rfl⟩ | rfl | ⟨g, rfl⟩
    · obtain ⟨_, _, _, _, hr, -⟩ := ctx_typing E hE (by intro h; cases h) h
      exact match_head_patLam hr rfl rfl hv (.inl rfl)
    · obtain ⟨_, _, _, _, hr, -⟩ := ctx_typing E hE (by intro h; cases h) h
      exact match_head_patLam hr rfl rfl hv (.inr (.inl ⟨g, rfl⟩))
    · obtain ⟨_, _, _, _, hr, -⟩ := ctx_typing E hE (by intro h; cases h) h
      exact match_head_patLam hr rfl rfl hv (.inr (.inr (.inl rfl)))
    · obtain ⟨_, _, _, _, hr, -⟩ := ctx_typing E hE (by intro h; cases h) h
      exact match_head_patLam hr rfl rfl hv (.inr (.inr (.inr ⟨g, rfl⟩)))
  · subst he
    obtain ⟨_, _, _, _, hr, -⟩ := ctx_typing E hE (by intro h; cases h) h
    exact handle_head_value hr rfl

end Flick.Equiv
