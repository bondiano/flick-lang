import Formal.SpineMatch
import Formal.Equiv.DStep

/-!
# Contextual equivalence: matches and the contexts of a step

A context puts `e₁` or `e₂` in the holes of one program (`Ctx`). When `e₁` is no value, a value
keeps every match under the replacement: a hole of a value stands where patterns do not read, under
a λ or in the fields of a dictionary record. That patterns read no dictionary record follows from
typing only: `PatTy.match_ctx` for the patterns of ordinary arms and `Typ.spine_match_ctx` for the
arms on constructors of a GADT, whose patterns are typed at the instance of the value.
-/

namespace Flick.Equiv

variable {S : Sig} {e₁ e₂ : Tm}

theorem Ctx.head {v v' : Tm} (h : Ctx e₁ e₂ v v') (h₁ : ¬ Value e₁) :
    Value v → ∀ {K}, v.head = .ctor K → v'.head = .ctor K := by
  induction h with
  | hole => exact fun hv => (h₁ hv).elim
  | app _ _ ih _ => exact fun hv _ hK => ih (app_value_parts hv).1 hK
  | ctor => exact fun _ _ hK => hK
  | _ => intro _ _ hK; simp [Tm.head] at hK

/-- A value with holes that are no values stays a value whatever fills them. -/
theorem Ctx.value {v v' : Tm} (h : Ctx e₁ e₂ v v') (h₁ : ¬ Value e₁) : Value v → Value v' := by
  induction h with
  | hole => exact fun hv => (h₁ hv).elim
  | lam => exact fun _ => .lam
  | fix => exact fun _ => .fix
  | task => exact fun _ => .task
  | drec => exact fun _ => .drec
  | rcons _ _ ih₁ ih₂ => intro hv; cases hv with | rcons a b => exact .rcons (ih₁ a) (ih₂ b)
  | app hf _ ih₁ ih₂ =>
    intro hv
    cases hv with
    | ctorApp a hK b => exact .ctorApp (ih₁ a) (hf.head h₁ a hK) (ih₂ b)
    | constApp hc b =>
      cases hf with
      | hole => exact (h₁ .const).elim
      | const => exact .constApp hc (ih₂ b)
  | var | lit | const | ctor | rnil | anil | todo | glob => exact id
  | _ => intro hv; cases hv

theorem Ctx.field {v v' : Tm} (h : Ctx e₁ e₂ v v') {l : Label} (h₁ : e₁.field l = none) :
    ∀ {x}, v.field l = some x → ∃ x', v'.field l = some x' ∧ Ctx e₁ e₂ x x' := by
  induction h with
  | hole => intro x hx; rw [h₁] at hx; cases hx
  | @rcons l' _ _ _ _ ha _ _ ih =>
    intro x hx
    simp only [Tm.field] at hx ⊢
    by_cases hl : l' = l
    · rw [ite_eq_left hl] at hx ⊢; cases hx; exact ⟨_, rfl, ha⟩
    · rw [ite_eq_right hl] at hx ⊢; exact ih hx
  | drec _ ih => exact fun hx => ih hx
  | _ => intro x hx; simp [Tm.field] at hx

/-- A typed pattern matches a typed value with holes whatever fills them. -/
theorem _root_.Flick.PatTy.match_ctx (h₁ : ¬ Value e₁) (hf : ∀ l, e₁.field l = none) {Ψ Θ Γ fl p t Δ}
    (hp : PatTy S fl p t Δ) : ∀ {v v' δ t'}, Value v → Typ S Ψ Θ Γ v (.ex t' .pure) →
      matchP p v = some δ → (fl = true → t' = t) →
      (fl = false → (t'.kind ≠ 7 ∧ t'.kind ≠ 17) ∧ ResBelow S t' t) →
      Ctx e₁ e₂ v v' → (matchP p v').isSome := by
  induction hp with
  | conv _ he ih =>
    intro _ _ _ _ hvv hv hm ht _ hc
    obtain rfl := ht rfl
    exact ih hvv (hv.conv he.symm) hm (fun _ => rfl) (fun h => by cases h) hc
  | wild | var => intros; simp [matchP]
  | lit =>
    intro v _ _ _ hvv _ hm _ _ hc
    cases v <;> simp [matchP] at hm
    cases hc with
    | hole => exact (h₁ hvv).elim
    | lit => simp [matchP, hm.1]
  | head =>
    intro v _ _ _ hvv _ hm _ _ hc
    cases v <;> simp [matchP] at hm
    cases hc with
    | hole => exact (h₁ hvv).elim
    | ctor => simp [matchP, hm.1]
  | app hp₁ _ ih₁ ih₂ =>
    intro v _ δ _ hvv hv hm _ hk hc
    obtain ⟨hk7, hres⟩ := hk rfl
    cases v with
    | app f e =>
      obtain ⟨δ₁, δ₂, h1, h2, rfl⟩ := matchP_app.mp hm
      obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hp₁.spine rfl
      simp only [Ty.res] at hr
      obtain ⟨ws, hw1, hww⟩ := hres.tcon hr
      obtain ⟨_, _, _, _, hf', he, hψ, hT⟩ :=
        hv.app_type _ _ _ _ rfl rfl (Ty.not_all_of_res_tcon hw1) hk7
      have hvf := app_value_parts hvv
      obtain ⟨ws₀, hres', hw0⟩ := hT.res_tcon' hw1
      obtain ⟨⟨Z, hZ, hs⟩, -⟩ := hp₁.typ_match hvf.1 hf' h1 (fun h => by cases h)
        (fun _ => ⟨by simp [Ty.kind], .inr ⟨_, _, _, hr, hres', hw0.trans hww⟩⟩)
      obtain ⟨_, _, _, _, h, la, Z', lt, hs'⟩ := hs.arrow_step hZ
      cases h
      cases hc with
      | hole => exact (h₁ hvv).elim
      | app c₁ c₂ =>
        obtain ⟨_, m₁⟩ := Option.isSome_iff_exists.mp
          (ih₁ hvf.1 hf' h1 (fun h => by cases h)
            (fun _ => ⟨by simp [Ty.kind], .inr ⟨_, _, _, hr, hres', hw0.trans hww⟩⟩) c₁)
        obtain ⟨_, m₂⟩ := Option.isSome_iff_exists.mp
          (ih₂ hvf.2 (he.sub ⟨la, Stage.le_refl _⟩) h2 (fun _ => rfl) (fun h => by cases h) c₂)
        simp [matchP, m₁, m₂]
    | _ => simp [matchP] at hm
  | adt _ hU ih =>
    intro _ _ _ _ hvv hv hm ht _ hc
    obtain rfl := ht rfl
    exact ih hvv hv hm (fun h => by cases h)
      (fun _ => ⟨by rw [Ty.kind_of_hd hU]; decide, .inl rfl⟩) hc
  | rany =>
    intro v _ _ _ hvv _ hm _ _ hc
    cases v <;> simp [matchP] at hm <;> cases hc <;>
      first | exact (h₁ hvv).elim | simp [matchP]
  | rfield hR _ _ ih₁ ih₂ =>
    intro v _ δ _ hvv hv hm ht _ hc
    obtain rfl := ht rfl
    obtain ⟨x, δ₁, δ₂, hx, h1, h2, rfl⟩ := matchP_rfield.mp hm
    obtain ⟨x', hx', cx⟩ := hc.field (hf _) hx
    obtain ⟨_, m₁⟩ := Option.isSome_iff_exists.mp
      (ih₁ (hvv.field hv hx hR) (field_typ hv hx hR) h1 (fun _ => rfl) (fun h => by cases h) cx)
    obtain ⟨_, m₂⟩ := Option.isSome_iff_exists.mp
      (ih₂ hvv hv h2 (fun _ => rfl) (fun h => by cases h) hc)
    simp [matchP, hx', m₁, m₂]
  | or _ _ ih₁ ih₂ =>
    intro v _ δ _ hvv hv hm ht hk hc
    simp only [matchP, Option.isSome_or, Bool.or_eq_true]
    rcases matchP_or.mp hm with h | ⟨_, h⟩
    · exact .inl (ih₁ hvv hv h ht hk hc)
    · exact .inr (ih₂ hvv hv h ht hk hc)
  | err hp _ ih =>
    intro v _ δ _ hvv hv hm ht _ hc
    obtain rfl := ht rfl
    have hv' := (hp.err_match hp.typ_match hvv hv hm).2
    exact ih hvv hv' hm (fun h => by cases h) (fun _ => ⟨by simp [Ty.kind], .inl rfl⟩) hc

/-- `Typ.spine_match`, with the match of the value whose holes are filled otherwise. -/
theorem _root_.Flick.Typ.spine_match_ctx (h₁ : ¬ Value e₁) (hf : ∀ l, e₁.field l = none) {Ψ Θ Γ v J}
    (h : Typ S Ψ Θ Γ v J) :
    Value v → ∀ {K k ts T X}, v.head = .ctor K → S.ctor K = some (k, ts, T) →
      J = .ex X .pure → X.kind ≠ 7 ∧ X.kind ≠ 17 → ¬ X.isAll →
      ∃ us, us.length = k ∧
        (∃ ws, X.res = Ty.tcon T ws ∧ S.Vary T ((S.res K).map (Ty.substT (instT us))) ws) ∧
        ∀ {us' p Z Δ δ}, S.Vary T us us' → SpTy S K us' p Z Δ → matchP p v = some δ →
          (∃ Z', LeLive S Z' X ∧ SpW S Z' Z) ∧
            ∀ {v'}, Ctx e₁ e₂ v v' → (matchP p v').isSome := by
  induction h with
  | conv _ he ih =>
    intro hv K k ts T X hK hS hJ hk hA; cases hJ
    obtain ⟨us, hl, ⟨ws, hr, hw⟩, hus⟩ := ih hv hK hS rfl
      (by rw [he.kind]; exact hk) (by rw [he.isAll]; exact hA)
    obtain ⟨vs, hv, hev⟩ := he.res_tcon hr
    refine ⟨us, hl, ⟨vs, hv, hw.trans (.of_equiv hev)⟩, fun hwu hp hm => ?_⟩
    obtain ⟨⟨Z, hZ, hs⟩, hδ⟩ := hus hwu hp hm
    exact ⟨⟨Z, hZ.trans (.equiv he), hs⟩, hδ⟩
  | ctor hK hk _ hT =>
    intro hv _ _ _ _ _ hK' hS hJ _ _
    cases hJ; simp only [Tm.head] at hK'; cases hK'
    rw [hK] at hS; cases hS
    refine ⟨_, hk, LeLive.res_tcon hT (Sig.ctorTyR_res _ _ _ _), fun hw hp hm => ?_⟩
    cases hp with
    | head hK'' =>
      rw [hK] at hK''; cases hK''
      refine ⟨⟨_, hT, SpW.ctor hK hk hw⟩, fun hc => ?_⟩
      cases hc with
      | hole => exact (h₁ hv).elim
      | ctor => simp [matchP]
    | app => simp [matchP] at hm
  | app _ he _ hT ih₁ _ =>
    intro hv _ _ _ _ _ hK hS hJ _ _
    cases hJ
    cases hv with
    | ctorApp hvf hK₀ hve =>
      simp only [Tm.head] at hK
      obtain ⟨us, hl, ⟨ws, hr, hw⟩, hus⟩ :=
        ih₁ hvf hK hS rfl (by simp [Ty.kind]) (by simp [Ty.isAll])
      simp only [Ty.res] at hr
      obtain ⟨ws', hr', hw'⟩ := hT.res_tcon hr
      refine ⟨us, hl, ⟨ws', hr', hw.trans hw'⟩, fun hwu hp hm => ?_⟩
      cases hp with
      | head => simp [matchP] at hm
      | app hp' hq =>
        obtain ⟨δ₁, δ₂, h1, h2, rfl⟩ := matchP_app.mp hm
        obtain ⟨⟨Z, hZ, hs⟩, i₁⟩ := hus hwu hp' h1
        obtain ⟨_, _, _, _, h, la, Z', lt, hs'⟩ := hs.arrow_step hZ
        cases h
        refine ⟨⟨Z', lt.trans hT, hs'⟩, fun hc => ?_⟩
        cases hc with
        | hole => exact (h₁ (.ctorApp hvf hK₀ hve)).elim
        | app c₁ c₂ =>
          obtain ⟨_, m₁⟩ := Option.isSome_iff_exists.mp (i₁ c₁)
          obtain ⟨_, m₂⟩ := Option.isSome_iff_exists.mp
            (hq.match_ctx h₁ hf hve (he.sub (J' := .ex _ .pure) ⟨la, Stage.le_refl _⟩) h2
              (fun _ => rfl) (fun h => by cases h) c₂)
          simp [matchP, m₁, m₂]
    | constApp => simp [Tm.head] at hK
  | errVal => intro _ _ _ _ _ _ _ _ hJ hk; cases hJ; simp [Ty.kind] at hk
  | funcRef => intro _ _ _ _ _ _ _ _ hJ hk; cases hJ; simp [Ty.kind] at hk
  | allI => intro _ _ _ _ _ _ _ _ hJ _ hA; cases hJ; exact (hA trivial).elim
  | _ => intro hv _ _ _ _ _ hK; cases hv <;> simp [Tm.head] at hK

/-- An arm on a constructor of a GADT that matches a value with holes matches it whatever fills
them: its patterns are typed at the instance of the value, as in `aref_match`. -/
theorem aref_match_ctx (h₁ : ¬ Value e₁) (hf : ∀ l, e₁.field l = none) {Ψ Θ Γ v v' t φ K k ts T₀ qs}
    {b : Tm} {δ} {Δ : (Atom → Ty) → List Ty} (hv : Value v) (ht : Typ S Ψ Θ Γ v (.ex t φ))
    (hK : S.ctor K = some (k, ts, T₀)) (hU : t.hd = .adt T₀) (hn : b.NoIns)
    (hpA : ∀ θ, Fits θ b → Ty.Equiv ((Ty.tcon T₀ (S.res K)).substT θ) ((t.up k).substT θ) →
      PatsTy S qs (ts.map (Ty.substT θ)) (Δ θ))
    (hm : matchP (Pat.spine K qs) v = some δ) (hc : Ctx e₁ e₂ v v') :
    (matchP (Pat.spine K qs) v').isSome := by
  have hU7 : t.kind ≠ 7 ∧ t.kind ≠ 17 := by rw [Ty.kind_of_hd hU]; decide
  obtain ⟨us₀, hk₀, ⟨ws, hr, hw⟩, hus⟩ :=
    (ht.valueAny hv .pure).spine_match_ctx h₁ hf hv (matchP_spine_head hm) hK rfl hU7
      (Ty.not_all_of_hd hU)
  rw [Ty.res_of_hd hU] at hr
  obtain ⟨us, hk, hmap, hwu⟩ := Sig.Vary.lift hK hk₀ hw
  have hF : Fits (instT us) b := ⟨fun _ _ => rfl, fun h => (hn h).elim, fun h => (hn h).elim,
    fun h => (hn h).elim⟩
  have hu : Ty.Equiv ((Ty.tcon T₀ (S.res K)).substT (instT us)) ((t.up k).substT (instT us)) := by
    rw [Ty.up_substT t k us hk, Ty.tcon_substT, hr]
    exact hmap.tcon T₀
  exact (hus hwu ((hpA _ hF hu).spTy (K := K) (us := us) (.head hK)) hm).2 hc

/-- **An arm of a typed `match` that matches a value with holes matches it whatever fills them.** -/
theorem _root_.Flick.Typ.arm_match_ctx (h₁ : ¬ Value e₁) (hf : ∀ l, e₁.field l = none) {Ψ Θ Γ A J}
    (h : Typ S Ψ Θ Γ A J) : ∀ {t t' φ v v' p}, J = .alts t t' φ → Value v →
      Typ S Ψ Θ Γ v (.ex t .pure) → p ∈ A.unguarded → (matchP p v).isSome →
      Ctx e₁ e₂ v v' → (matchP p v').isSome := by
  induction h with
  | anil => intro _ _ _ _ _ _ _ _ _ hp; simp [Tm.unguarded] at hp
  | acons hq _ _ _ ih =>
    intro _ _ _ _ _ _ hJ hv ht hp hm hc
    cases hJ
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hm
      exact hq.match_ctx h₁ hf hv ht hm (fun _ => rfl) (fun h => by cases h) hc
    · exact ih rfl hv ht hp hm hc
  | aguard _ _ _ _ _ _ ih => intro _ _ _ _ _ _ hJ hv ht hp hm hc; cases hJ; exact ih rfl hv ht hp hm hc
  | aref hK hU hn _ _ hpA _ _ _ ih =>
    intro _ _ _ _ _ _ hJ hv ht hp hm hc
    cases hJ
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hm
      exact aref_match_ctx h₁ hf hv ht hK hU hn hpA hm hc
    · exact ih rfl hv ht hp hm hc
  | _ => intro _ _ _ _ _ _ hJ; cases hJ

end Flick.Equiv
