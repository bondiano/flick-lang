import Formal.Equiv.ListFuse.JoinStore

namespace Flick.Equiv

section PureJoin

open Flick.Elab

private theorem spTy_matchP_join {v Ψ Θ K k ts T₀} (hK : S.ctor K = some (k, ts, T₀)) :
    ∀ {v₁ X}, Value v₁ → Typ S Ψ Θ [] v₁ (.ex X .pure) →
      v₁.head = .ctor K → X.kind ≠ 7 ∧ X.kind ≠ 17 → ¬ X.isAll →
      ∃ us₀, us₀.length = k ∧
        (∃ ws, X.res = Ty.tcon T₀ ws ∧ S.Vary T₀ (List.map (Ty.substT (instT us₀)) (S.res K)) ws) ∧
        ∀ {us' p Z Δ v₂}, S.Vary T₀ us₀ us' → SpTy S K us' p Z Δ → JoinTm v v₁ v₂ →
          (Flick.matchP p v₁ = none ∧ Flick.matchP p v₂ = none) ∨
          (∃ δ₁ δ₂, Flick.matchP p v₁ = some δ₁ ∧ Flick.matchP p v₂ = some δ₂ ∧
            (∃ Z', LeLive S Z' X ∧ SpW S Z' Z) ∧
            All2 (JoinTm v) δ₁ δ₂ ∧ (∀ w ∈ δ₁, Value w) ∧ (∀ w ∈ δ₂, Value w)) := by
  intro v₁ X hv₁ ht
  generalize hΓ : ([] : List Scheme) = Γ at ht
  generalize hJ : J.ex X .pure = J₀ at ht
  induction ht generalizing X with
  | conv _ he ih =>
    intro hvk hkX hAX
    cases hJ
    obtain ⟨us₀, hk₀, ⟨ws, hr, hw⟩, hus⟩ := ih hv₁ hΓ rfl hvk
      (by rw [he.kind]; exact hkX) (by rw [he.isAll]; exact hAX)
    obtain ⟨vs, hrv, hev⟩ := he.res_tcon hr
    refine ⟨us₀, hk₀, ⟨vs, hrv, hw.trans (.of_equiv hev)⟩, fun hwu hp hj => ?_⟩
    rcases hus hwu hp hj with h | ⟨δ₁, δ₂, hm₁, hm₂, ⟨Z', hZ', hs⟩, hδ, hv₁', hv₂'⟩
    · exact .inl h
    · exact .inr ⟨δ₁, δ₂, hm₁, hm₂, ⟨Z', hZ'.trans (.equiv he), hs⟩, hδ, hv₁', hv₂'⟩
  | ctor hK' hk' _ hT =>
    intro hvk hkX hAX
    cases hJ
    simp only [Tm.head] at hvk; cases hvk
    rw [hK] at hK'; cases hK'
    refine ⟨_, hk', LeLive.res_tcon hT (Sig.ctorTyR_res _ _ _ _), fun {us' p Z Δ v₂} hwu hp hj => ?_⟩
    obtain rfl := hj.ctor_right_of_val
    cases hp with
    | head hK'' =>
      rw [hK] at hK''; cases hK''
      simp only [Flick.matchP, ↓reduceIte]
      exact .inr ⟨[], [], rfl, rfl, ⟨_, hT, SpW.ctor hK hk' hwu⟩, .nil,
        (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | app => simp [Flick.matchP]
  | app hf ha _ hT ih₁ _ =>
    intro hvk hkX hAX
    cases hJ
    cases hv₁ with
    | ctorApp hvf hKf hve =>
      simp only [Tm.head] at hvk
      obtain ⟨us₀, hk₀, ⟨ws, hr, hw⟩, hus⟩ :=
        ih₁ hvf hΓ rfl hvk (by simp [Ty.kind]) (by simp [Ty.isAll])
      simp only [Ty.res] at hr
      obtain ⟨ws', hr', hw'⟩ := hT.res_tcon hr
      refine ⟨us₀, hk₀, ⟨ws', hr', hw.trans hw'⟩, fun {us' p Z Δ v₂} hwu hp hj => ?_⟩
      cases hΓ
      obtain ⟨f₂, e₂, rfl, hjf, hja⟩ := hj.app_right_of_val (.ctorApp hvf hKf hve)
      cases hp with
      | head => exact .inl ⟨rfl, rfl⟩
      | app hp₁ hq =>
        rcases hus hwu hp₁ hjf with
          ⟨hn₁, hn₂⟩ | ⟨δp₁, δp₂, hm₁, hm₂, ⟨Z', hZ', hs'⟩, hδp, hvp₁, hvp₂⟩
        · exact .inl ⟨by simp [Flick.matchP, hn₁], by simp [Flick.matchP, hn₂]⟩
        · obtain ⟨_, _, _, _, h, la, Z'', lt, hs''⟩ := hs'.arrow_step hZ'
          cases h
          rcases patTy_matchP_join hq hve ((ha.valueAny hve .pure).sub ⟨la, Stage.le_refl _⟩) hja with
            ⟨hnq₁, hnq₂⟩ | ⟨δq₁, δq₂, hqm₁, hqm₂, hδq, hvq₁, hvq₂⟩
          · exact .inl ⟨by simp [Flick.matchP, hm₁, hnq₁], by simp [Flick.matchP, hm₂, hnq₂]⟩
          · refine .inr ⟨δp₁ ++ δq₁, δp₂ ++ δq₂, ?_, ?_, ⟨Z'', lt.trans hT, hs''⟩,
              all2_append hδp hδq, ?_, ?_⟩
            · simp [Flick.matchP, hm₁, hqm₁]
            · simp [Flick.matchP, hm₂, hqm₂]
            · intro w hw'; rcases List.mem_append.mp hw' with h | h <;> first | exact hvp₁ w h | exact hvq₁ w h
            · intro w hw'; rcases List.mem_append.mp hw' with h | h <;> first | exact hvp₂ w h | exact hvq₂ w h
    | constApp => simp [Tm.head] at hvk
  | errVal => intro _ hkX _; cases hJ; simp [Ty.kind] at hkX
  | funcRef => intro _ hkX _; cases hJ; simp [Ty.kind] at hkX
  | allI => intro _ _ hAX; cases hJ; exact (hAX trivial).elim
  | _ =>
    intro hvk _ _
    cases hJ <;> cases hv₁ <;> simp [Tm.head] at hvk

theorem match_acons_join {v Ψ Θ p b₁ r₁ al₂ w₁ w₂ t t' φ}
    (hv : Value v) (hw₁ : Value w₁) (hjw : JoinTm v w₁ w₂)
    (h₁ : Typ S Ψ Θ [] w₁ (.ex t .pure))
    (hA : Typ S Ψ Θ [] (.acons p b₁ r₁) (.alts t t' φ))
    (hja : JoinTm v (.acons p b₁ r₁) al₂) :
    ∃ b₂ r₂, al₂ = .acons p b₂ r₂ ∧
      ((Flick.matchP p w₁ = none ∧ Flick.matchP p w₂ = none ∧
          JoinTm v (.match_ w₁ r₁) (.match_ w₂ r₂)) ∨
       (∃ δ₁ δ₂, Flick.matchP p w₁ = some δ₁ ∧ Flick.matchP p w₂ = some δ₂ ∧
          JoinTm v (b₁.subst (inst δ₁)) (b₂.subst (inst δ₂)))) := by
  obtain ⟨b₂, r₂, rfl, hcase⟩ := hja.norm_acons hv
  refine ⟨b₂, r₂, rfl, ?_⟩
  match hA with
  | .acons hp hb hr =>
    rcases patTy_matchP_join hp hw₁ h₁ hjw with ⟨hn₁, hn₂⟩ | ⟨δ₁, δ₂, hm₁, hm₂, hδ, hvs₁, _⟩
    · exact .inl ⟨hn₁, hn₂, .match_ hjw (match hcase with | .inl h => h.2 | .inr h => h.2)⟩
    · have hnb₁ : ¬ b₁.HasBadDrecOuter := typ_noBadDrecOuter hb
      rcases hcase with ⟨hjb, _⟩ | ⟨hbd, _⟩
      · exact .inr ⟨δ₁, δ₂, hm₁, hm₂, hjb.subst (JoinValSubst.inst hvs₁ hδ)⟩
      · exact (hnb₁ hbd).elim
  | .aref (K := K) (k := k) (T₀ := T₀) (qs := qs) hK hU hn _ _ hpA hbA hr =>
    by_cases hvk : w₁.head = .ctor K
    · have hU7 : t.kind ≠ 7 ∧ t.kind ≠ 17 := by rw [Ty.kind_of_hd hU]; decide
      obtain ⟨us₀, hk₀, ⟨ws, hrt, hw⟩, hus_j⟩ :=
        spTy_matchP_join hK hw₁ (h₁.valueAny hw₁ .pure) hvk hU7 (Ty.not_all_of_hd hU)
      rw [Ty.res_of_hd hU] at hrt
      obtain ⟨us, hku, hmap, hwu⟩ := Sig.Vary.lift hK hk₀ hw
      have hF : Fits (instT us) b₁ := ⟨fun _ _ => rfl, fun h => (hn h).elim,
        fun h => (hn h).elim, fun h => (hn h).elim⟩
      have hu : Ty.Equiv ((Ty.tcon T₀ (S.res K)).substT (instT us))
          ((t.up k).substT (instT us)) := by
        rw [Ty.up_substT t k us hku, Ty.tcon_substT, hrt]
        exact hmap.tcon T₀
      have hsp := (hpA _ hF hu).spTy (K := K) (us := us) (.head hK)
      have hb := hbA _ hF hu
      rcases hus_j hwu hsp hjw with ⟨hn₁, hn₂⟩ | ⟨δ₁, δ₂, hm₁, hm₂, _, hδ, hvs₁, _⟩
      · exact .inl ⟨hn₁, hn₂, .match_ hjw (match hcase with | .inl h => h.2 | .inr h => h.2)⟩
      · have hnb₁ : ¬ b₁.HasBadDrecOuter := typ_noBadDrecOuter hb
        rcases hcase with ⟨hjb, _⟩ | ⟨hbd, _⟩
        · exact .inr ⟨δ₁, δ₂, hm₁, hm₂, hjb.subst (JoinValSubst.inst hvs₁ hδ)⟩
        · exact (hnb₁ hbd).elim
    · have hvk₂ : w₂.head ≠ .ctor K := fun h => hvk (hjw.head_ctor_left hw₁ h)
      have hn₁ : Flick.matchP (Pat.spine K qs) w₁ = none := by
        cases hm₁ : Flick.matchP _ w₁ with | none => rfl | some δ => exact (hvk (matchP_spine_head hm₁)).elim
      have hn₂ : Flick.matchP (Pat.spine K qs) w₂ = none := by
        cases hm₂ : Flick.matchP _ w₂ with | none => rfl | some δ => exact (hvk₂ (matchP_spine_head hm₂)).elim
      exact .inl ⟨hn₁, hn₂, .match_ hjw (match hcase with | .inl h => h.2 | .inr h => h.2)⟩

theorem match_aguard_join {v Ψ Θ p g₁ b₁ r₁ al₂ w₁ w₂ t t' φ}
    (hv : Value v) (hw₁ : Value w₁) (hjw : JoinTm v w₁ w₂)
    (h₁ : Typ S Ψ Θ [] w₁ (.ex t .pure))
    (hA : Typ S Ψ Θ [] (.aguard p g₁ b₁ r₁) (.alts t t' φ))
    (hja : JoinTm v (.aguard p g₁ b₁ r₁) al₂) :
    ∃ g₂ b₂ r₂, al₂ = .aguard p g₂ b₂ r₂ ∧
      ((Flick.matchP p w₁ = none ∧ Flick.matchP p w₂ = none ∧
          JoinTm v (.match_ w₁ r₁) (.match_ w₂ r₂)) ∨
       (∃ δ₁ δ₂, Flick.matchP p w₁ = some δ₁ ∧ Flick.matchP p w₂ = some δ₂ ∧
          JoinTm v
            (.match_ (g₁.subst (inst δ₁))
              (.acons (.lit (.bool true)) (b₁.subst (inst δ₁))
                (.acons (.lit (.bool false)) (.match_ w₁ r₁) .anil)))
            (.match_ (g₂.subst (inst δ₂))
              (.acons (.lit (.bool true)) (b₂.subst (inst δ₂))
                (.acons (.lit (.bool false)) (.match_ w₂ r₂) .anil))))) := by
  obtain ⟨g₂, b₂, r₂, rfl, hjg, hjb, hjr⟩ := hja.norm_aguard hv
  refine ⟨g₂, b₂, r₂, rfl, ?_⟩
  cases hA with
  | aguard hp _ _ _ =>
    rcases patTy_matchP_join hp hw₁ h₁ hjw with ⟨hn₁, hn₂⟩ | ⟨δ₁, δ₂, hm₁, hm₂, hδ, hvs₁, _⟩
    · exact .inl ⟨hn₁, hn₂, .match_ hjw hjr⟩
    · have hσ := JoinValSubst.inst hvs₁ hδ
      exact .inr ⟨δ₁, δ₂, hm₁, hm₂,
        .match_ (hjg.subst hσ) (.acons (hjb.subst hσ) (.acons (.match_ hjw hjr) .anil))⟩

theorem hPat_matchP_join {v Ψ Θ ε₀ θ Δ p w₁ w₂}
    (hv₁ : Value w₁) (hjw : JoinTm v w₁ w₂)
    (h₁ : Typ S Ψ Θ [] w₁ (.ex (.errors ε₀) .pure)) (hp : HPat S ε₀ p θ Δ) :
    (Flick.matchP p w₁ = none ∧ Flick.matchP p w₂ = none) ∨
    (∃ δ₁ δ₂, Flick.matchP p w₁ = some δ₁ ∧ Flick.matchP p w₂ = some δ₂ ∧
      All2 (JoinTm v) δ₁ δ₂ ∧ (∀ w ∈ δ₁, Value w) ∧ (∀ w ∈ δ₂, Value w)) := by
  cases hp with
  | wild => exact patTy_matchP_join .wild hv₁ h₁ hjw
  | var => exact patTy_matchP_join .var hv₁ h₁ hjw
  | @ctor _ T₁ _ hp' =>
    obtain ⟨K, k, ts, T₀, us, hK, _, hres, hm_head⟩ := hp'.spine rfl
    by_cases hvk : w₁.head = .ctor K
    · obtain ⟨U, E, htU, hU, _⟩ := Typ.errors_value_inv hv₁ h₁
      obtain ⟨_, _, ⟨ws, hur, hw⟩⟩ := (htU.valueAny hv₁ .pure).spine_res hv₁ hvk hK rfl
        (by rw [Ty.kind_of_hd hU]; decide) (Ty.not_all_of_hd hU)
      rw [Ty.res_of_hd hU] at hur
      rw [Ty.res_of_hd (t := Ty.adt T₁) rfl] at hres
      have hadt : Ty.adt T₁ = Ty.tcon T₁ [] := rfl
      rw [hadt] at hres
      obtain ⟨hT, hmap⟩ := Ty.tcon_eq hres
      subst hT
      have hsres : S.res K = [] := by
        cases hres' : S.res K with | nil => rfl | cons _ _ => simp [hres'] at hmap
      rw [hsres] at hw
      have hws : ws = [] := by cases ws with | nil => rfl | cons _ _ => have := hw.length; simp at this
      subst hws
      have hUT : U = .adt T₁ := hur
      subst hUT
      exact patTy_matchP_join_aux hp' hv₁ (htU.valueAny hv₁ .pure) hjw (fun h => by cases h)
        (fun _ => ⟨by rw [Ty.kind_of_hd hU]; decide, .inl rfl⟩)
    · have hvk₂ : w₂.head ≠ .ctor K := fun h => hvk (hjw.head_ctor_left hv₁ h)
      refine .inl ⟨?_, ?_⟩
      · cases hm₁ : Flick.matchP _ w₁ with | none => rfl | some δ₁ => exact (hvk (hm_head w₁ δ₁ hm₁)).elim
      · cases hm₂ : Flick.matchP _ w₂ with | none => rfl | some δ₂ => exact (hvk₂ (hm_head w₂ δ₂ hm₂)).elim

theorem handle_acons_join {v Ψ Θ p b₁ r₁ al₂ w₁ w₂ ε₀ H t φ}
    (hv : Value v) (hw₁ : Value w₁) (hjw : JoinTm v w₁ w₂)
    (h₁ : Typ S Ψ Θ [] w₁ (.ex (.errors ε₀) .pure))
    (hA : Typ S Ψ Θ [] (.acons p b₁ r₁) (.halts ε₀ H t φ))
    (hja : JoinTm v (.acons p b₁ r₁) al₂) :
    ∃ b₂ r₂, al₂ = .acons p b₂ r₂ ∧
      ((Flick.matchP p w₁ = none ∧ Flick.matchP p w₂ = none ∧
          JoinTm v (.handle w₁ r₁) (.handle w₂ r₂)) ∨
       (∃ δ₁ δ₂, Flick.matchP p w₁ = some δ₁ ∧ Flick.matchP p w₂ = some δ₂ ∧
          JoinTm v (b₁.subst (inst δ₁)) (b₂.subst (inst δ₂)))) := by
  obtain ⟨b₂, r₂, rfl, hcase⟩ := hja.norm_acons hv
  refine ⟨b₂, r₂, rfl, ?_⟩
  cases hA with
  | hcons hp hb _ _ =>
    rcases hPat_matchP_join hw₁ hjw h₁ hp with ⟨hn₁, hn₂⟩ | ⟨δ₁, δ₂, hm₁, hm₂, hδ, hvs₁, _⟩
    · exact .inl ⟨hn₁, hn₂, .handle hjw (match hcase with | .inl h => h.2 | .inr h => h.2)⟩
    · have hnb₁ : ¬ b₁.HasBadDrecOuter := typ_noBadDrecOuter hb
      rcases hcase with ⟨hjb, _⟩ | ⟨hbd, _⟩
      · exact .inr ⟨δ₁, δ₂, hm₁, hm₂, hjb.subst (JoinValSubst.inst hvs₁ hδ)⟩
      · exact (hnb₁ hbd).elim

theorem handle_aguard_join {v Ψ Θ p g₁ b₁ r₁ al₂ w₁ w₂ ε₀ H t φ}
    (hv : Value v) (hw₁ : Value w₁) (hjw : JoinTm v w₁ w₂)
    (h₁ : Typ S Ψ Θ [] w₁ (.ex (.errors ε₀) .pure))
    (hA : Typ S Ψ Θ [] (.aguard p g₁ b₁ r₁) (.halts ε₀ H t φ))
    (hja : JoinTm v (.aguard p g₁ b₁ r₁) al₂) :
    ∃ g₂ b₂ r₂, al₂ = .aguard p g₂ b₂ r₂ ∧
      ((Flick.matchP p w₁ = none ∧ Flick.matchP p w₂ = none ∧
          JoinTm v (.handle w₁ r₁) (.handle w₂ r₂)) ∨
       (∃ δ₁ δ₂, Flick.matchP p w₁ = some δ₁ ∧ Flick.matchP p w₂ = some δ₂ ∧
          JoinTm v
            (.match_ (g₁.subst (inst δ₁))
              (.acons (.lit (.bool true)) (b₁.subst (inst δ₁))
                (.acons (.lit (.bool false)) (.handle w₁ r₁) .anil)))
            (.match_ (g₂.subst (inst δ₂))
              (.acons (.lit (.bool true)) (b₂.subst (inst δ₂))
                (.acons (.lit (.bool false)) (.handle w₂ r₂) .anil))))) := by
  obtain ⟨g₂, b₂, r₂, rfl, hjg, hjb, hjr⟩ := hja.norm_aguard hv
  refine ⟨g₂, b₂, r₂, rfl, ?_⟩
  cases hA with
  | hguard hp _ _ _ _ =>
    rcases hPat_matchP_join hw₁ hjw h₁ hp with ⟨hn₁, hn₂⟩ | ⟨δ₁, δ₂, hm₁, hm₂, hδ, hvs₁, _⟩
    · exact .inl ⟨hn₁, hn₂, .handle hjw hjr⟩
    · have hσ := JoinValSubst.inst hvs₁ hδ
      exact .inr ⟨δ₁, δ₂, hm₁, hm₂,
        .match_ (hjg.subst hσ) (.acons (hjb.subst hσ) (.acons (.handle hjw hjr) .anil))⟩


end PureJoin

end Flick.Equiv
