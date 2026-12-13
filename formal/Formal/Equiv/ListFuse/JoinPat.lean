import Formal.Equiv.ListFuse.JoinVal

namespace Flick.Equiv

section PureJoin

open Flick.Elab

theorem leLive_errors_left {a ε : Ty} (h : LeLive S a (.errors ε)) : ∃ ε', a = .errors ε' := by
  generalize hb : Ty.errors ε = b at h
  cases h with
  | refl => subst hb; exact ⟨ε, rfl⟩
  | equiv he =>
    rw [← hb] at he
    obtain ⟨ε', hε', _⟩ := he.errors_right
    exact ⟨ε', hε'⟩
  | arrow => cases hb
  | eff => cases hb
  | rcons => cases hb
  | hide _ _ _ _ ha' hb' =>
    subst ha' hb'
    have hk := congrArg Ty.kind hb
    rw [Ty.tcon_kind] at hk; simp [Ty.kind] at hk
  | data _ _ _ _ _ ha' hb' =>
    subst ha' hb'
    have hk := congrArg Ty.kind hb
    rw [Ty.tcon_kind] at hk; simp [Ty.kind] at hk
  | dict => cases hb

theorem Typ.errors_value_inv {Ψ Θ v ε φ} (hv : Value v)
    (h : Typ S Ψ Θ [] v (.ex (.errors ε) φ)) :
    ∃ U E, Typ S Ψ Θ [] v (.ex U φ) ∧ U.hd = .adt E ∧ Row.Sub (.err E U) ε.asRow := by
  generalize hΓ : ([] : List Scheme) = Γ at h
  generalize hJ : J.ex (.errors ε) φ = J₀ at h
  induction h generalizing ε φ with
  | conv _ he ih =>
    cases hJ
    obtain ⟨ε', rfl, hε⟩ := he.errors_right
    obtain ⟨U, E, ht, hU, hsub⟩ := ih hv hΓ rfl
    exact ⟨U, E, ht, hU, hε.asRow ▸ hsub⟩
  | errVal h₁ hU hsub =>
    cases hJ; cases hΓ
    exact ⟨_, _, h₁, hU, hsub⟩
  | allI => cases hJ
  | funcRef => cases hJ
  | var => subst hΓ; cases hJ; simp at *
  | ctor hK _ _ hT =>
    cases hJ
    obtain ⟨_, hres, _⟩ := LeLive.res_tcon hT (Sig.ctorTyR_res _ _ _ _)
    simp only [Ty.res] at hres
    have hk := congrArg Ty.kind hres
    rw [Ty.tcon_kind] at hk; simp [Ty.kind] at hk
  | const _ hT =>
    cases hJ
    obtain ⟨_, hX⟩ := leLive_errors_left hT
    have hk := Const.ty_kind ‹_› ‹_›
    rw [hX] at hk; simp [Ty.kind] at hk
  | app hf ha hψ hT =>
    cases hJ
    obtain ⟨_, hX⟩ := leLive_errors_left hT
    subst hX
    cases hv with
    | constApp hc _ =>
      have hk := (Typ.app hf ha hψ hT).constApp_kind hc (by simp [Ty.isAll]) (by simp [Ty.kind])
      simp [Ty.kind] at hk
    | ctorApp hvf hK _ =>
      rcases (hf.shape hvf rfl).2 _ hK (by simp [Ty.isAll]) (by simp [Ty.kind]) with
        ⟨U, us, hU, hs⟩ | ⟨_, _, _, h', _⟩
      · obtain ⟨_, _, _, T₀, ts', _, _, rfl⟩ := hs.false_arrows
        simp only [Ty.arrows_substT, Ty.tcon_substT] at hU
        obtain ⟨_, hres, _⟩ := LeLive.res_tcon hU (Ty.arrows_res _ _ fun _ _ _ _ h => by
          have hk := congrArg Ty.kind h
          rw [Ty.tcon_kind] at hk; simp [Ty.kind] at hk)
        simp only [Ty.res] at hres
        have hk := congrArg Ty.kind hres
        rw [Ty.tcon_kind] at hk; simp [Ty.kind] at hk
      · cases h'
  | _ =>
    cases hJ
    all_goals first
      | (cases hv; done)
      | (exfalso
         obtain ⟨_, hX⟩ := leLive_errors_left ‹LeLive _ _ _›
         cases hX)

theorem JoinTm.lit_right_of_val {v : Tm} {l : Lit} {v₂ : Tm} (hj : JoinTm v (.lit l) v₂) : v₂ = .lit l := by
  cases hj with
  | lit => rfl
  | pair _ _ hna _ _ => exact (hna .lit).elim

theorem JoinTm.lit_left_of_val {v v₁ : Tm} {l : Lit} (hv₁ : Value v₁) (hj : JoinTm v v₁ (.lit l)) : v₁ = .lit l := by
  cases hj with
  | lit => rfl
  | pair _ _ hna _ _ => exact (hna hv₁).elim

theorem JoinTm.ctor_right_of_val {v : Tm} {K : Name} {v₂ : Tm} (hj : JoinTm v (.ctor K) v₂) : v₂ = .ctor K := by
  cases hj with
  | ctor => rfl
  | pair _ _ hna _ _ => exact (hna .ctor).elim

theorem JoinTm.ctor_left_of_val {v v₁ : Tm} {K : Name} (hv₁ : Value v₁) (hj : JoinTm v v₁ (.ctor K)) : v₁ = .ctor K := by
  cases hj with
  | ctor => rfl
  | pair _ _ hna _ _ => exact (hna hv₁).elim

theorem JoinTm.rnil_right_of_val {v v₂ : Tm} (hj : JoinTm v .rnil v₂) : v₂ = .rnil := by
  cases hj with
  | rnil => rfl
  | pair _ _ hna _ _ => exact (hna .rnil).elim

theorem JoinTm.rnil_left_of_val {v v₁ : Tm} (hv₁ : Value v₁) (hj : JoinTm v v₁ .rnil) : v₁ = .rnil := by
  cases hj with
  | rnil => rfl
  | pair _ _ hna _ _ => exact (hna hv₁).elim

theorem JoinTm.rcons_right_of_val {v : Tm} {l : Label} {e r v₂ : Tm} (hve : Value e) (hvr : Value r)
    (hj : JoinTm v (.rcons l e r) v₂) : ∃ e' r', v₂ = .rcons l e' r' ∧ JoinTm v e e' ∧ JoinTm v r r' := by
  cases hj with
  | rcons he hr => exact ⟨_, _, rfl, he, hr⟩
  | pair _ _ hna _ _ => exact (hna (.rcons hve hvr)).elim

theorem JoinTm.rcons_left_of_val {v v₁ : Tm} {l : Label} {e r : Tm} (hv₁ : Value v₁)
    (hj : JoinTm v v₁ (.rcons l e r)) : ∃ e' r', v₁ = .rcons l e' r' ∧ JoinTm v e' e ∧ JoinTm v r' r := by
  cases hj with
  | rcons he hr => exact ⟨_, _, rfl, he, hr⟩
  | pair _ _ hna _ _ => exact (hna hv₁).elim

theorem JoinTm.app_right_of_val {v f₁ a₁ v₂ : Tm} (hv₁ : Value (.app f₁ a₁))
    (hj : JoinTm v (.app f₁ a₁) v₂) : ∃ f₂ a₂, v₂ = .app f₂ a₂ ∧ JoinTm v f₁ f₂ ∧ JoinTm v a₁ a₂ := by
  cases hj with
  | app hf ha => exact ⟨_, _, rfl, hf, ha⟩
  | pair _ _ hna _ _ => exact (hna hv₁).elim

theorem JoinTm.app_left_of_val {v v₁ f₂ a₂ : Tm} (hv₁ : Value v₁)
    (hj : JoinTm v v₁ (.app f₂ a₂)) : ∃ f₁ a₁, v₁ = .app f₁ a₁ ∧ JoinTm v f₁ f₂ ∧ JoinTm v a₁ a₂ := by
  cases hj with
  | app hf ha => exact ⟨_, _, rfl, hf, ha⟩
  | pair _ _ hna _ _ => exact (hna hv₁).elim

theorem JoinTm.head_ctor_left {v f₁ f₂ : Tm} (h : JoinTm v f₁ f₂) (hf : Value f₁) {K : Name}
    (hk : f₂.head = .ctor K) : f₁.head = .ctor K :=
  match h with
  | .pair _ _ hna _ _ => (hna hf).elim
  | .ctor => hk
  | .app h₁ _ => by
    cases hf with
    | ctorApp hf₁ _ _ => exact h₁.head_ctor_left hf₁ hk
    | constApp _ _ => exact absurd (h₁.head_ctor_left .const hk) (by simp [Tm.head])
  | .var | .lam _ | .let_ _ _ | .letrec _ _ | .fix _ | .lit | .loc | .const
  | .rnil | .rcons _ _ | .proj _ | .update _ _ | .match_ _ _ | .anil | .acons _ _ | .aconsD _ _
  | .aguard _ _ _ | .todo | .task _ | .await _ | .lazy _ | .force _ | .raise _ | .try_ _ _
  | .handle _ _ | .scope _ | .inside _ | .cap | .own | .drec _ | .glob | .hdl _ _ _
  | .hwith _ _ _ | .hctl _ _ _ _ | .hres _ _ | .hdone _ | .unw _ | .kont | .hole
  | .hkeep _ _ | .hkarm _ _ _ | .settle _ => by
    simp only [Tm.head] at hk; cases hk

private theorem res_tcon_guards {t : Ty} {T : Name} {us : List Ty} (h : t.res = .tcon T us) :
    ¬ t.isAll ∧ t.kind ≠ 7 ∧ t.kind ≠ 17 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha; cases t <;> simp [Ty.isAll] at ha
    simp only [Ty.res] at h; have hk := congrArg Ty.kind h; rw [Ty.tcon_kind] at hk; simp [Ty.kind] at hk
  · intro hk; cases t <;> simp [Ty.kind] at hk
    simp only [Ty.res] at h; have hk' := congrArg Ty.kind h; rw [Ty.tcon_kind] at hk'; simp [Ty.kind] at hk'
  · intro hk; cases t <;> simp [Ty.kind] at hk
    simp only [Ty.res] at h; have hk' := congrArg Ty.kind h; rw [Ty.tcon_kind] at hk'; simp [Ty.kind] at hk'

theorem patTy_matchP_join_aux {v Ψ Θ fl p a Δ} (hp : PatTy S fl p a Δ) :
    ∀ {t' v₁ v₂}, Value v₁ → Typ S Ψ Θ [] v₁ (.ex t' .pure) → JoinTm v v₁ v₂ →
      (fl = true → t' = a) →
      (fl = false → (t'.kind ≠ 7 ∧ t'.kind ≠ 17) ∧ ResBelow S t' a) →
      (Flick.matchP p v₁ = none ∧ Flick.matchP p v₂ = none) ∨
      (∃ δ₁ δ₂, Flick.matchP p v₁ = some δ₁ ∧ Flick.matchP p v₂ = some δ₂ ∧
        All2 (JoinTm v) δ₁ δ₂ ∧ (∀ w ∈ δ₁, Value w) ∧ (∀ w ∈ δ₂, Value w)) := by
  induction hp with
  | wild =>
    intro _ _ _ _ _ _ _ _
    exact .inr ⟨[], [], rfl, rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | var =>
    intro _ v₁ v₂ hv₁ _ hj _ _
    exact .inr ⟨[v₁], [v₂], rfl, rfl, .cons hj .nil,
      (fun w hw => by rcases List.mem_cons.mp hw with rfl | h; exact hv₁; cases h),
      (fun w hw => by rcases List.mem_cons.mp hw with rfl | h; exact hj.val hv₁; cases h)⟩
  | lit =>
    intro _ v₁ v₂ hv₁ _ hj _ _
    cases v₁ with
    | lit l₁ =>
      obtain rfl := hj.lit_right_of_val
      simp only [Flick.matchP]
      split
      · exact .inr ⟨[], [], rfl, rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · exact .inl ⟨rfl, rfl⟩
    | _ =>
      cases v₂ with
      | lit l₂ => exact absurd (hj.lit_left_of_val hv₁) (by intro he; cases he)
      | _ => exact .inl ⟨rfl, rfl⟩
  | rany =>
    intro _ v₁ v₂ hv₁ _ hj _ _
    cases v₁ with
    | rnil =>
      obtain rfl := hj.rnil_right_of_val
      exact .inr ⟨[], [], rfl, rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | rcons l e r =>
      have ⟨hve, hvr⟩ : Value e ∧ Value r := by cases hv₁ with | rcons h1 h2 => exact ⟨h1, h2⟩
      obtain ⟨e', r', rfl, _, _⟩ := hj.rcons_right_of_val hve hvr
      exact .inr ⟨[], [], rfl, rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | _ =>
      cases v₂ with
      | rnil => exact absurd (hj.rnil_left_of_val hv₁) (by intro he; cases he)
      | rcons l e r =>
        obtain ⟨e', r', he, _, _⟩ := hj.rcons_left_of_val hv₁
        cases he
      | _ => exact .inl ⟨rfl, rfl⟩
  | conv _ he ih =>
    intro _ v₁ v₂ hv₁ htv hj ht _
    obtain rfl := ht rfl
    exact ih hv₁ (htv.conv he.symm) hj (fun _ => rfl) (fun h => by cases h)
  | @adt _ U _ _ _ hU ih =>
    intro _ v₁ v₂ hv₁ htv hj ht _
    obtain rfl := ht rfl
    exact ih hv₁ htv hj (fun h => by cases h)
      (fun _ => ⟨by rw [Ty.kind_of_hd hU]; decide, .inl rfl⟩)
  | head hK _ _ =>
    intro _ v₁ v₂ hv₁ _ hj _ _
    cases v₁ with
    | ctor K' =>
      obtain rfl := hj.ctor_right_of_val
      simp only [Flick.matchP]
      split
      · exact .inr ⟨[], [], rfl, rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · exact .inl ⟨rfl, rfl⟩
    | _ =>
      cases v₂ with
      | ctor K' => exact absurd (hj.ctor_left_of_val hv₁) (by intro he; cases he)
      | _ => exact .inl ⟨rfl, rfl⟩
  | @rfield _ p' _ r' R' _ l hr hp _ ihp ihr =>
    intro _ v₁ v₂ hv₁ htv hj ht _
    obtain rfl := ht rfl
    rcases ihr hv₁ htv hj (fun _ => rfl) (fun h => by cases h) with
      ⟨hn₁, hn₂⟩ | ⟨δr₁, δr₂, hr₁, hr₂, hδr, hvr₁, hvr₂⟩
    · exact .inl ⟨by simp [Flick.matchP, hn₁], by simp [Flick.matchP, hn₂]⟩
    · rcases hj.field hv₁ l with ⟨hf₁, hf₂⟩ | ⟨w₁, w₂, hf₁, hf₂, hjw⟩
      · exact .inl ⟨by simp [Flick.matchP, hf₁], by simp [Flick.matchP, hf₂]⟩
      · have hw₁ := Value.field hv₁ htv hf₁ hr
        have htw₁ := field_typ htv hf₁ hr
        rcases ihp hw₁ htw₁ hjw (fun _ => rfl) (fun h => by cases h) with
          ⟨hp₁, hp₂⟩ | ⟨δp₁, δp₂, hp₁, hp₂, hδp, hvp₁, hvp₂⟩
        · exact .inl ⟨by simp [Flick.matchP, hf₁, hp₁], by simp [Flick.matchP, hf₂, hp₂]⟩
        · refine .inr ⟨δp₁ ++ δr₁, δp₂ ++ δr₂, ?_, ?_, all2_append hδp hδr, ?_, ?_⟩
          · simp [Flick.matchP, hf₁, hp₁, hr₁]
          · simp [Flick.matchP, hf₂, hp₂, hr₂]
          · intro w hw; rcases List.mem_append.mp hw with h | h <;> first | exact hvp₁ w h | exact hvr₁ w h
          · intro w hw; rcases List.mem_append.mp hw with h | h <;> first | exact hvp₂ w h | exact hvr₂ w h
  | or _ _ ihp ihq =>
    intro _ v₁ v₂ hv₁ htv hj ht hk
    rcases ihp hv₁ htv hj ht hk with ⟨hp₁, hp₂⟩ | ⟨δp₁, δp₂, hp₁, hp₂, hδp, hvp₁, hvp₂⟩
    · rcases ihq hv₁ htv hj ht hk with ⟨hq₁, hq₂⟩ | ⟨δq₁, δq₂, hq₁, hq₂, hδq, hvq₁, hvq₂⟩
      · exact .inl ⟨by simp [Flick.matchP, hp₁, hq₁], by simp [Flick.matchP, hp₂, hq₂]⟩
      · exact .inr ⟨δq₁, δq₂, by simp [Flick.matchP, hp₁, hq₁], by simp [Flick.matchP, hp₂, hq₂], hδq, hvq₁, hvq₂⟩
    · exact .inr ⟨δp₁, δp₂, by simp [Flick.matchP, hp₁], by simp [Flick.matchP, hp₂], hδp, hvp₁, hvp₂⟩
  | @err _ T₁ _ _ hp _ ih =>
    intro _ v₁ v₂ hv₁ htv hj ht _
    obtain rfl := ht rfl
    obtain ⟨K, k, ts, T₀, us, hK, _, hres, hm_head⟩ := hp.spine rfl
    by_cases hvk : v₁.head = .ctor K
    · obtain ⟨U, E, htU, hU, _⟩ := Typ.errors_value_inv hv₁ htv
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
      exact ih hv₁ (htU.valueAny hv₁ .pure) hj (fun h => by cases h)
        (fun _ => ⟨by rw [Ty.kind_of_hd hU]; decide, .inl rfl⟩)
    · have hvk₂ : v₂.head ≠ .ctor K := fun h => hvk (hj.head_ctor_left hv₁ h)
      refine .inl ⟨?_, ?_⟩
      · cases hm₁ : Flick.matchP _ v₁ with | none => rfl | some δ₁ => exact (hvk (hm_head v₁ δ₁ hm₁)).elim
      · cases hm₂ : Flick.matchP _ v₂ with | none => rfl | some δ₂ => exact (hvk₂ (hm_head v₂ δ₂ hm₂)).elim
  | @app p₁ _ t₀ _ q₁ _ hp _ ihp ihq =>
    intro t' v₁ v₂ hv₁ htv hj _ hk
    obtain ⟨hk7, hres⟩ := hk rfl
    cases v₁ with
    | app f₁ e₁ =>
      obtain ⟨f₂, e₂, rfl, hjf, hja⟩ := hj.app_right_of_val hv₁
      have hfa₁ : Value f₁ ∧ Value e₁ := by
        cases hv₁ with
        | ctorApp hf _ he => exact ⟨hf, he⟩
        | constApp _ he => exact ⟨.const, he⟩
      obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hp.spine rfl
      simp only [Ty.res] at hr
      obtain ⟨ws, hw1, hww⟩ := hres.tcon hr
      obtain ⟨_, _, _, _, hf, he, _, hT⟩ :=
        htv.app_type f₁ e₁ t' .pure rfl rfl (Ty.not_all_of_res_tcon hw1) hk7
      obtain ⟨ws₀, hres', hw0⟩ := hT.res_tcon' hw1
      rcases ihp hfa₁.1 hf hjf (fun h => by cases h)
          (fun _ => ⟨by simp [Ty.kind], .inr ⟨_, _, _, hr, hres', hw0.trans hww⟩⟩) with
        ⟨hp₁, hp₂⟩ | ⟨δp₁, δp₂, hp₁, hp₂, hδp, hvp₁, hvp₂⟩
      · exact .inl ⟨by simp [Flick.matchP, hp₁], by simp [Flick.matchP, hp₂]⟩
      · obtain ⟨⟨Z, hZ, hs⟩, _⟩ := hp.typ_match hfa₁.1 hf hp₁ (fun h => by cases h)
          (fun _ => ⟨by simp [Ty.kind], .inr ⟨_, _, _, hr, hres', hw0.trans hww⟩⟩)
        obtain ⟨_, _, _, _, h, la, Z', lt, hs'⟩ := hs.arrow_step hZ
        cases h
        rcases ihq hfa₁.2 (he.sub ⟨la, Stage.le_refl _⟩) hja (fun _ => rfl) (fun h => by cases h) with
          ⟨hq₁, hq₂⟩ | ⟨δq₁, δq₂, hq₁, hq₂, hδq, hvq₁, hvq₂⟩
        · exact .inl ⟨by simp [Flick.matchP, hp₁, hq₁], by simp [Flick.matchP, hp₂, hq₂]⟩
        · refine .inr ⟨δp₁ ++ δq₁, δp₂ ++ δq₂, ?_, ?_, all2_append hδp hδq, ?_, ?_⟩
          · simp [Flick.matchP, hp₁, hq₁]
          · simp [Flick.matchP, hp₂, hq₂]
          · intro w hw; rcases List.mem_append.mp hw with h | h <;> first | exact hvp₁ w h | exact hvq₁ w h
          · intro w hw; rcases List.mem_append.mp hw with h | h <;> first | exact hvp₂ w h | exact hvq₂ w h
    | _ =>
      cases v₂ with
      | app f₂ e₂ =>
        obtain ⟨f₁, e₁, he, _, _⟩ := hj.app_left_of_val hv₁
        cases he
      | _ => exact .inl ⟨rfl, rfl⟩

theorem patTy_matchP_join {v Ψ Θ p a Δ v₁ v₂}
    (hp : PatTy S true p a Δ) (hv₁ : Value v₁) (htv : Typ S Ψ Θ [] v₁ (.ex a .pure))
    (hj : JoinTm v v₁ v₂) :
    (Flick.matchP p v₁ = none ∧ Flick.matchP p v₂ = none) ∨
    (∃ δ₁ δ₂, Flick.matchP p v₁ = some δ₁ ∧ Flick.matchP p v₂ = some δ₂ ∧
      All2 (JoinTm v) δ₁ δ₂ ∧ (∀ w ∈ δ₁, Value w) ∧ (∀ w ∈ δ₂, Value w)) :=
  patTy_matchP_join_aux hp hv₁ htv hj (fun _ => rfl) (fun h => by cases h)


end PureJoin

end Flick.Equiv
