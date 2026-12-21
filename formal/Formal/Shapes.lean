import Formal.ConstantShape

/-!
# Kinds of types and shapes of values
-/

namespace Flick

variable {S : Sig}

theorem Shp.le {a b : Ty} {e : Tm}
    (h : LeLive S a b) (hs : Shp S true a e) : Shp S true b e := by
  induction h generalizing e with
  | refl => exact hs
  | equiv he => exact hs.equiv he
  | arrow | eff => exact .hidden (by simp [Ty.Opaque, Ty.hd])
  | rcons _ _ _ ih₁ ih₂ =>
    cases hs with
    | hidden ho => simp [Ty.Opaque, Ty.hd] at ho
    | rcons h₁ h₂ => exact .rcons (ih₁ h₁) (ih₂ h₂)
    | adt _ _ hT => simp [Ty.hd] at hT
  | hide hi hl heq hsub ha hb =>
    cases hs with
    | hidden ho =>
      subst ha; subst hb
      exact .hidden (by rw [Ty.Opaque, Ty.tcon_hd] at ho ⊢; exact ho)
    | adt hU hUh hTh hB =>
      subst ha; subst hb
      exact .adt hU hUh (by rw [Ty.tcon_hd] at hTh ⊢; exact hTh)
        fun K hK => Sig.builds_vary (.of_hide hi hl heq hsub) (hB K hK)
    | lit | rnil | rcons | err | errOpen =>
      have := congrArg Ty.kind ha
      rw [Ty.tcon_kind'] at this
      simp [Ty.kind] at this
  | data hl hr hp hn hi ha hb =>
    cases hs with
    | hidden ho =>
      subst ha; subst hb
      exact .hidden (by rw [Ty.Opaque, Ty.tcon_hd] at ho ⊢; exact ho)
    | adt hU hUh hTh hB =>
      subst ha; subst hb
      exact .adt hU hUh (by rw [Ty.tcon_hd] at hTh ⊢; exact hTh)
        fun K hK => Sig.builds_vary ⟨hl, hr, hp, hn, hi⟩ (hB K hK)
    | lit | rnil | rcons | err | errOpen =>
      have := congrArg Ty.kind ha
      rw [Ty.tcon_kind'] at this
      simp [Ty.kind] at this
  | dict => exact .hidden (by simp [Ty.Opaque, Ty.hd])

theorem Ty.arrows_kind (ts : List Ty) (T : Name) (us : List Ty) :
    (Ty.arrows ts (.tcon T us)).kind = 1 ∨ (Ty.arrows ts (.tcon T us)).kind = 3 := by
  cases ts with
  | nil => exact .inr (Ty.tcon_kind T us)
  | cons => exact .inl rfl

theorem Shp.ctor_instR {ts : List Ty} {T₀ : Name} {rs us : List Ty} :
    (Ty.arrows ts (.tcon T₀ rs)).substT (instT us) = Sig.ctorTyR ts T₀ rs us := by
  simp only [Ty.arrows_substT, Ty.tcon_substT, Sig.ctorTyR]

theorem Shp.ctor_inst {k ts T₀} {us : List Ty} (hk : us.length = k) :
    (Ty.arrows ts (.tcon T₀ (idTs k))).substT (instT us) = Sig.ctorTy ts T₀ us := by
  have : (idTs k).map (Ty.substT (instT us)) = us := by
    apply List.ext_getElem (by simp [idTs, hk])
    intro i h₁ h₂
    simp [idTs, Ty.substT, instT, h₂]
  simp only [Ty.arrows_substT, Ty.tcon_substT, Sig.ctorTy, this]

theorem Shp.false_arrows {U e} (h : Shp S false U e) :
    ∃ K k ts T ts', e.head = .ctor K ∧ S.ctor K = some (k, ts, T) ∧
      U = .arrows ts' (.tcon T (S.res K)) := by
  generalize hf : false = fl at h
  induction h with
  | head hK => exact ⟨_, _, _, _, _, rfl, hK, rfl⟩
  | app _ _ ih _ =>
    obtain ⟨K, k, ts, T, ts', hh, hK, hU⟩ := ih hf
    cases ts' with
    | nil => exact absurd hU.symm (Ty.tcon_not_arrow _ _ _ _ _ _)
    | cons a ts' => cases hU; exact ⟨K, k, ts, T, ts', hh, hK, rfl⟩
  | _ => cases hf

theorem Sig.res_congr {K k ts T} (hK : S.ctor K = some (k, ts, T)) {ρ ρ' : Atom → Ty}
    (h : ∀ i, i < k → ρ (.v i) = ρ' (.v i)) :
    (S.res K).map (Ty.substT ρ) = (S.res K).map (Ty.substT ρ') := by
  let σ : Atom → Ty := fun a => match a with
    | .v i => if i < k then .tvar i else .rnil
    | _ => .rnil
  have hσ := S.res_closed K k ts T σ hK fun i hi => by simp [σ, hi]
  rw [← hσ]; simp only [List.map_map, Function.comp_def, Ty.substT_comp]
  congr 1; funext x; apply Ty.substT_congr; intro a
  cases a with
  | v i => by_cases hi : i < k <;> simp [σ, hi, Ty.substT, h i]
  | r p => simp [σ, Ty.substT]
  | o => simp [σ, Ty.substT]

/-- A constructor builds each of its instances. -/
theorem Sig.builds_inst {K k ts T} (hK : S.ctor K = some (k, ts, T)) (us : List Ty) :
    S.Builds K (Ty.tcon T ((S.res K).map (Ty.substT (instT us)))) := by
  intro k' ts' T' _ hK' _ _
  rw [hK] at hK'; cases hK'
  have hl : ((List.range k).map fun i => instT us (.v i)).length = k := by simp
  have hres : (S.res K).map (Ty.substT (instT ((List.range k).map fun i => instT us (.v i)))) =
      (S.res K).map (Ty.substT (instT us)) :=
    Sig.res_congr hK fun i hi => by simp [instT, hi]
  refine ⟨instT ((List.range k).map fun i => instT us (.v i)), ?_⟩
  rw [Ty.up_substT _ k _ hl, Ty.tcon_substT, hres]
  exact .refl

theorem Shp.full_of {U T e} {us : List Ty} (h : Shp S false U e) (hl : LeLive S (U.substT (instT us)) T) :
    Shp S true T e := by
  obtain ⟨K, _, _, T₀, ts', hh, hK, rfl⟩ := h.false_arrows
  cases ts' with
  | nil =>
    simp only [Ty.arrows, Ty.tcon_substT] at hl
    have hB := Sig.builds_inst hK us
    have key : ∀ X, LeLive S X T →
        X = Ty.tcon T₀ ((S.res K).map (Ty.substT (instT us))) → Shp S true T e := by
      intro X hl hX
      cases hl with
      | refl =>
        subst hX
        refine .adt h (Ty.tcon_hd _ _) (Ty.tcon_hd _ _) fun K' hh' => ?_
        rw [hh] at hh'; cases hh'
        exact hB
      | equiv he =>
        subst hX
        have hs : Shp S true (Ty.tcon T₀ ((S.res K).map (Ty.substT (instT us)))) e :=
          .adt h (Ty.tcon_hd _ _) (Ty.tcon_hd _ _) fun K' hh' => by
            rw [hh] at hh'; cases hh'; exact hB
        exact hs.equiv he
      | arrow => exact absurd hX Ty.arrow_ne_tcon
      | eff => exact absurd hX Ty.eff_ne_tcon
      | rcons => exact absurd hX Ty.rcons_ne_tcon
      | dict => exact absurd hX Ty.dict_ne_tcon
      | hide hi hlen heq hsub ha hb =>
        obtain ⟨rfl, rfl⟩ := Ty.tcon_eq (ha.symm.trans hX)
        subst hb
        refine .adt h (Ty.tcon_hd _ _) (Ty.tcon_hd _ _) fun K' hh' => ?_
        rw [hh] at hh'; cases hh'
        exact Sig.builds_vary (.of_hide hi hlen heq hsub) hB
      | data hlen hr hp hn hi ha hb =>
        obtain ⟨rfl, rfl⟩ := Ty.tcon_eq (ha.symm.trans hX)
        subst hb
        refine .adt h (Ty.tcon_hd _ _) (Ty.tcon_hd _ _) fun K' hh' => ?_
        rw [hh] at hh'; cases hh'
        exact Sig.builds_vary ⟨hlen, hr, hp, hn, hi⟩ hB
    exact key _ hl rfl
  | cons _ _ => exact .hidden (hl.opaque (by simp [Ty.arrows, Ty.Opaque, Ty.hd]))

/-- The spine clause of `Typ.shape`: a constructor spine has the shape of its
declaration, at an instance below its type, or is an error at `Errors ε`. -/
def SpineShp (S : Sig) (Ψ : List Ty) (Θ : Facts) (Γ : List Scheme) (e : Tm) (T : Ty)
    (φ : Stage) : Prop :=
  (∃ U us, LeLive S (U.substT (instT us)) T ∧ Shp S false U e) ∨
    ∃ ε E U, T = .errors ε ∧ U.hd = .adt E ∧ Shp S true U e ∧
      Typ S Ψ Θ Γ e (.ex U φ) ∧ Row.Sub (Row.err E U) ε.asRow

theorem SpineShp.equiv {Ψ Θ Γ e a b φ} (h : SpineShp S Ψ Θ Γ e a φ)
    (he : Ty.Equiv a b) : SpineShp S Ψ Θ Γ e b φ := by
  rcases h with ⟨U, us, hl, hs⟩ | ⟨ε, E, U, ha, hU, hs, ht, hr⟩
  · exact .inl ⟨U, us, hl.trans (.equiv he), hs⟩
  · rw [ha] at he
    obtain ⟨ε', rfl, hε⟩ := he.symm.errors_right
    exact .inr ⟨ε', E, U, rfl, hU, hs, ht, by rw [hε.asRow]; exact hr⟩

/-- A binary constant applied once has an opaque type: a function, or a lease. -/
theorem Typ.constRes_opaque {Ψ Θ Γ c a ψ t C φ}
    (h : Typ S Ψ Θ Γ (.const c) (.ex (.arrow a ψ t C) φ)) (hc : c.arity = 2) : t.Opaque := by
  by_cases hl : c = .leaseOf
  · subst hl; exact h.leaseArrow_opaque _ _ _ _ _ rfl rfl
  · refine Ty.opaque_of_kind ?_
    rw [h.constArrow_kind _ _ _ _ _ _ rfl hc rfl]
    cases c <;> first | rfl | exact (hl rfl).elim

theorem Typ.shape {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) : Value e → ∀ {T φ}, J = .ex T φ →
    Shp S true T e ∧
      (∀ K, e.head = .ctor K → ¬ T.isAll → T.kind ≠ 17 → SpineShp S Ψ Θ Γ e T φ) := by
  induction h with
  | conv _ he ih =>
    intro hv _ _ hJ; cases hJ
    obtain ⟨hs, hsp⟩ := ih hv rfl
    exact ⟨hs.equiv he, fun K hK hA hk =>
      (hsp K hK (fun h => hA (he.isAll.mp h)) (by rw [he.kind]; exact hk)).equiv he⟩
  | lam _ _ hT | fix _ _ hT | task _ _ _ hT | perform _ _ hT | kont _ _ hT | drec _ _ _ _ hT =>
    intro _ _ _ hJ; cases hJ
    exact ⟨.hidden (hT.opaque (by simp [Ty.Opaque, Ty.hd])), by simp [Tm.head]⟩
  | const _ hT =>
    intro _ _ _ hJ; cases hJ
    exact ⟨.hidden (Ty.opaque_of_kind (by rw [← hT.kind]; exact Const.ty_kind _ _)),
      by simp [Tm.head]⟩
  | loc | lazyLoc | cap | own =>
    intro _ _ _ hJ; cases hJ; exact ⟨.hidden (by simp [Ty.Opaque, Ty.hd]), by simp [Tm.head]⟩
  | lit => intro _ _ _ hJ; cases hJ; exact ⟨.lit, by simp [Tm.head]⟩
  | rnil => intro _ _ _ hJ; cases hJ; exact ⟨.rnil, by simp [Tm.head]⟩
  | rcons _ _ _ _ ih₁ ih₂ =>
    intro hv _ _ hJ; cases hJ
    cases hv with
    | rcons hv₁ hv₂ => exact ⟨.rcons (ih₁ hv₁ rfl).1 (ih₂ hv₂ rfl).1, by simp [Tm.head]⟩
  | ctor hK hk _ hT =>
    intro _ _ _ hJ; cases hJ
    have hh := Shp.head (S := S) hK
    exact ⟨hh.full_of (by rw [Shp.ctor_instR]; exact hT),
      fun _ _ _ _ => .inl ⟨_, _, by rw [Shp.ctor_instR]; exact hT, hh⟩⟩
  | allI =>
    intro _ _ _ hJ; cases hJ
    exact ⟨.hidden (by simp [Ty.Opaque, Ty.hd]), fun _ _ h => (h trivial).elim⟩
  | errVal h' hU hE ih =>
    intro hv _ _ hJ; cases hJ
    refine ⟨.err (ih hv rfl).1 hU ⟨_, hE _ (.inl rfl)⟩,
      fun K hK _ _ => .inr ⟨_, _, _, rfl, hU, (ih hv rfl).1, h', hE⟩⟩
  | funcRef =>
    intro _ _ _ hJ; cases hJ
    exact ⟨.hidden (by simp [Ty.Opaque, Ty.hd]), fun _ _ _ hk => (hk rfl).elim⟩
  | app hf _ _ hT ih₁ ih₂ =>
    intro hv _ _ hJ; cases hJ
    cases hv with
    | ctorApp hvf hK hve =>
      rcases (ih₁ hvf rfl).2 _ hK (by simp [Ty.isAll]) (by simp [Ty.kind]) with
        ⟨U, us, hU, hs⟩ | ⟨_, _, _, h, _⟩
      · obtain ⟨_, _, _, T₀, ts', _, _, hU'⟩ := hs.false_arrows
        subst hU'
        cases ts' with
        | nil =>
          simp only [Ty.arrows, Ty.tcon_substT] at hU
          have := hU.kind
          rw [Ty.tcon_kind] at this; cases this
        | cons g ts'' =>
          simp only [Ty.arrows, Ty.substT, Caps.none_substT] at hU
          obtain ⟨_, _, _, _, he, la, _, lt, -⟩ := hU.arrow_left
          cases he
          have hfield : Shp S true g _ := Shp.of_substT (Shp.le la (ih₂ hve rfl).1)
          have hs' : Shp S false _ _ := .app hs hfield
          refine ⟨hs'.full_of (us := us) (lt.trans hT),
            fun _ _ _ _ => .inl ⟨_, us, lt.trans hT, hs'⟩⟩
      · cases h
    | constApp hc _ =>
      exact ⟨.hidden (hT.opaque (Typ.constRes_opaque hf hc)), by simp [Tm.head]⟩
  | _ => intro hv _ _ hJ; cases hJ <;> cases hv

end Flick
