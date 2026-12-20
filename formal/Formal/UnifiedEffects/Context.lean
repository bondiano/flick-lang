import Formal.UnifiedEffects.Inversions

/-!
# Evaluation context refilling lemmas (`UnifiedEffects`)
-/

namespace Flick.UnifiedEffects

variable {G : USig}

/-- Replacing `x` with `x'` inside a single frame `F` preserves typing when `x`
requires unhandled user service `S` and `x'` is well-typed whenever `ri ⊆ ψ.svc`. -/
private theorem frame_refill_perform {Ψ S ri} {F : UFrame} {x x' t φ}
    (hneeds : ∀ t₁ φ₁, UTyp G Ψ [] x t₁ φ₁ → φ₁.svc (.tag (.svc S)))
    (hrep : ∀ t₁ φ₁, Row.Sub ri φ₁.svc → UTyp G Ψ [] x t₁ φ₁ → UTyp G Ψ [] x' t₁ φ₁)
    (hri : Row.Sub ri φ.svc)
    (h : UTyp G Ψ [] (F.plug x) t φ) :
    UTyp G Ψ [] (F.plug x') t φ := by
  cases F with
  | appL e =>
    obtain ⟨a, φf, b, hle, hf, he, hst⟩ := inv_app h
    exact .sub (.app (hrep _ _ hri hf) he hst) hle (Stage.le_refl _)
  | appR f =>
    obtain ⟨a, φf, b, hle, hf, he, hst⟩ := inv_app h
    exact .sub (.app hf (hrep _ _ hri he) hst) hle (Stage.le_refl _)
  | let_ b =>
    obtain ⟨a, he, hb⟩ := inv_let h
    exact .let_ (hrep _ _ hri he) hb
  | letGen b =>
    obtain ⟨s, he, _⟩ := inv_letGen h
    exact False.elim (hneeds _ _ (he UTy.tvar Row.var))
  | refMake =>
    obtain ⟨a, hle, he, hs⟩ := inv_refMake h
    exact .sub (.refMake (hrep _ _ hri he) hs) hle (Stage.le_refl _)
  | refGet =>
    obtain ⟨a, hle, he, hs⟩ := inv_refGet h
    exact .sub (.refGet (hrep _ _ hri he) hs) hle (Stage.le_refl _)
  | refSetL v =>
    obtain ⟨a, hle, hr, hv, hs⟩ := inv_refSet h
    exact .sub (.refSet (hrep _ _ hri hr) hv hs) hle (Stage.le_refl _)
  | refSetR r =>
    obtain ⟨a, hle, hr, hv, hs⟩ := inv_refSet h
    exact .sub (.refSet hr (hrep _ _ hri hv) hs) hle (Stage.le_refl _)
  | await =>
    obtain ⟨r, er, a, hle, he, hst⟩ := inv_await h
    exact .sub (.await (hrep _ _ hri he) hst) hle (Stage.le_refl _)
  | force =>
    obtain ⟨r, er, a, hle, he, hs, hst⟩ := inv_force h
    exact .sub (.force (hrep _ _ hri he) hs hst) hle (Stage.le_refl _)
  | settle n =>
    obtain ⟨r, er, a, hn, hle, he, hs, her⟩ := inv_settle h
    exact .sub (.settle hn (hrep _ _ hri he) hs her) hle (Stage.le_refl _)
  | raise E =>
    obtain ⟨a, hE, he, her⟩ := inv_raise h
    exact .raise hE (hrep _ _ hri he) her
  | try_ E hnd =>
    obtain ⟨a, hE, hb, hh⟩ := inv_try h
    exact .try_ hE (hrep _ _ hri hb) hh
  | perform S' =>
    obtain ⟨a, b, hS', hle, he, hs⟩ := inv_perform h
    exact .sub (.perform hS' (hrep _ _ hri he) hs) hle (Stage.le_refl _)
  | provideImpl S' body =>
    obtain ⟨a, b, ri', hS', hi, hri', hb⟩ := inv_provide h
    exact .provide hS' (hrep _ _ hri hi) hri' hb
  | provideBody S' impl =>
    obtain ⟨a, b, ri', hS', hi, hri', hb⟩ := inv_provide h
    exact .provide hS' hi hri' (hrep _ _ (Row.sub_trans hri (Row.sub_union_right _ _)) hb)
  | hostOp =>
    obtain ⟨hle, he, hio⟩ := inv_hostOp h
    exact .sub (.hostOp (hrep _ _ hri he) hio) hle (Stage.le_refl _)
  | layerSucceed S' =>
    obtain ⟨a, b, ri', hS', hle, hi, hio⟩ := inv_layerSucceed h
    exact .sub (.layerSucceed hS' (hrep _ _ hri hi) hio) hle (Stage.le_refl _)
  | provideLayer body =>
    obtain ⟨S', a, b, ri', hS', hl, hri', hb⟩ := inv_provideLayer h
    exact .provideLayer hS' (hrep _ _ hri hl) hri' hb

theorem ctx_replace_perform {Ψ E S a b ri impl v t φ}
    (hS : G.svcOp S = some (a, b))
    (hnh : ∀ F ∈ E, F.handles S = false)
    (himpl : UTyp G Ψ [] impl (.arrow a ⟨ri, Row.none⟩ b) Stage.pure)
    (hri : Row.Sub ri φ.svc)
    (h : UTyp G Ψ [] (plugE E (.perform S v)) t φ) :
    UTyp G Ψ [] (plugE E (.app impl v)) t φ := by
  have aux : ∀ (E : List UFrame) (x x' : UTm),
      (∀ F ∈ E, F.handles S = false) →
      (∀ t₁ φ₁, UTyp G Ψ [] x t₁ φ₁ → φ₁.svc (.tag (.svc S))) →
      (∀ t₁ φ₁, Row.Sub ri φ₁.svc → UTyp G Ψ [] x t₁ φ₁ → UTyp G Ψ [] x' t₁ φ₁) →
      UTyp G Ψ [] (plugE E x) t φ →
      UTyp G Ψ [] (plugE E x') t φ := by
    intro E
    induction E with
    | nil => intro x x' _ _ hrep hx; exact hrep t φ hri hx
    | cons F E ih =>
      intro x x' hnh' hneeds hrep hx
      have hFnh : F.handles S = false := hnh' F List.mem_cons_self
      have hEnh : ∀ G' ∈ E, G'.handles S = false := fun G' hG => hnh' G' (List.mem_cons_of_mem F hG)
      refine ih (F.plug x) (F.plug x') hEnh ?_ ?_ hx
      · intro t₁ φ₁ hF
        obtain ⟨_, _, hx', _, hsvc⟩ := frame_decompose hF
        exact hsvc S hFnh (hneeds _ _ hx')
      · intro t₁ φ₁ hri₁ hF
        exact frame_refill_perform hneeds hrep hri₁ hF
  refine aux E (.perform S v) (.app impl v) hnh ?_ ?_ h
  · intro t₁ φ₁ hp
    obtain ⟨_, _, _, _, _, hs⟩ := inv_perform hp
    exact hs _ rfl
  · intro t₁ φ₁ hri₁ hp
    obtain ⟨a', b', hS', hle, hv, _⟩ := inv_perform hp
    rw [hS] at hS'; cases hS'
    exact .sub (.app (.sub himpl .refl (Stage.pure_le _)) hv ⟨hri₁, Row.none_sub _⟩)
      hle (Stage.le_refl _)

/-- Refilling any context (including `letGen`) when `x ↦ x'` preserves typing
at every `(t₁, φ₁)` with no store growth (`X = []`). -/
theorem ctx_refill_pure {Ψ E x x' t φ}
    (hrep : ∀ t₁ φ₁, UTyp G Ψ [] x t₁ φ₁ → UTyp G Ψ [] x' t₁ φ₁)
    (h : UTyp G Ψ [] (plugE E x) t φ) :
    UTyp G Ψ [] (plugE E x') t φ := by
  induction E generalizing x x' with
  | nil => exact hrep t φ h
  | cons F E ih =>
    refine ih (x := F.plug x) (x' := F.plug x') ?_ h
    intro t₁ φ₁ hF
    cases F with
    | appL e => obtain ⟨_, _, _, hle, hf, he, hst⟩ := inv_app hF; exact .sub (.app (hrep _ _ hf) he hst) hle (Stage.le_refl _)
    | appR f => obtain ⟨_, _, _, hle, hf, he, hst⟩ := inv_app hF; exact .sub (.app hf (hrep _ _ he) hst) hle (Stage.le_refl _)
    | let_ b => obtain ⟨_, he, hb⟩ := inv_let hF; exact .let_ (hrep _ _ he) hb
    | letGen b => obtain ⟨s, he, hb⟩ := inv_letGen hF; exact .letGen (fun σt σr => hrep _ _ (he σt σr)) hb
    | refMake => obtain ⟨_, hle, he, hs⟩ := inv_refMake hF; exact .sub (.refMake (hrep _ _ he) hs) hle (Stage.le_refl _)
    | refGet => obtain ⟨_, hle, he, hs⟩ := inv_refGet hF; exact .sub (.refGet (hrep _ _ he) hs) hle (Stage.le_refl _)
    | refSetL v => obtain ⟨_, hle, hr, hv, hs⟩ := inv_refSet hF; exact .sub (.refSet (hrep _ _ hr) hv hs) hle (Stage.le_refl _)
    | refSetR r => obtain ⟨_, hle, hr, hv, hs⟩ := inv_refSet hF; exact .sub (.refSet hr (hrep _ _ hv) hs) hle (Stage.le_refl _)
    | await => obtain ⟨_, _, _, hle, he, hst⟩ := inv_await hF; exact .sub (.await (hrep _ _ he) hst) hle (Stage.le_refl _)
    | force => obtain ⟨_, _, _, hle, he, hs, hst⟩ := inv_force hF; exact .sub (.force (hrep _ _ he) hs hst) hle (Stage.le_refl _)
    | settle n => obtain ⟨_, _, _, hn, hle, he, hs, her⟩ := inv_settle hF; exact .sub (.settle hn (hrep _ _ he) hs her) hle (Stage.le_refl _)
    | raise E => obtain ⟨_, hE, he, her⟩ := inv_raise hF; exact .raise hE (hrep _ _ he) her
    | try_ E hnd => obtain ⟨_, hE, hb, hh⟩ := inv_try hF; exact .try_ hE (hrep _ _ hb) hh
    | perform S => obtain ⟨_, _, hS, hle, he, hs⟩ := inv_perform hF; exact .sub (.perform hS (hrep _ _ he) hs) hle (Stage.le_refl _)
    | provideImpl S body => obtain ⟨_, _, _, hS, hi, hri, hb⟩ := inv_provide hF; exact .provide hS (hrep _ _ hi) hri hb
    | provideBody S impl => obtain ⟨_, _, _, hS, hi, hri, hb⟩ := inv_provide hF; exact .provide hS hi hri (hrep _ _ hb)
    | hostOp => obtain ⟨hle, he, hio⟩ := inv_hostOp hF; exact .sub (.hostOp (hrep _ _ he) hio) hle (Stage.le_refl _)
    | layerSucceed S => obtain ⟨_, _, _, hS, hle, hi, hio⟩ := inv_layerSucceed hF; exact .sub (.layerSucceed hS (hrep _ _ hi) hio) hle (Stage.le_refl _)
    | provideLayer body => obtain ⟨_, _, _, _, hS, hl, hri, hb⟩ := inv_provideLayer hF; exact .provideLayer hS (hrep _ _ hl) hri hb

/-- Refilling any context for an impure step (requiring a sealed tag
`tg ∈ {alloc, state, io}` and possibly extending the store with `X`). -/
theorem ctx_refill_impure {Ψ E x x' t φ} {P : List CellTy → Prop} {tg : EffTag}
    (hseal : tg.sealed = true)
    (hneeds : ∀ t₁ φ₁, UTyp G Ψ [] x t₁ φ₁ → φ₁.svc (.tag tg))
    (hrep : ∀ t₁ φ₁, UTyp G Ψ [] x t₁ φ₁ → ∃ X, P X ∧ UTyp G (Ψ ++ X) [] x' t₁ φ₁)
    (h : UTyp G Ψ [] (plugE E x) t φ) :
    ∃ X, P X ∧ UTyp G (Ψ ++ X) [] (plugE E x') t φ := by
  induction E generalizing x x' with
  | nil => exact hrep t φ h
  | cons F E ih =>
    refine ih (x := F.plug x) (x' := F.plug x') ?_ ?_ h
    · intro t₁ φ₁ hF
      obtain ⟨_, _, hx', hst, _⟩ := frame_decompose hF
      exact hst tg hseal (hneeds _ _ hx')
    · intro t₁ φ₁ hF
      cases F with
      | appL e =>
        obtain ⟨_, _, _, hle, hf, he, hst⟩ := inv_app hF
        obtain ⟨X, hP, hf'⟩ := hrep _ _ hf
        exact ⟨X, hP, .sub (.app hf' (he.weaken_store X) hst) hle (Stage.le_refl _)⟩
      | appR f =>
        obtain ⟨_, _, _, hle, hf, he, hst⟩ := inv_app hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .sub (.app (hf.weaken_store X) he' hst) hle (Stage.le_refl _)⟩
      | let_ b =>
        obtain ⟨_, he, hb⟩ := inv_let hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .let_ he' (hb.weaken_store X)⟩
      | letGen b =>
        obtain ⟨s, he, _⟩ := inv_letGen hF
        exact False.elim (hneeds _ _ (he UTy.tvar Row.var))
      | refMake =>
        obtain ⟨_, hle, he, hs⟩ := inv_refMake hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .sub (.refMake he' hs) hle (Stage.le_refl _)⟩
      | refGet =>
        obtain ⟨_, hle, he, hs⟩ := inv_refGet hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .sub (.refGet he' hs) hle (Stage.le_refl _)⟩
      | refSetL v =>
        obtain ⟨_, hle, hr, hv, hs⟩ := inv_refSet hF
        obtain ⟨X, hP, hr'⟩ := hrep _ _ hr
        exact ⟨X, hP, .sub (.refSet hr' (hv.weaken_store X) hs) hle (Stage.le_refl _)⟩
      | refSetR r =>
        obtain ⟨_, hle, hr, hv, hs⟩ := inv_refSet hF
        obtain ⟨X, hP, hv'⟩ := hrep _ _ hv
        exact ⟨X, hP, .sub (.refSet (hr.weaken_store X) hv' hs) hle (Stage.le_refl _)⟩
      | await =>
        obtain ⟨_, _, _, hle, he, hst⟩ := inv_await hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .sub (.await he' hst) hle (Stage.le_refl _)⟩
      | force =>
        obtain ⟨_, _, _, hle, he, hs, hst⟩ := inv_force hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .sub (.force he' hs hst) hle (Stage.le_refl _)⟩
      | settle n =>
        obtain ⟨_, _, _, hn, hle, he, hs, her⟩ := inv_settle hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        have hn' : (Ψ ++ X)[n]? = some _ := List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1 ▸ hn
        exact ⟨X, hP, .sub (.settle hn' he' hs her) hle (Stage.le_refl _)⟩
      | raise E =>
        obtain ⟨_, hE, he, her⟩ := inv_raise hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .raise hE he' her⟩
      | try_ E hnd =>
        obtain ⟨_, hE, hb, hh⟩ := inv_try hF
        obtain ⟨X, hP, hb'⟩ := hrep _ _ hb
        exact ⟨X, hP, .try_ hE hb' (hh.weaken_store X)⟩
      | perform S =>
        obtain ⟨_, _, hS, hle, he, hs⟩ := inv_perform hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .sub (.perform hS he' hs) hle (Stage.le_refl _)⟩
      | provideImpl S body =>
        obtain ⟨_, _, _, hS, hi, hri, hb⟩ := inv_provide hF
        obtain ⟨X, hP, hi'⟩ := hrep _ _ hi
        exact ⟨X, hP, .provide hS hi' hri (hb.weaken_store X)⟩
      | provideBody S impl =>
        obtain ⟨_, _, _, hS, hi, hri, hb⟩ := inv_provide hF
        obtain ⟨X, hP, hb'⟩ := hrep _ _ hb
        exact ⟨X, hP, .provide hS (hi.weaken_store X) hri hb'⟩
      | hostOp =>
        obtain ⟨hle, he, hio⟩ := inv_hostOp hF
        obtain ⟨X, hP, he'⟩ := hrep _ _ he
        exact ⟨X, hP, .sub (.hostOp he' hio) hle (Stage.le_refl _)⟩
      | layerSucceed S =>
        obtain ⟨_, _, _, hS, hle, hi, hio⟩ := inv_layerSucceed hF
        obtain ⟨X, hP, hi'⟩ := hrep _ _ hi
        exact ⟨X, hP, .sub (.layerSucceed hS hi' hio) hle (Stage.le_refl _)⟩
      | provideLayer body =>
        obtain ⟨_, _, _, _, hS, hl, hri, hb⟩ := inv_provideLayer hF
        obtain ⟨X, hP, hl'⟩ := hrep _ _ hl
        exact ⟨X, hP, .provideLayer hS hl' hri (hb.weaken_store X)⟩

end Flick.UnifiedEffects
