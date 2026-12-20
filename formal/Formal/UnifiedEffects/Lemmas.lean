import Formal.UnifiedEffects.Calculus

/-!
# Structural lemmas, inversion, canonical forms, and value typing (`UnifiedEffects`)
-/

namespace Flick.UnifiedEffects

variable {G : USig}

/-! ## Subtyping inversion -/

theorem ULe.inv_base {b : Base} {t : UTy} (h : ULe (.base b) t) : t = .base b := by
  have aux : ∀ {x y : UTy}, ULe x y → x = .base b → y = .base b := by
    intro x y h
    induction h with
    | refl => exact id
    | trans _ _ ih₁ ih₂ => intro hx; exact ih₂ (ih₁ hx)
    | arrow | eff | layer => intro hx; cases hx
  exact aux h rfl

theorem ULe.inv_ref {a : UTy} {t : UTy} (h : ULe (.ref a) t) : t = .ref a := by
  have aux : ∀ {x y : UTy}, ULe x y → x = .ref a → y = .ref a := by
    intro x y h
    induction h with
    | refl => exact id
    | trans _ _ ih₁ ih₂ => intro hx; exact ih₂ (ih₁ hx)
    | arrow | eff | layer => intro hx; cases hx
  exact aux h rfl

theorem ULe.inv_lazy {r e a : _} {t : UTy} (h : ULe (.lazy r e a) t) : t = .lazy r e a := by
  have aux : ∀ {x y : UTy}, ULe x y → x = .lazy r e a → y = .lazy r e a := by
    intro x y h
    induction h with
    | refl => exact id
    | trans _ _ ih₁ ih₂ => intro hx; exact ih₂ (ih₁ hx)
    | arrow | eff | layer => intro hx; cases hx
  exact aux h rfl

theorem ULe.inv_arrow {a₁ b₁ : UTy} {φ₁ : Stage} {t : UTy} (h : ULe (.arrow a₁ φ₁ b₁) t) :
    ∃ a₂ φ₂ b₂, t = .arrow a₂ φ₂ b₂ ∧ ULe a₂ a₁ ∧ φ₁.le φ₂ ∧ ULe b₁ b₂ := by
  generalize heq : UTy.arrow a₁ φ₁ b₁ = x at h
  induction h generalizing a₁ φ₁ b₁ with
  | refl => exact ⟨a₁, φ₁, b₁, heq.symm, .refl, Stage.le_refl _, .refl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨a₂, φ₂, b₂, rfl, ha₁, hφ₁, hb₁⟩ := ih₁ heq
    obtain ⟨a₃, φ₃, b₃, rfl, ha₂, hφ₂, hb₂⟩ := ih₂ rfl
    exact ⟨a₃, φ₃, b₃, rfl, .trans ha₂ ha₁, Stage.le_trans hφ₁ hφ₂, .trans hb₁ hb₂⟩
  | arrow ha hφ hb => cases heq; exact ⟨_, _, _, rfl, ha, hφ, hb⟩
  | eff | layer => cases heq

theorem ULe.inv_eff {r₁ e₁ t₁ : _} {t : UTy} (h : ULe (.eff r₁ e₁ t₁) t) :
    ∃ r₂ e₂ t₂, t = .eff r₂ e₂ t₂ ∧ Row.Sub r₁ r₂ ∧ Row.Sub e₁ e₂ ∧ ULe t₁ t₂ := by
  generalize heq : UTy.eff r₁ e₁ t₁ = x at h
  induction h generalizing r₁ e₁ t₁ with
  | refl => exact ⟨r₁, e₁, t₁, heq.symm, Row.sub_refl _, Row.sub_refl _, .refl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨r₂, e₂, t₂, rfl, hr₁, he₁, ht₁⟩ := ih₁ heq
    obtain ⟨r₃, e₃, t₃, rfl, hr₂, he₂, ht₂⟩ := ih₂ rfl
    exact ⟨r₃, e₃, t₃, rfl, Row.sub_trans hr₁ hr₂, Row.sub_trans he₁ he₂, .trans ht₁ ht₂⟩
  | eff hr he ht => cases heq; exact ⟨_, _, _, rfl, hr, he, ht⟩
  | arrow | layer => cases heq

theorem ULe.inv_layer {ri₁ e₁ ro₁ : _} {t : UTy} (h : ULe (.layer ri₁ e₁ ro₁) t) :
    ∃ ri₂ e₂ ro₂, t = .layer ri₂ e₂ ro₂ ∧ Row.Sub ri₁ ri₂ ∧ Row.Sub e₁ e₂ ∧ Row.Sub ro₂ ro₁ := by
  generalize heq : UTy.layer ri₁ e₁ ro₁ = x at h
  induction h generalizing ri₁ e₁ ro₁ with
  | refl => exact ⟨ri₁, e₁, ro₁, heq.symm, Row.sub_refl _, Row.sub_refl _, Row.sub_refl _⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ri₂, e₂, ro₂, rfl, hri₁, he₁, hro₁⟩ := ih₁ heq
    obtain ⟨ri₃, e₃, ro₃, rfl, hri₂, he₂, hro₂⟩ := ih₂ rfl
    exact ⟨ri₃, e₃, ro₃, rfl, Row.sub_trans hri₁ hri₂, Row.sub_trans he₁ he₂, Row.sub_trans hro₂ hro₁⟩
  | layer hri he hro => cases heq; exact ⟨_, _, _, rfl, hri, he, hro⟩
  | arrow | eff => cases heq

/-! ## Values are pure, store weakening, renaming, substitution -/

theorem UVal.rename {v} {ξ : Nat → Nat} (hv : UVal v) : UVal (v.rename ξ) := by
  induction hv with
  | lit => exact .lit
  | lam => exact .lam
  | loc => exact .loc
  | task => exact .task
  | layerVal _ ih => exact .layerVal ih

theorem UVal.subst {v} {σ : Nat → UTm} (hv : UVal v) : UVal (v.subst σ) := by
  induction hv with
  | lit => exact .lit
  | lam => exact .lam
  | loc => exact .loc
  | task => exact .task
  | layerVal _ ih => exact .layerVal ih

theorem UTyp.value_pure {Ψ Γ v t φ} (hv : UVal v) (h : UTyp G Ψ Γ v t φ) :
    UTyp G Ψ Γ v t Stage.pure := by
  induction h with
  | lit => exact .lit
  | lam hb => exact .lam hb
  | locRef hn => exact .locRef hn
  | locLazy hn => exact .locLazy hn
  | task he => exact .task he
  | layerVal hS hvi hi hio => exact .layerVal hS hvi hi hio
  | sub _ hle _ ih => exact .sub (ih hv) hle (Stage.le_refl _)
  | _ => cases hv

theorem UTyp.weaken_store {Ψ Γ e t φ} (X : List CellTy) (h : UTyp G Ψ Γ e t φ) :
    UTyp G (Ψ ++ X) Γ e t φ := by
  induction h with
  | var hi => exact .var hi
  | lit => exact .lit
  | lam _ ih => exact .lam ih
  | app _ _ hle ihf ihe => exact .app ihf ihe hle
  | let_ _ _ ihe ihb => exact .let_ ihe ihb
  | letGen _ _ ihe ihb => exact .letGen (fun σt σr => ihe σt σr) ihb
  | locRef hn => exact .locRef (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1 ▸ hn)
  | locLazy hn => exact .locLazy (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1 ▸ hn)
  | refMake _ hs ih => exact .refMake ih hs
  | refGet _ hs ih => exact .refGet ih hs
  | refSet _ _ hs ihr ihv => exact .refSet ihr ihv hs
  | task _ ih => exact .task ih
  | await _ hle ih => exact .await ih hle
  | lazy _ hs ih => exact .lazy ih hs
  | force _ hs hle ih => exact .force ih hs hle
  | settle hn _ hs hle ih =>
    exact .settle (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1 ▸ hn) ih hs hle
  | raise hE _ he ih => exact .raise hE ih he
  | try_ hE _ _ ihb ihh => exact .try_ hE ihb ihh
  | perform hS _ hs ih => exact .perform hS ih hs
  | provide hS _ hri _ ihi ihb => exact .provide hS ihi hri ihb
  | layerSucceed hS _ hio ih => exact .layerSucceed hS ih hio
  | layerVal hS hvi _ hio ih => exact .layerVal hS hvi ih hio
  | provideLayer hS _ hri _ ihl ihb => exact .provideLayer hS ihl hri ihb
  | hostOp _ hio ih => exact .hostOp ih hio
  | sub _ hle hφ ih => exact .sub ih hle hφ

theorem UTyp.rename {Ψ Γ Γ' e t φ} {ξ : Nat → Nat}
    (h : UTyp G Ψ Γ e t φ) (hξ : ∀ i s, Γ[i]? = some s → Γ'[ξ i]? = some s) :
    UTyp G Ψ Γ' (e.rename ξ) t φ := by
  induction h generalizing Γ' ξ with
  | var hi => exact .var (hξ _ _ hi)
  | lit => exact .lit
  | lam _ ih =>
    refine .lam (ih ?_)
    intro i s hi; cases i with | zero => exact hi | succ n => exact hξ n s hi
  | app _ _ hle ihf ihe => exact .app (ihf hξ) (ihe hξ) hle
  | let_ _ _ ihe ihb =>
    refine .let_ (ihe hξ) (ihb ?_)
    intro i s hi; cases i with | zero => exact hi | succ n => exact hξ n s hi
  | letGen _ _ ihe ihb =>
    refine .letGen (fun σt σr => ihe σt σr hξ) (ihb ?_)
    intro i s hi; cases i with | zero => exact hi | succ n => exact hξ n s hi
  | locRef hn => exact .locRef hn
  | locLazy hn => exact .locLazy hn
  | refMake _ hs ih => exact .refMake (ih hξ) hs
  | refGet _ hs ih => exact .refGet (ih hξ) hs
  | refSet _ _ hs ihr ihv => exact .refSet (ihr hξ) (ihv hξ) hs
  | task _ ih => exact .task (ih hξ)
  | await _ hle ih => exact .await (ih hξ) hle
  | lazy _ hs ih => exact .lazy (ih hξ) hs
  | force _ hs hle ih => exact .force (ih hξ) hs hle
  | settle hn _ hs hle ih => exact .settle hn (ih hξ) hs hle
  | raise hE _ he ih => exact .raise hE (ih hξ) he
  | try_ hE _ _ ihb ihh => exact .try_ hE (ihb hξ) (ihh hξ)
  | perform hS _ hs ih => exact .perform hS (ih hξ) hs
  | provide hS _ hri _ ihi ihb => exact .provide hS (ihi hξ) hri (ihb hξ)
  | layerSucceed hS _ hio ih => exact .layerSucceed hS (ih hξ) hio
  | layerVal hS hvi _ hio ih => exact .layerVal hS hvi.rename (ih hξ) hio
  | provideLayer hS _ hri _ ihl ihb => exact .provideLayer hS (ihl hξ) hri (ihb hξ)
  | hostOp _ hio ih => exact .hostOp (ih hξ) hio
  | sub _ hle hφ ih => exact .sub (ih hξ) hle hφ

private theorem liftSub_ok {Ψ Γ Γ'} {σ : Nat → UTm} {a : UScheme}
    (hσ : ∀ i s, Γ[i]? = some s → ∀ σt σr, UTyp G Ψ Γ' (σ i) (s.inst σt σr) Stage.pure) :
    ∀ i s, (a :: Γ)[i]? = some s →
      ∀ σt σr, UTyp G Ψ (a :: Γ') (liftSub σ i) (s.inst σt σr) Stage.pure := by
  intro i s hi σt σr
  cases i with
  | zero => exact .var hi
  | succ n => exact (hσ n s hi σt σr).rename (fun _ _ hj => hj)

theorem UTyp.subst {Ψ Γ Γ' e t φ} {σ : Nat → UTm}
    (h : UTyp G Ψ Γ e t φ)
    (hσ : ∀ i s, Γ[i]? = some s → ∀ σt σr, UTyp G Ψ Γ' (σ i) (s.inst σt σr) Stage.pure) :
    UTyp G Ψ Γ' (e.subst σ) t φ := by
  induction h generalizing Γ' σ with
  | var hi => exact .sub (hσ _ _ hi _ _) .refl (Stage.pure_le _)
  | lit => exact .lit
  | lam _ ih => exact .lam (ih (liftSub_ok hσ))
  | app _ _ hle ihf ihe => exact .app (ihf hσ) (ihe hσ) hle
  | let_ _ _ ihe ihb => exact .let_ (ihe hσ) (ihb (liftSub_ok hσ))
  | letGen _ _ ihe ihb => exact .letGen (fun σt σr => ihe σt σr hσ) (ihb (liftSub_ok hσ))
  | locRef hn => exact .locRef hn
  | locLazy hn => exact .locLazy hn
  | refMake _ hs ih => exact .refMake (ih hσ) hs
  | refGet _ hs ih => exact .refGet (ih hσ) hs
  | refSet _ _ hs ihr ihv => exact .refSet (ihr hσ) (ihv hσ) hs
  | task _ ih => exact .task (ih hσ)
  | await _ hle ih => exact .await (ih hσ) hle
  | lazy _ hs ih => exact .lazy (ih hσ) hs
  | force _ hs hle ih => exact .force (ih hσ) hs hle
  | settle hn _ hs hle ih => exact .settle hn (ih hσ) hs hle
  | raise hE _ he ih => exact .raise hE (ih hσ) he
  | try_ hE _ _ ihb ihh => exact .try_ hE (ihb hσ) (ihh hσ)
  | perform hS _ hs ih => exact .perform hS (ih hσ) hs
  | provide hS _ hri _ ihi ihb => exact .provide hS (ihi hσ) hri (ihb hσ)
  | layerSucceed hS _ hio ih => exact .layerSucceed hS (ih hσ) hio
  | layerVal hS hvi _ hio ih => exact .layerVal hS hvi.subst (ih hσ) hio
  | provideLayer hS _ hri _ ihl ihb => exact .provideLayer hS (ihl hσ) hri (ihb hσ)
  | hostOp _ hio ih => exact .hostOp (ih hσ) hio
  | sub _ hle hφ ih => exact .sub (ih hσ) hle hφ

theorem UTyp.subst0_mono {Ψ v b a t φ}
    (hv : UTyp G Ψ [] v a Stage.pure) (hb : UTyp G Ψ [.mono a] b t φ) :
    UTyp G Ψ [] (b.subst (subst0 v)) t φ := by
  refine hb.subst ?_
  intro i s hi _ _
  cases i with
  | zero => cases hi; exact hv
  | succ _ => cases hi

theorem UTyp.subst0_poly {Ψ v b s t φ}
    (hv : ∀ σt σr, UTyp G Ψ [] v (s.inst σt σr) Stage.pure)
    (hb : UTyp G Ψ [s] b t φ) :
    UTyp G Ψ [] (b.subst (subst0 v)) t φ := by
  refine hb.subst ?_
  intro i s' hi σt σr
  cases i with
  | zero => cases hi; exact hv σt σr
  | succ _ => cases hi

/-! ## Unified value inversion & canonical forms -/

theorem inv_lit {Ψ Γ l t φ} (h : UTyp G Ψ Γ (.lit l) t φ) : t = .base l.base := by
  generalize he : UTm.lit l = e at h
  induction h with
  | lit => cases he; rfl
  | sub _ hle _ ih => exact (ih he ▸ hle).inv_base
  | _ => cases he

theorem UTm.subst_id (e : UTm) : e.subst UTm.var = e := by
  induction e with
  | lam b ih =>
    simp only [UTm.subst]
    have hfun : liftSub UTm.var = UTm.var := by funext i; cases i <;> rfl
    rw [hfun, ih]
  | let_ e b ihe ihb | letGen e b ihe ihb =>
    simp only [UTm.subst]
    have hfun : liftSub UTm.var = UTm.var := by funext i; cases i <;> rfl
    rw [hfun, ihe, ihb]
  | _ => simp_all [UTm.subst]

theorem inv_lam {Ψ Γ b t φ} (h : UTyp G Ψ Γ (.lam b) t φ) :
    ∃ a φ₀ r, t = .arrow a φ₀ r ∧ UTyp G Ψ (.mono a :: Γ) b r φ₀ := by
  generalize he : UTm.lam b = e at h
  induction h with
  | lam hb => cases he; exact ⟨_, _, _, rfl, hb⟩
  | sub _ hle _ ih =>
    obtain ⟨a, φ₀, r, rfl, hb⟩ := ih he
    obtain ⟨a', φ', r', rfl, ha, hφ, hr⟩ := hle.inv_arrow
    refine ⟨a', φ', r', rfl, .sub ?_ hr hφ⟩
    have hsub := hb.subst (Γ' := .mono a' :: _) (σ := UTm.var) fun i s hi _ _ => by
      cases i with
      | zero =>
        cases hi
        exact .sub (.var (i := 0) (s := .mono a') (σt := UTy.tvar) (σr := Row.var) rfl) ha (Stage.le_refl _)
      | succ n => exact .var hi
    rwa [UTm.subst_id] at hsub
  | _ => cases he

theorem inv_loc {Ψ Γ n t φ} (h : UTyp G Ψ Γ (.loc n) t φ) :
    (∃ u, t = .ref u ∧ Ψ[n]? = some (.ref u)) ∨
    (∃ r e u, t = .lazy r e u ∧ Ψ[n]? = some (.lazy r e u)) := by
  generalize he : UTm.loc n = e at h
  induction h with
  | locRef hn => cases he; exact .inl ⟨_, rfl, hn⟩
  | locLazy hn => cases he; exact .inr ⟨_, _, _, rfl, hn⟩
  | sub _ hle _ ih =>
    rcases ih he with ⟨u, rfl, hn⟩ | ⟨r, e, u, rfl, hn⟩
    · exact .inl ⟨u, hle.inv_ref, hn⟩
    · exact .inr ⟨r, e, u, hle.inv_lazy, hn⟩
  | _ => cases he

theorem inv_task {Ψ Γ e₀ t φ} (h : UTyp G Ψ Γ (.task e₀) t φ) :
    ∃ r er u, t = .eff r er u ∧ UTyp G Ψ Γ e₀ u ⟨r, er⟩ := by
  generalize he : UTm.task e₀ = e at h
  induction h with
  | task h0 => cases he; exact ⟨_, _, _, rfl, h0⟩
  | sub _ hle _ ih =>
    obtain ⟨r, er, u, rfl, h0⟩ := ih he
    obtain ⟨r', er', u', rfl, hr, her, hu⟩ := hle.inv_eff
    exact ⟨r', er', u', rfl, .sub h0 hu ⟨hr, her⟩⟩
  | _ => cases he

theorem inv_layerVal {Ψ Γ S impl t φ} (h : UTyp G Ψ Γ (.layerVal S impl) t φ) :
    ∃ a b ri er ro, G.svcOp S = some (a, b) ∧ t = .layer ri er ro ∧
      Row.Sub ro (Row.svc S) ∧
      UTyp G Ψ Γ impl (.arrow a ⟨ri, Row.none⟩ b) Stage.pure := by
  generalize he : UTm.layerVal S impl = e at h
  induction h with
  | layerVal hS _ hi _ => cases he; exact ⟨_, _, _, _, _, hS, rfl, Row.sub_refl _, hi⟩
  | sub _ hle _ ih =>
    obtain ⟨a, b, ri, er, ro, hS, rfl, hro, hi⟩ := ih he
    obtain ⟨ri', er', ro', rfl, hri, _, hro'⟩ := hle.inv_layer
    exact ⟨a, b, ri', er', ro', hS, rfl, Row.sub_trans hro' hro,
      .sub hi (.arrow .refl ⟨hri, Row.sub_refl _⟩ .refl) (Stage.le_refl _)⟩
  | _ => cases he

theorem canon_arrow {Ψ v a φf b φ} (hv : UVal v) (h : UTyp G Ψ [] v (.arrow a φf b) φ) :
    ∃ body, v = .lam body ∧ UTyp G Ψ [.mono a] body b φf := by
  cases hv with
  | lit => cases inv_lit h
  | lam => obtain ⟨_, _, _, heq, hb⟩ := inv_lam h; cases heq; exact ⟨_, rfl, hb⟩
  | loc => rcases inv_loc h with ⟨_, heq, _⟩ | ⟨_, _, _, heq, _⟩ <;> cases heq
  | task => obtain ⟨_, _, _, heq, _⟩ := inv_task h; cases heq
  | layerVal => obtain ⟨_, _, _, _, _, _, heq, _, _⟩ := inv_layerVal h; cases heq

theorem canon_ref {Ψ v t φ} (hv : UVal v) (h : UTyp G Ψ [] v (.ref t) φ) :
    ∃ n, v = .loc n ∧ Ψ[n]? = some (.ref t) := by
  cases hv with
  | lit => cases inv_lit h
  | lam => obtain ⟨_, _, _, heq, _⟩ := inv_lam h; cases heq
  | loc =>
    rcases inv_loc h with ⟨_, heq, hn⟩ | ⟨_, _, _, heq, _⟩
    · cases heq; exact ⟨_, rfl, hn⟩
    · cases heq
  | task => obtain ⟨_, _, _, heq, _⟩ := inv_task h; cases heq
  | layerVal => obtain ⟨_, _, _, _, _, _, heq, _, _⟩ := inv_layerVal h; cases heq

theorem canon_lazy {Ψ v r er t φ} (hv : UVal v) (h : UTyp G Ψ [] v (.lazy r er t) φ) :
    ∃ n, v = .loc n ∧ Ψ[n]? = some (.lazy r er t) := by
  cases hv with
  | lit => cases inv_lit h
  | lam => obtain ⟨_, _, _, heq, _⟩ := inv_lam h; cases heq
  | loc =>
    rcases inv_loc h with ⟨_, heq, _⟩ | ⟨_, _, _, heq, hn⟩
    · cases heq
    · cases heq; exact ⟨_, rfl, hn⟩
  | task => obtain ⟨_, _, _, heq, _⟩ := inv_task h; cases heq
  | layerVal => obtain ⟨_, _, _, _, _, _, heq, _, _⟩ := inv_layerVal h; cases heq

theorem canon_eff {Ψ v r er t φ} (hv : UVal v) (h : UTyp G Ψ [] v (.eff r er t) φ) :
    ∃ e, v = .task e ∧ UTyp G Ψ [] e t ⟨r, er⟩ := by
  cases hv with
  | lit => cases inv_lit h
  | lam => obtain ⟨_, _, _, heq, _⟩ := inv_lam h; cases heq
  | loc => rcases inv_loc h with ⟨_, heq, _⟩ | ⟨_, _, _, heq, _⟩ <;> cases heq
  | task => obtain ⟨_, _, _, heq, he⟩ := inv_task h; cases heq; exact ⟨_, rfl, he⟩
  | layerVal => obtain ⟨_, _, _, _, _, _, heq, _, _⟩ := inv_layerVal h; cases heq

theorem canon_layer {Ψ v S a b ri φ} (hv : UVal v) (hS : G.svcOp S = some (a, b))
    (h : UTyp G Ψ [] v (.layer ri Row.none (Row.svc S)) φ) :
    ∃ impl, v = .layerVal S impl ∧ UVal impl ∧
      UTyp G Ψ [] impl (.arrow a ⟨ri, Row.none⟩ b) Stage.pure := by
  cases hv with
  | lit => cases inv_lit h
  | lam => obtain ⟨_, _, _, heq, _⟩ := inv_lam h; cases heq
  | loc => rcases inv_loc h with ⟨_, heq, _⟩ | ⟨_, _, _, heq, _⟩ <;> cases heq
  | task => obtain ⟨_, _, _, heq, _⟩ := inv_task h; cases heq
  | layerVal hvi =>
    obtain ⟨a', b', ri', er', ro', hS', heq, hro, hi⟩ := inv_layerVal h
    cases heq
    rename_i S' _
    have hEq : S = S' := by
      have hm := hro (.tag (.svc S)) rfl
      cases hm; rfl
    subst hEq
    rw [hS] at hS'; cases hS'
    exact ⟨_, rfl, hvi, hi⟩

/-! ## Store and root provider well-typedness -/

/-- Single-cell store typing invariant. -/
def CellOk (G : USig) (Ψ : List CellTy) (ct : CellTy) (c : Cell) : Prop :=
  match ct, c with
  | CellTy.ref t, Cell.refVal v => UVal v ∧ UTyp G Ψ [] v t Stage.pure
  | CellTy.lazy r er t, Cell.lazyPending e => UTyp G Ψ [] e t ⟨r, er⟩
  | CellTy.lazy r er t, Cell.lazyRunning e => UTyp G Ψ [] e t ⟨r, er⟩
  | CellTy.lazy _ _ t, Cell.lazyDone v => UVal v ∧ UTyp G Ψ [] v t Stage.pure
  | _, _ => False

/-- Store well-typedness: every cell matches its `CellTy` entry in `Ψ`. -/
def StoreOk (G : USig) (Ψ : List CellTy) (μ : List Cell) : Prop :=
  Ψ.length = μ.length ∧
  ∀ (n : Nat) (ct : CellTy) (c : Cell), Ψ[n]? = some ct → μ[n]? = some c → CellOk G Ψ ct c

/-- Root provider well-typedness: every provided root service implements its
declared signature at ambient row `rRoot` (`Row.io` for a runtime runner),
and `host` maps ints to ints. -/
def RootsOk (G : USig) (rRoot : Row) (roots : URoots) : Prop :=
  (∀ S f, roots.svc S = some f →
    ∃ a b, G.svcOp S = some (a, b) ∧ UVal f ∧
      ∀ Ψ, UTyp G Ψ [] f (.arrow a ⟨rRoot, Row.none⟩ b) Stage.pure) ∧
  (∀ v, UVal v → ∀ Ψ, UTyp G Ψ [] v (.base .int) Stage.pure →
    UVal (roots.host v) ∧ UTyp G Ψ [] (roots.host v) (.base .int) Stage.pure)

/-- Every unhandled user service tag in `r` has a root provider in `roots`, and
the root ambient row `rRoot` is covered by `r`. Holds vacuously for `Row.none`
and `Row.io`. -/
def RootsCovered (roots : URoots) (rRoot : Row) (r : Row) : Prop :=
  ∀ S, r (.tag (.svc S)) → (∃ f, roots.svc S = some f) ∧ Row.Sub rRoot r

end Flick.UnifiedEffects
