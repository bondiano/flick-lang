import Formal.TypeEquality

/-!
# Substitution of variables and regions on types, and what types reach

Shifting, lifting under a binder and instantiation; how `⌈·⌉` commutes with a
substitution, an atom becoming what its image reaches. No substitution moves `o`: it reads a
substitution only at variables and run-time regions (`Atom.substTy`), and substitutions that put
the same there agree (`Ty.substT_congr'`). How substitutions compose and the congruence
`Ty.Equiv` under substitution are in `TyReachComp.lean`. These are statements about type syntax
only: what a row term stands for is `Ty.asRow` (`Rows.lean`).

A substitution under a binder shifts what it puts there by a renaming (`Ty.ren`), so the
laws go through renamings first: `Ty.reach_ren` before `Ty.reach_substT`. An arrow's stage is
substituted into only if it is a stage term, which a renaming keeps (`Ty.isStage_ren`) and a
substitution of a stage term keeps (`Ty.isStage_substT`).
-/

namespace Flick

/-- Instantiate the binders of a scheme with `ts`. -/
def instT (ts : List Ty) : Atom → Ty
  | .v i => if h : i < ts.length then ts[i] else .tvar (i - ts.length)
  | .r p => .rg p
  | .o => Atom.o.ty

@[simp] theorem Ty.reach_tvar (n : Nat) (a : Atom) : (Ty.tvar n).reach a ↔ a = .v n := Iff.rfl
@[simp] theorem Ty.reach_rg (p : Nat) (a : Atom) : (Ty.rg p).reach a ↔ a = .r p := Iff.rfl

@[simp] theorem Ty.reach_ident (b a : Atom) : (Ty.ident b).reach a ↔ a = b := by
  cases b <;> simp [Ty.ident, Atom.ty, Ty.reach]

/-- A variable below `k` is not an atom under `k` binders. -/
theorem Atom.up_ne {k i : Nat} {a : Atom} (hi : i < k) : a.up k ≠ .v i := by
  cases a <;> simp [Atom.up]; omega

theorem Atom.up_inj {k : Nat} {a b : Atom} (h : a.up k = b.up k) : a = b := by
  cases a <;> cases b <;> simp_all [Atom.up]

theorem Atom.ty_reach (b a : Atom) : b.ty.reach a ↔ a = b := by
  cases b <;> simp [Atom.ty, Ty.reach]

@[simp] theorem Ty.reach_oty (a : Atom) : Atom.o.ty.reach a ↔ a = .o := Atom.ty_reach .o a

/-- What a substitution puts for an atom reaches, `o` itself for `o`. -/
theorem Atom.reach_substTy (σ : Atom → Ty) (b a : Atom) :
    (b.substTy σ).reach a ↔ (b = .o ∧ a = .o) ∨ (b ≠ .o ∧ (σ b).reach a) := by
  cases b <;> simp [Atom.substTy]

/-- `o` as a type: no substitution moves it. -/
@[simp] theorem Ty.substT_oty (σ : Atom → Ty) : Atom.o.ty.substT σ = Atom.o.ty := by
  simp only [Atom.ty, Ty.substT, Ty.caps.injEq]
  funext a; apply propext
  constructor
  · rintro ⟨b, rfl, h⟩; simpa [Atom.substTy] using h
  · rintro rfl; exact ⟨.o, rfl, by simp [Atom.substTy]⟩

@[simp] theorem Ty.ren_oty (ξ : Atom → Atom) : Atom.o.ty.ren ξ = Atom.o.ty := by
  simp only [Atom.ty, Ty.ren, Ty.caps.injEq]
  funext a; apply propext
  constructor
  · rintro ⟨b, rfl, h⟩; simpa [Atom.substTy] using h
  · rintro rfl; exact ⟨.o, rfl, by simp [Atom.substTy]⟩

@[simp] theorem Ty.up_oty (k : Nat) : Atom.o.ty.up k = Atom.o.ty := Ty.ren_oty _

/-- A renaming never makes a stage term: an atom is a variable or a region. -/
theorem Ty.isStage_ren (ξ : Atom → Atom) (t : Ty) : (t.ren ξ).isStage = t.isStage := by
  cases t with
  | tvar n => simp only [Ty.ren]; cases ξ (.v n) <;> rfl
  | rg p => simp only [Ty.ren]; cases ξ (.r p) <;> rfl
  | _ => rfl

/-- A substitution keeps a stage term one. -/
theorem Ty.isStage_substT {t : Ty} (σ : Atom → Ty) (h : t.isStage = true) :
    (t.substT σ).isStage = true := by
  cases t <;> first | rfl | simp [Ty.isStage] at h

theorem Ty.RowForm.isStage {r : Ty} (h : r.RowForm) : r.isStage = false := by
  cases h <;> rfl

/-- The atoms under `k` binders, and those of a lifted renaming. -/
theorem liftA_up (k : Nat) (ξ : Atom → Atom) (b : Atom) :
    liftA k ξ (b.up k) = (b.renA ξ).up k := by
  cases b with
  | v i =>
    have : ¬ i + k < k := by omega
    simp [liftA, Atom.up, Atom.renA, this]
  | r p => rfl
  | o => rfl

theorem liftA_cases (k : Nat) (ξ : Atom → Atom) (b : Atom) :
    (∃ i, i < k ∧ b = .v i ∧ liftA k ξ b = .v i) ∨ ∃ c : Atom, b = c.up k := by
  cases b with
  | v i =>
    by_cases hi : i < k
    · exact .inl ⟨i, hi, rfl, by simp [liftA, hi]⟩
    · exact .inr ⟨.v (i - k), by simp [Atom.up]; omega⟩
  | r p => exact .inr ⟨.r p, rfl⟩
  | o => exact .inr ⟨.o, rfl⟩

/-- A renaming as a substitution by atoms. -/
theorem Atom.substTy_ty (ξ : Atom → Atom) (b : Atom) :
    b.substTy (fun a => (ξ a).ty) = (b.renA ξ).ty := by
  cases b <;> rfl

theorem Atom.up_renA (k : Nat) (ξ : Atom → Atom) (b : Atom) :
    (b.up k).renA (liftA k ξ) = (b.renA ξ).up k := by
  cases b with
  | v i =>
    have : ¬ i + k < k := by omega
    simp [liftA, Atom.up, Atom.renA, this]
  | r p => rfl
  | o => rfl

/-- What a substitution puts for each variable and run-time region, and `o` for `o`. -/
theorem Atom.substTy_norm (σ : Atom → Ty) (b : Atom) :
    b.substTy (fun a => a.substTy σ) = b.substTy σ := by
  cases b <;> rfl

theorem Caps.substT_norm (σ : Atom → Ty) (C : Caps) :
    C.substT (fun a => a.substTy σ) = C.substT σ := by
  funext x; simp only [Caps.substT, Atom.substTy_norm]

/-- A substitution reads only what it puts for each variable and run-time region. -/
theorem Ty.substT_norm (σ : Atom → Ty) (t : Ty) : t.substT (fun a => a.substTy σ) = t.substT σ := by
  induction t generalizing σ with
  | all k t ih =>
    simp only [Ty.substT]
    congr 1
    rw [← ih (liftT k _), ← ih (liftT k σ)]
    congr 1
  | tvar n => rfl
  | rg p => rfl
  | _ => simp_all [Ty.substT, Caps.substT_norm]

theorem Ty.substT_congr' {σ σ' : Atom → Ty} (h : ∀ a : Atom, a.substTy σ = a.substTy σ') (t : Ty) :
    t.substT σ = t.substT σ' := by
  rw [← Ty.substT_norm σ, ← Ty.substT_norm σ', funext h]

theorem Caps.substT_congr' {σ σ' : Atom → Ty} (h : ∀ a : Atom, a.substTy σ = a.substTy σ')
    (C : Caps) : C.substT σ = C.substT σ' := by
  rw [← Caps.substT_norm σ, ← Caps.substT_norm σ', funext h]

theorem liftT_congr' {σ σ' : Atom → Ty} (h : ∀ a : Atom, a.substTy σ = a.substTy σ') (k : Nat)
    (a : Atom) : a.substTy (liftT k σ) = a.substTy (liftT k σ') := by
  cases a with
  | v i =>
    simp only [Atom.substTy, liftT]
    split
    · rfl
    · exact congrArg (Ty.up k) (h (.v (i - k)))
  | r p => exact congrArg (Ty.up k) (h (.r p))
  | o => rfl

/-- A renaming is a substitution by atoms. -/
theorem Ty.ren_eq (t : Ty) (ξ : Atom → Atom) : t.ren ξ = t.substT fun a => (ξ a).ty := by
  induction t generalizing ξ with
  | all k t ih =>
    simp only [Ty.ren, Ty.substT, ih]
    congr 1; apply Ty.substT_congr'; intro a
    cases a with
    | v i =>
      simp only [Atom.substTy]
      by_cases hi : i < k
      · simp [liftA, liftT, hi, Atom.ty]
      · simp only [liftA, liftT, hi, ite_false, Ty.up]
        cases ξ (.v (i - k)) <;> first | rfl | exact (Ty.ren_oty _).symm
    | r p =>
      simp only [Atom.substTy, liftA, liftT, Ty.up]
      cases ξ (.r p) <;> first | rfl | exact (Ty.ren_oty _).symm
    | o => rfl
  | _ => simp_all [Ty.ren, Ty.substT, Atom.ty]

theorem Ty.up_def (k : Nat) (t : Ty) : t.up k = t.substT (shiftV k) := by
  simp only [Ty.up, Ty.ren_eq]
  congr 1; funext a; cases a <;> rfl

theorem exists_or3 {p q r s : Atom → Prop} :
    ((∃ b, p b ∧ s b) ∨ (∃ b, q b ∧ s b) ∨ ∃ b, r b ∧ s b) ↔ ∃ b, (p b ∨ q b ∨ r b) ∧ s b := by
  constructor
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact ⟨b, .inl hb, h⟩
    · exact ⟨b, .inr (.inl hb), h⟩
    · exact ⟨b, .inr (.inr hb), h⟩
  · rintro ⟨b, hb | hb | hb, h⟩
    · exact .inl ⟨b, hb, h⟩
    · exact .inr (.inl ⟨b, hb, h⟩)
    · exact .inr (.inr ⟨b, hb, h⟩)

theorem exists_or2 {p q s : Atom → Prop} :
    ((∃ b, p b ∧ s b) ∨ ∃ b, q b ∧ s b) ↔ ∃ b, (p b ∨ q b) ∧ s b := by
  constructor
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact ⟨b, .inl hb, h⟩
    · exact ⟨b, .inr hb, h⟩
  · rintro ⟨b, hb | hb, h⟩
    · exact .inl ⟨b, hb, h⟩
    · exact .inr ⟨b, hb, h⟩

/-- **⌈·⌉ commutes with a renaming.** -/
theorem Ty.reach_ren (ξ : Atom → Atom) (t : Ty) (a : Atom) :
    (t.ren ξ).reach a ↔ ∃ b, t.reach b ∧ (b.renA ξ).ty.reach a := by
  induction t generalizing a ξ with
  | tvar n => simp [Ty.ren, Atom.renA]
  | rg p => simp [Ty.ren, Atom.renA]
  | caps C => simp [Ty.ren, Ty.reach, Caps.substT, Atom.substTy_ty]
  | ref t ih =>
    simp only [Ty.ren, Ty.reach, ih, Atom.ty_reach]
    constructor
    · rintro (rfl | ⟨b, hb, rfl⟩)
      · exact ⟨.o, .inl rfl, rfl⟩
      · exact ⟨b, .inr hb, rfl⟩
    · rintro ⟨b, rfl | hb, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨b, hb, rfl⟩
  | arrow x φ y C ihx _ ihy =>
    simp only [Ty.ren, Ty.reach, Caps.substT, ihx, ihy, Atom.substTy_ty]
    exact exists_or3
  | funcRef t ih | rnm _ t ih | rless _ t ih | errors t ih | hnd t ih | owner t ih =>
    simp only [Ty.ren, Ty.reach, ih]
  | tapp f x ihf ihx | rcons _ f x ihf ihx | run f x ihf ihx =>
    simp only [Ty.ren, Ty.reach, ihf, ihx]
    exact exists_or2
  | eff r e t C _ _ ih =>
    simp only [Ty.ren, Ty.reach, Caps.substT, ih, Atom.substTy_ty]
    exact exists_or2
  | base | adt | rnil | bare | dict | cnil | pure | rt | rtob => simp [Ty.ren, Ty.reach, Caps.none]
  | lazy r e t C _ ihe iht | lazyCell r e t C _ ihe iht =>
    simp only [Ty.ren, Ty.reach, Caps.substT, ihe, iht, Atom.substTy_ty]
    exact exists_or3
  | all k t ih =>
    simp only [Ty.ren, Ty.reach, ih, Atom.ty_reach]
    constructor
    · rintro ⟨b, hb, h⟩
      rcases liftA_cases k ξ b with ⟨i, hi, rfl, he⟩ | ⟨c, rfl⟩
      · simp only [Atom.renA, he] at h; exact (Atom.up_ne hi h).elim
      · rw [Atom.up_renA] at h; exact ⟨c, hb, Atom.up_inj h⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.up k, hb, (Atom.up_renA k ξ b).symm⟩

theorem Atom.renA_up (k : Nat) (b : Atom) : b.renA (Atom.up k) = b.up k := by
  cases b <;> rfl

theorem Ty.reach_up_up (k : Nat) (t : Ty) (a : Atom) : (t.up k).reach (a.up k) ↔ t.reach a := by
  rw [Ty.up, Ty.reach_ren]
  constructor
  · rintro ⟨b, hb, h⟩
    have := (Atom.ty_reach _ _).mp h
    rw [Atom.renA_up] at this
    rwa [Atom.up_inj this]
  · exact fun h => ⟨a, h, (Atom.ty_reach _ _).mpr (Atom.renA_up k a).symm⟩

theorem liftT_up (k : Nat) (σ : Atom → Ty) (c : Atom) : liftT k σ (c.up k) = (σ c).up k := by
  cases c with
  | v i =>
    have : ¬ i + k < k := by omega
    simp [liftT, Atom.up, this]
  | r p => rfl
  | o => rfl

theorem Atom.up_substTy_liftT (k : Nat) (σ : Atom → Ty) (c : Atom) :
    (c.up k).substTy (liftT k σ) = (c.substTy σ).up k := by
  cases c with
  | o => exact (Ty.up_oty k).symm
  | v i => exact liftT_up k σ (.v i)
  | r p => exact liftT_up k σ (.r p)

theorem liftA_v (k i : Nat) (ξ : Atom → Atom) : liftA k ξ (.v (i + k)) = (ξ (.v i)).up k := by
  have : ¬ i + k < k := by omega
  simp [liftA, this]

theorem liftT_v (k i : Nat) (σ : Atom → Ty) : liftT k σ (.v (i + k)) = (σ (.v i)).up k := by
  have : ¬ i + k < k := by omega
  simp [liftT, this]

/-- What a lifted substitution reaches under the binders. -/
theorem liftT_reach (k : Nat) (σ : Atom → Ty) (b a : Atom) :
    (b.substTy (liftT k σ)).reach (a.up k) ↔ ∃ c : Atom, b = c.up k ∧ (c.substTy σ).reach a := by
  rcases liftA_cases k id b with ⟨i, hi, rfl, -⟩ | ⟨c, rfl⟩
  · simp only [Atom.substTy, liftT, hi, ite_true, Ty.reach_tvar]
    constructor
    · intro h; exact (Atom.up_ne hi h).elim
    · rintro ⟨c, h, -⟩; exact (Atom.up_ne hi h.symm).elim
  · rw [Atom.up_substTy_liftT, Ty.reach_up_up]
    constructor
    · exact fun h => ⟨c, rfl, h⟩
    · rintro ⟨c', h, h'⟩; rwa [Atom.up_inj h]

/-- **⌈·⌉ commutes with substitution**: `⌈τ[σ]⌉ = ⋃_{b ∈ ⌈τ⌉} ⌈σ b⌉`, `o` staying `o`. -/
theorem Ty.reach_substT (σ : Atom → Ty) (t : Ty) (a : Atom) :
    (t.substT σ).reach a ↔ ∃ b, t.reach b ∧ (b.substTy σ).reach a := by
  induction t generalizing a σ with
  | tvar n => simp [Ty.substT, Atom.substTy]
  | rg p => simp [Ty.substT, Atom.substTy]
  | caps C => simp [Ty.substT, Ty.reach, Caps.substT]
  | arrow x φ y C ihx _ ihy =>
    simp only [Ty.substT, Ty.reach, Caps.substT, ihx, ihy]
    exact exists_or3
  | ref t ih =>
    simp only [Ty.substT, Ty.reach, ih]
    constructor
    · rintro (rfl | ⟨b, hb, h⟩)
      · exact ⟨.o, .inl rfl, by simp [Atom.substTy]⟩
      · exact ⟨b, .inr hb, h⟩
    · rintro ⟨b, rfl | hb, h⟩
      · exact .inl (by simpa [Atom.substTy] using h)
      · exact .inr ⟨b, hb, h⟩
  | funcRef t ih | rnm _ t ih | rless _ t ih | errors t ih | hnd t ih | owner t ih =>
    simp only [Ty.substT, Ty.reach, ih]
  | tapp f x ihf ihx | rcons _ f x ihf ihx | run f x ihf ihx =>
    simp only [Ty.substT, Ty.reach, ihf, ihx]
    exact exists_or2
  | eff r e t C _ _ ih =>
    simp only [Ty.substT, Ty.reach, Caps.substT, ih]
    exact exists_or2
  | base | adt | rnil | bare | dict | cnil | pure | rt | rtob =>
    simp [Ty.substT, Ty.reach, Caps.none]
  | lazy r e t C _ ihe iht | lazyCell r e t C _ ihe iht =>
    simp only [Ty.substT, Ty.reach, Caps.substT, ihe, iht]
    exact exists_or3
  | all k t ih =>
    simp only [Ty.substT, Ty.reach, ih, liftT_reach]
    constructor
    · rintro ⟨b, hb, c, rfl, h⟩; exact ⟨c, hb, h⟩
    · rintro ⟨c, hb, h⟩; exact ⟨c.up k, hb, c, rfl, h⟩

theorem Caps.substT_reach (σ : Atom → Ty) (t : Ty) : t.reach.substT σ = (t.substT σ).reach := by
  funext a; exact propext (Ty.reach_substT σ t a).symm

@[simp] theorem Caps.none_substT (σ : Atom → Ty) : Caps.none.substT σ = Caps.none := by
  funext a; simp [Caps.substT, Caps.none]

theorem Caps.union_substT (C D : Caps) (σ : Atom → Ty) :
    Caps.substT σ (fun a => C a ∨ D a) = (fun a => C.substT σ a ∨ D.substT σ a) := by
  funext a; apply propext; simp only [Caps.substT]; grind

theorem Atom.ty_substT (a : Atom) (σ : Atom → Ty) : a.ty.substT σ = a.substTy σ := by
  cases a
  case o => exact Ty.substT_oty σ
  all_goals rfl

theorem Atom.substTy_comp (c : Atom) (σ σ' : Atom → Ty) :
    c.substTy (fun a => (σ a).substT σ') = (c.substTy σ).substT σ' := by
  cases c
  case o => exact (Ty.substT_oty σ').symm
  all_goals rfl

/-- `o` added to a qualifier stays `o` under a substitution. -/
@[simp] theorem Caps.substT_or_o (C : Caps) (σ : Atom → Ty) :
    (Caps.substT σ fun a => C a ∨ a = .o) = fun a => C.substT σ a ∨ a = .o := by
  funext a; apply propext
  simp only [Caps.substT]
  constructor
  · rintro ⟨b, hb | rfl, h⟩
    · exact .inl ⟨b, hb, h⟩
    · exact .inr (by simpa [Atom.substTy] using h)
  · rintro (⟨b, hb, h⟩ | rfl)
    · exact ⟨b, .inl hb, h⟩
    · exact ⟨.o, .inr rfl, by simp [Atom.substTy]⟩

theorem Caps.substT_comp (C : Caps) (σ σ' : Atom → Ty) :
    (C.substT σ).substT σ' = C.substT fun a => (σ a).substT σ' := by
  funext a; apply propext
  simp only [Caps.substT, Atom.substTy_comp, Ty.reach_substT]
  constructor
  · rintro ⟨b, ⟨c, hc, hb⟩, h⟩; exact ⟨c, hc, b, hb, h⟩
  · rintro ⟨c, hc, b, hb, h⟩; exact ⟨b, ⟨c, hc, hb⟩, h⟩

@[simp] theorem Atom.substTy_ident (b : Atom) : b.substTy Ty.ident = b.ty := by
  cases b <;> rfl

theorem Caps.substT_ident (C : Caps) : C.substT Ty.ident = C := by
  funext a; apply propext; simp [Caps.substT, Atom.ty_reach]

theorem Ty.substT_congr {t : Ty} {σ σ' : Atom → Ty} (h : ∀ a, σ a = σ' a) :
    t.substT σ = t.substT σ' := by
  rw [funext h]

end Flick
