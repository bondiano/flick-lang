import Formal.ShapeEquivalence

/-!
# Shape of a partially applied constant

A binary constant still returns an arrow after one argument, including after
value type conversion and the intermediate error-value typing rule, except `leaseOf`: applied
once it is a lease (`Ty.lease`), a value of a nominal type, which (Errors-In) may also give an
`Errors` type, as it does a constructor's value.
-/

namespace Flick

variable {S : Sig}

theorem Const.ty_kind (c : Const) (ι : CArg) : (c.ty ι).kind = 1 := by
  obtain ⟨_, _, _, _, h⟩ := Const.ty_isArrow c ι
  rw [h]; rfl

/-- The kind of a binary constant's result after one argument: a lease for `leaseOf`, an
arrow for the others. -/
def Const.resKind : Const → Nat
  | .leaseOf => 3
  | _ => 1

/-- The result of a binary constant after one argument. -/
theorem Const.ty_res {c : Const} {ι : CArg} (h : c.arity = 2) :
    ∃ x y, c.ty ι = .arrow x .pure y Caps.none ∧ y.kind = c.resKind := by
  cases c <;> simp [Const.arity] at h <;> exact ⟨_, _, rfl, rfl⟩

theorem Const.res_kind {c : Const} {ι a ψ t C T'} (hc : c.arity = 2)
    (h : LeLive S (c.ty ι) (.arrow a ψ t C)) (hT : LeLive S t T') : T'.kind = c.resKind := by
  obtain ⟨x, y, hxy, hk⟩ := Const.ty_res (ι := ι) hc
  rw [hxy] at h
  obtain ⟨_, _, _, _, h', _, _, lt, -⟩ := h.arrow_left
  cases h'; rw [← hT.kind, ← lt.kind, hk]


theorem Typ.constArrow_kind {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    ∀ c a ψ t C φ, e = .const c → c.arity = 2 → J = .ex (.arrow a ψ t C) φ →
      t.kind = c.resKind := by
  induction h with
  | conv _ he ih =>
    intro c a ψ t C φ hc hArity hJ; cases hJ
    cases he.symm.form with
    | rows hr _ => cases hr
    | arrow _ _ ht => rw [ht.kind]; exact ih c _ _ _ _ _ hc hArity rfl
  | const _ hT =>
    intro c a ψ t C φ hc hArity hJ; cases hc; cases hJ
    exact Const.res_kind hArity hT .refl
  | perform => intro c a ψ t C φ hc hArity _; cases hc; simp [Const.arity] at hArity
  | allI | errVal | funcRef => intro c a ψ t C φ _ _ hJ; cases hJ
  | _ => intro c a ψ t C φ hc _ _; cases hc

/-- `leaseOf` applied once is a lease, of an opaque type. -/
theorem Typ.leaseArrow_opaque {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    ∀ a ψ t C φ, e = .const .leaseOf → J = .ex (.arrow a ψ t C) φ → t.Opaque := by
  induction h with
  | conv _ he ih =>
    intro a ψ t C φ hc hJ; cases hJ
    cases he.symm.form with
    | rows hr _ => cases hr
    | arrow _ _ ht => exact ht.opaque.mpr (ih _ _ _ _ _ hc rfl)
  | const _ hT =>
    intro a ψ t C φ hc hJ; cases hc; cases hJ
    simp only [Const.ty] at hT
    obtain ⟨_, _, _, _, h', _, _, lt, -⟩ := hT.arrow_left
    cases h'
    exact lt.opaque (by simp [Ty.Opaque, Ty.hd])
  | perform => intro a ψ t C φ hc _; cases hc
  | allI | errVal | funcRef => intro a ψ t C φ _ hJ; cases hJ
  | _ => intro a ψ t C φ hc _; cases hc

private theorem Typ.constApp_kindCore {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    ∀ c w T φ, e = .app (.const c) w → c.arity = 2 → J = .ex T φ → ¬ T.isAll → T.kind ≠ 17 →
      T.kind = c.resKind ∨ c = .leaseOf ∧ T.kind = 7 := by
  induction h with
  | conv _ he ih =>
    intro c w T φ hc hArity hJ hA hk; cases hJ
    rw [← he.kind]
    exact ih c w _ _ hc hArity rfl (fun h => hA (he.isAll.mp h)) (by rw [he.kind]; exact hk)
  | app hf _ _ hT =>
    intro c w T φ hc hArity hJ _ _; cases hc; cases hJ
    rw [← hT.kind]
    exact .inl (Typ.constArrow_kind hf _ _ _ _ _ _ rfl hArity rfl)
  | allI => intro c w T φ _ _ hJ hA _; cases hJ; exact (hA trivial).elim
  | funcRef => intro c w T φ _ _ hJ _ hk; cases hJ; exact (hk rfl).elim
  | errVal _ hU _ ih =>
    intro c w T φ hc hArity hJ _ _; cases hJ
    have hk := ih c w _ _ hc hArity rfl (Ty.not_all_of_hd hU) (by rw [Ty.kind_of_hd hU]; decide)
    rw [Ty.kind_of_hd hU] at hk
    refine .inr ⟨?_, rfl⟩
    rcases hk with hk | ⟨h, -⟩
    · cases c <;> first | rfl | exact absurd hk (by simp [Const.resKind])
    · exact h
  | _ => intro c w T φ hc _ _ _ _; cases hc

/-- The kind of a binary constant applied once: `c.resKind`, or an `Errors` type of a lease. -/
theorem Typ.constApp_kind {Ψ Θ Γ c w T φ} (h : Typ S Ψ Θ Γ (.app (.const c) w) (.ex T φ))
    (hc : c.arity = 2) (hA : ¬ T.isAll) (hk : T.kind ≠ 17) :
    T.kind = c.resKind ∨ c = .leaseOf ∧ T.kind = 7 :=
  h.constApp_kindCore c w T φ rfl hc rfl hA hk

/-- A binary constant other than `leaseOf` applied once is a function. -/
theorem Typ.constApp_kind_arrow {Ψ Θ Γ c w T φ} (h : Typ S Ψ Θ Γ (.app (.const c) w) (.ex T φ))
    (hc : c.arity = 2) (hl : c ≠ .leaseOf) (hA : ¬ T.isAll) (hk : T.kind ≠ 17) : T.kind = 1 := by
  rcases h.constApp_kind hc hA hk with h | ⟨h, -⟩
  · rw [h]; cases c <;> first | rfl | exact (hl rfl).elim | decide
  · exact (hl h).elim

/-- A binary constant applied once is a function or a lease. -/
theorem Typ.constArrow_kind13 {Ψ Θ Γ c a ψ t C φ}
    (h : Typ S Ψ Θ Γ (.const c) (.ex (.arrow a ψ t C) φ)) (hc : c.arity = 2) :
    t.kind = 1 ∨ t.kind = 3 := by
  rw [h.constArrow_kind _ _ _ _ _ _ rfl hc rfl]; cases c <;> simp [Const.resKind]

/-- A function is no lease. -/
theorem Typ.constApp_ne_lease {Ψ Θ Γ c w a ψ t C φ}
    (h : Typ S Ψ Θ Γ (.app (.const c) w) (.ex (.arrow a ψ t C) φ)) (hc : c.arity = 2) :
    c ≠ .leaseOf := by
  rintro rfl
  rcases h.constApp_kind hc (by simp [Ty.isAll]) (by simp [Ty.kind]) with h' | ⟨-, h'⟩ <;>
    simp [Ty.kind, Const.resKind] at h'

end Flick
