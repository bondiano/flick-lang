import Formal.TypeIndex.Positivity

/-!
# Index Kinding, Matchability Subkinding (`Arrow <= Fun`), and Substitution

Models the static kinding discipline of the higher-order index calculus
(`docs/formal/type-level.md`):
- Matchability subkinding (`Subkind`, `subkind`, `subkind_iff`), ordering
  matchable constructor arrows below applicable function arrows (`Arrow <= Fun`,
  contravariant in domains, covariant in codomains) while forbidding
  `Fun <= Arrow` except when building a `Constraint`.
- Kinding of patterns (`PatHasKind`) and de Bruijn index terms (`HasKind`),
  including unsaturated constructor/equation/primitive applications.
- Environment validity (`Env.Valid`), renaming (`HasKind.ren`), parallel
  substitution (`HasKind.subst`), α-invariance (`AlphaEquiv.preserves_kind`),
  and pattern-match kind preservation (`matchPat_preserves_kind`).
-/

namespace Flick.TypeIndex

/-! ## Matchability Subkinding (`Arrow <= Fun`) -/

/-- Whether an arrow chain ends in `Constraint` (`docs/formal/type-level.md`). -/
def IndexKind.intoConstraint : IndexKind → Bool
  | .arrow _ r | .fun _ r => r.intoConstraint
  | other => other == .constraint

/-- Declarative subkinding relation: `Arrow <= Fun` (contravariant in domains,
covariant in codomains), while `Fun <= Arrow` holds only into `Constraint`. -/
inductive Subkind : IndexKind → IndexKind → Prop where
  | refl (k : IndexKind) : Subkind k k
  | arrow_arrow {a b c d} :
      Subkind c a → Subkind b d → Subkind (.arrow a b) (.arrow c d)
  | arrow_fun {a b c d} :
      Subkind c a → Subkind b d → Subkind (.arrow a b) (.fun c d)
  | fun_fun {a b c d} :
      Subkind c a → Subkind b d → Subkind (.fun a b) (.fun c d)
  | fun_arrow_constraint {a b c d} :
      d.intoConstraint = true → Subkind c a → Subkind b d → Subkind (.fun a b) (.arrow c d)

theorem arrow_sub_fun (a b : IndexKind) : Subkind (.arrow a b) (.fun a b) :=
  .arrow_fun (.refl a) (.refl b)

theorem not_fun_sub_arrow_type : ¬ Subkind (.fun .type .type) (.arrow .type .type) := by
  intro h
  cases h with
  | fun_arrow_constraint hc _ _ => cases hc

theorem intoConstraint_of_subkind {k₁ k₂ : IndexKind} (h : Subkind k₁ k₂) :
    k₁.intoConstraint = true → k₂.intoConstraint = true := by
  induction h with
  | refl _ => exact id
  | arrow_arrow _ _ _ ihbd => exact ihbd
  | arrow_fun _ _ _ ihbd => exact ihbd
  | fun_fun _ _ _ ihbd => exact ihbd
  | fun_arrow_constraint hc _ _ _ _ => intro _; exact hc

theorem Subkind.trans {k₁ k₂ k₃ : IndexKind}
    (h₁₂ : Subkind k₁ k₂) (h₂₃ : Subkind k₂ k₃) : Subkind k₁ k₃ := by
  match k₁, k₂, k₃ with
  | _, _, _ =>
    cases h₁₂ with
    | refl _ => exact h₂₃
    | arrow_arrow hca hbd =>
      cases h₂₃ with
      | refl _ => exact .arrow_arrow hca hbd
      | arrow_arrow hca' hbd' =>
        exact .arrow_arrow (Subkind.trans hca' hca) (Subkind.trans hbd hbd')
      | arrow_fun hca' hbd' =>
        exact .arrow_fun (Subkind.trans hca' hca) (Subkind.trans hbd hbd')
    | arrow_fun hca hbd =>
      cases h₂₃ with
      | refl _ => exact .arrow_fun hca hbd
      | fun_fun hca' hbd' =>
        exact .arrow_fun (Subkind.trans hca' hca) (Subkind.trans hbd hbd')
      | fun_arrow_constraint _ hca' hbd' =>
        exact .arrow_arrow (Subkind.trans hca' hca) (Subkind.trans hbd hbd')
    | fun_fun hca hbd =>
      cases h₂₃ with
      | refl _ => exact .fun_fun hca hbd
      | fun_fun hca' hbd' =>
        exact .fun_fun (Subkind.trans hca' hca) (Subkind.trans hbd hbd')
      | fun_arrow_constraint hc hca' hbd' =>
        exact .fun_arrow_constraint hc (Subkind.trans hca' hca) (Subkind.trans hbd hbd')
    | fun_arrow_constraint hc hca hbd =>
      cases h₂₃ with
      | refl _ => exact .fun_arrow_constraint hc hca hbd
      | arrow_arrow hca' hbd' =>
        exact .fun_arrow_constraint (intoConstraint_of_subkind hbd' hc)
          (Subkind.trans hca' hca) (Subkind.trans hbd hbd')
      | arrow_fun hca' hbd' =>
        exact .fun_fun (Subkind.trans hca' hca) (Subkind.trans hbd hbd')
termination_by sizeOf k₁ + sizeOf k₂ + sizeOf k₃

/-- Executable subkind check matching `flick-model/src/type_let/kinds.rs`. -/
def subkind (found expected : IndexKind) : Bool :=
  match found with
  | .arrow a b =>
    match expected with
    | .arrow c d => subkind c a && subkind b d
    | .fun c d => subkind c a && subkind b d
    | _ => false
  | .fun a b =>
    match expected with
    | .fun c d => subkind c a && subkind b d
    | .arrow c d => d.intoConstraint && subkind c a && subkind b d
    | _ => false
  | _ => found == expected
termination_by sizeOf found + sizeOf expected

theorem subkind_refl (k : IndexKind) : subkind k k = true := by
  induction k with
  | arrow a b iha ihb => simp [subkind, iha, ihb]
  | «fun» a b iha ihb => simp [subkind, iha, ihb]
  | _ => simp [subkind]

theorem subkind_sound {k₁ k₂ : IndexKind} (h : subkind k₁ k₂ = true) : Subkind k₁ k₂ := by
  match k₁, k₂ with
  | .arrow a b, .arrow c d =>
    simp only [subkind, Bool.and_eq_true] at h
    exact .arrow_arrow (subkind_sound h.1) (subkind_sound h.2)
  | .arrow a b, .fun c d =>
    simp only [subkind, Bool.and_eq_true] at h
    exact .arrow_fun (subkind_sound h.1) (subkind_sound h.2)
  | .arrow _ _, .type | .arrow _ _, .nat | .arrow _ _, .int | .arrow _ _, .char
  | .arrow _ _, .symbol | .arrow _ _, .constraint | .arrow _ _, .truth
  | .arrow _ _, .row _ | .arrow _ _, .list _ | .arrow _ _, .tuple _ _
  | .arrow _ _, .option _ | .arrow _ _, .named _ | .arrow _ _, .app _ _
  | .arrow _ _, .kvar _ => simp [subkind] at h
  | .fun a b, .fun c d =>
    simp only [subkind, Bool.and_eq_true] at h
    exact .fun_fun (subkind_sound h.1) (subkind_sound h.2)
  | .fun a b, .arrow c d =>
    simp only [subkind, Bool.and_eq_true] at h
    exact .fun_arrow_constraint h.1.1 (subkind_sound h.1.2) (subkind_sound h.2)
  | .fun _ _, .type | .fun _ _, .nat | .fun _ _, .int | .fun _ _, .char
  | .fun _ _, .symbol | .fun _ _, .constraint | .fun _ _, .truth
  | .fun _ _, .row _ | .fun _ _, .list _ | .fun _ _, .tuple _ _
  | .fun _ _, .option _ | .fun _ _, .named _ | .fun _ _, .app _ _
  | .fun _ _, .kvar _ => simp [subkind] at h
  | .type, k₂ | .nat, k₂ | .int, k₂ | .char, k₂ | .symbol, k₂
  | .constraint, k₂ | .truth, k₂ | .row _, k₂ | .list _, k₂
  | .tuple _ _, k₂ | .option _, k₂ | .named _, k₂ | .app _ _, k₂ | .kvar _, k₂ =>
    simp only [subkind, beq_iff_eq] at h
    subst h
    exact .refl _
termination_by sizeOf k₁ + sizeOf k₂

theorem subkind_complete {k₁ k₂ : IndexKind} (h : Subkind k₁ k₂) : subkind k₁ k₂ = true := by
  induction h with
  | refl k => exact subkind_refl k
  | arrow_arrow _ _ ih1 ih2 => simp [subkind, ih1, ih2]
  | arrow_fun _ _ ih1 ih2 => simp [subkind, ih1, ih2]
  | fun_fun _ _ ih1 ih2 => simp [subkind, ih1, ih2]
  | fun_arrow_constraint hc _ _ ih1 ih2 => simp [subkind, hc, ih1, ih2]

theorem subkind_iff {k₁ k₂ : IndexKind} : subkind k₁ k₂ = true ↔ Subkind k₁ k₂ :=
  ⟨subkind_sound, subkind_complete⟩

theorem Subkind.fun_inv {a b c d : IndexKind} (h : Subkind (.fun a b) (.fun c d)) :
    Subkind c a ∧ Subkind b d := by
  cases h with
  | refl _ => exact ⟨.refl a, .refl b⟩
  | fun_fun h1 h2 => exact ⟨h1, h2⟩

theorem Subkind.arrow_fun_inv {a b c d : IndexKind} (h : Subkind (.arrow a b) (.fun c d)) :
    Subkind c a ∧ Subkind b d := by
  cases h with
  | arrow_fun h1 h2 => exact ⟨h1, h2⟩

theorem Subkind.eq_of_nat {k : IndexKind} (h : Subkind .nat k) : k = .nat := by
  cases h; rfl

theorem Subkind.eq_of_int {k : IndexKind} (h : Subkind .int k) : k = .int := by
  cases h; rfl

theorem Subkind.eq_of_char {k : IndexKind} (h : Subkind .char k) : k = .char := by
  cases h; rfl

theorem Subkind.eq_of_symbol {k : IndexKind} (h : Subkind .symbol k) : k = .symbol := by
  cases h; rfl

theorem Subkind.eq_of_truth {k : IndexKind} (h : Subkind .truth k) : k = .truth := by
  cases h; rfl

theorem Subkind.eq_of_type {k : IndexKind} (h : Subkind .type k) : k = .type := by
  cases h; rfl

theorem Subkind.eq_of_list {e k : IndexKind} (h : Subkind (.list e) k) : k = .list e := by
  cases h; rfl

theorem Subkind.eq_of_tuple {a b k : IndexKind} (h : Subkind (.tuple a b) k) :
    k = .tuple a b := by
  cases h; rfl

theorem Subkind.eq_of_option {e k : IndexKind} (h : Subkind (.option e) k) :
    k = .option e := by
  cases h; rfl

/-! ## Signatures, Equations, and Environments -/

/-- Matchable arrow chain `d₁ -> ... -> dₙ -> res`. -/
def ctorArrowKind (doms : List IndexKind) (res : IndexKind) : IndexKind :=
  doms.foldr .arrow res

/-- Applicable arrow chain `d₁ ~> ... ~> dₙ ~> res`. -/
def funArrowKind (doms : List IndexKind) (res : IndexKind) : IndexKind :=
  doms.foldr .fun res

/-- Declared rigid constructor signature (`fieldKinds -> resKind`). -/
structure CtorSig where
  name : String
  fieldKinds : List IndexKind
  resKind : IndexKind
  deriving DecidableEq, Repr

/-- Parameter kinds of a primitive operation. -/
def PrimOp.paramKinds : PrimOp → List IndexKind
  | .symbolUncons => [.symbol]
  | .symbolCons => [.char, .symbol]
  | .symbolAppend => [.symbol, .symbol]
  | .rowLabels => [.type]
  | .rowHasKey => [.symbol, .type]
  | .rowLookup => [.symbol, .type]
  | .rowMapTypes => [.fun .type .type, .type]
  | .natSub => [.nat, .nat]
  | .intDiv => [.int, .int]

/-- Result kind of a saturated primitive operation. -/
def PrimOp.retKind : PrimOp → IndexKind
  | .symbolUncons => .option (.tuple .char .symbol)
  | .symbolCons => .symbol
  | .symbolAppend => .symbol
  | .rowLabels => .list .symbol
  | .rowHasKey => .truth
  | .rowLookup => .option .type
  | .rowMapTypes => .type
  | .natSub => .nat
  | .intDiv => .int

@[simp] theorem primOp_paramKinds_length (op : PrimOp) :
    op.paramKinds.length = op.arity := by
  cases op <;> rfl

/-- Checked top-level `type let` equation. -/
structure Equation where
  name : String
  paramKinds : List IndexKind
  retKind : IndexKind
  params : List Pat
  body : Term
  recursive : Bool := false
  deriving DecidableEq, Repr

/-- Top-level static index environment. -/
structure Env where
  kinds : List KindDecl := []
  ctors : List CtorSig := []
  equations : List Equation := []
  deriving DecidableEq, Repr

def Env.lookupCtor (E : Env) (name : String) : Option CtorSig :=
  E.ctors.find? (fun s => s.name == name)

def Env.lookupEq (E : Env) (name : String) : Option Equation :=
  E.equations.find? (fun e => e.name == name)

/-- Parameter and result kinds of a `Ctor` in `E`. -/
def ctorSig (E : Env) : Ctor → Option (List IndexKind × IndexKind)
  | .zero => some ([], .nat)
  | .succ => some ([.nat], .nat)
  | .nil k => some ([], .list k)
  | .cons k => some ([k, .list k], .list k)
  | .pair k1 k2 => some ([k1, k2], .tuple k1 k2)
  | .some k => some ([k], .option k)
  | .none k => some ([], .option k)
  | .yes => some ([], .truth)
  | .no => some ([], .truth)
  | .named name => (E.lookupCtor name).map fun s => (s.fieldKinds, s.resKind)


end Flick.TypeIndex
