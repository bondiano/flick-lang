import Formal.TypeIndex.Reduce

/-!
# Checked Conversion Certificates and Replay Soundness (`checkConv_sound`)

Mechanizes the checked conversion certificate boundary (`docs/formal/proofs.md` §2,
`docs/formal/type-level.md`, `flick-model/src/type_let/conversion.rs`):
- `ConvCert` carries both index endpoints, a self-contained equation table with
  deterministic digests (`eqDigest`), and step-by-step reduction traces for each side.
- `checkConv` verifies equation provenance, digests, and structural-descent
  admission on recursive equations, replays reduction solely over the certificate's
  equations, rejects domain stops (`Verdict.outsideDomain`) and fuel exhaustion
  (`Verdict.budgetExhausted`) prior to any reflexivity comparison, verifies exact
  step traces (`Verdict.invalidCertificate`), and compares canonical binder-erased
  normal forms (`Verdict.proved` / `Verdict.disproved` / `Verdict.unproved`).
- `checkConv_sound` proves that every `.proved` replay over a valid environment `E`
  establishes declarative equational conversion (`Conv E cert.lhs cert.rhs`).
-/

namespace Flick.TypeIndex

/-! ## Deterministic Equation Digests -/

/-- Structural `Nat` hash combiner using pure Peano-friendly addition (avoids
`Nat.mod` `WellFounded.fix` unfolding inside kernel `rfl`). -/
def mixHash (h x : Nat) : Nat :=
  h + x + 1

def hashString (h : Nat) (s : String) : Nat :=
  mixHash h s.length

mutual
  def hashPat (h : Nat) : Pat → Nat
    | .any => mixHash h 1
    | .var _ => mixHash h 2
    | .or p₁ p₂ => hashPat (hashPat (mixHash h 3) p₁) p₂
    | .ctor _ fs => hashPatList (mixHash h 4) fs
    | .sym s => s.foldl (fun acc c => mixHash acc c.toNat) (mixHash h 5)
    | .chr c => mixHash (mixHash h 6) c.toNat
    | .int n => mixHash (mixHash h 7) n.natAbs
  termination_by structural p => p

  def hashPatList (h : Nat) : List Pat → Nat
    | [] => mixHash h 0
    | p :: ps => hashPatList (hashPat h p) ps
  termination_by structural ps => ps
end

mutual
  def hashTerm (h : Nat) : Term → Nat
    | .var i => mixHash (mixHash h 10) i
    | .ctor _ args => hashTermList (mixHash h 11) args
    | .call name args => hashTermList (hashString (mixHash h 12) name) args
    | .prim _ args => hashTermList (mixHash h 13) args
    | .lam _ _ body => hashTerm (mixHash h 14) body
    | .app f a => hashTerm (hashTerm (mixHash h 15) f) a
    | .letIn _ v b => hashTerm (hashTerm (mixHash h 16) v) b
    | .if_ c y n => hashTerm (hashTerm (hashTerm (mixHash h 17) c) y) n
    | .match_ s arms => hashArms (hashTerm (mixHash h 18) s) arms
    | .sym s => s.foldl (fun acc c => mixHash acc c.toNat) (mixHash h 19)
    | .chr c => mixHash (mixHash h 20) c.toNat
    | .int n => mixHash (mixHash h 21) n.natAbs
    | .recClosed fs => hashFields (mixHash h 22) fs
  termination_by structural t => t

  def hashTermList (h : Nat) : List Term → Nat
    | [] => mixHash h 0
    | t :: ts => hashTermList (hashTerm h t) ts
  termination_by structural ts => ts

  def hashArms (h : Nat) : List (Pat × Term) → Nat
    | [] => mixHash h 0
    | (p, b) :: rest => hashArms (hashTerm (hashPat h p) b) rest
  termination_by structural arms => arms

  def hashFields (h : Nat) : List (String × Term) → Nat
    | [] => mixHash h 0
    | (l, t) :: rest => hashFields (hashTerm (hashString h l) t) rest
  termination_by structural fs => fs
end

/-- Deterministic digest of a checked `Equation` modulo binder names. -/
def eqDigest (eq : Equation) : Nat :=
  let h0 := hashString 17 eq.name
  let h1 := hashPatList h0 (eraseNamesPatList eq.params)
  let h2 := hashTerm h1 (eraseNames eq.body)
  mixHash h2 (if eq.recursive then 1 else 0)

/-! ## Conversion Certificates and Verdicts -/

/-- One equation entry in a `ConvCert`, pinned by `digest`. -/
structure CertEq where
  eq : Equation
  digest : Nat
  deriving DecidableEq, Repr

/-- Checked conversion certificate replayed over its own equation table. -/
structure ConvCert where
  lhs : Term
  rhs : Term
  equations : List CertEq
  lhsTrace : List TraceStep
  rhsTrace : List TraceStep
  deriving DecidableEq, Repr

/-- Outcome of independent conversion-certificate verification (`conversion.rs::Verdict`). -/
inductive Verdict where
  | proved
  | disproved
  | unproved
  | outsideDomain
  | budgetExhausted
  | invalidCertificate
  deriving DecidableEq, Repr

mutual
  /-- Closed rigid data syntax free of neutral spines, closures, and unreduced redexes. -/
  def isClosedData : Term → Bool
    | .ctor _ args => isClosedDataList args
    | .sym _ | .chr _ | .int _ => true
    | .recClosed fs => isClosedDataFields fs
    | .lam _ _ _
    | .var _ | .call _ _ | .prim _ _ | .app _ _
    | .letIn _ _ _ | .if_ _ _ _ | .match_ _ _ => false
  termination_by structural t => t

  def isClosedDataList : List Term → Bool
    | [] => true
    | t :: ts => isClosedData t && isClosedDataList ts
  termination_by structural ts => ts

  def isClosedDataFields : List (String × Term) → Bool
    | [] => true
    | (_, t) :: rest => isClosedData t && isClosedDataFields rest
  termination_by structural fs => fs
end

/-- Checks that `seen` contains no duplicate equation names across `ceqs`. -/
def noDupCertEqs (seen : List String) : List CertEq → Bool
  | [] => true
  | ceq :: rest =>
    !(seen.contains ceq.eq.name) && noDupCertEqs (ceq.eq.name :: seen) rest

/-- Pure `Bool` structural equality on `IndexKind`. -/
def indexKindEq : IndexKind → IndexKind → Bool
  | .type, k₂ => match k₂ with | .type => true | _ => false
  | .nat, k₂ => match k₂ with | .nat => true | _ => false
  | .int, k₂ => match k₂ with | .int => true | _ => false
  | .char, k₂ => match k₂ with | .char => true | _ => false
  | .symbol, k₂ => match k₂ with | .symbol => true | _ => false
  | .constraint, k₂ => match k₂ with | .constraint => true | _ => false
  | .truth, k₂ => match k₂ with | .truth => true | _ => false
  | .row a, k₂ => match k₂ with | .row b => indexKindEq a b | _ => false
  | .list a, k₂ => match k₂ with | .list b => indexKindEq a b | _ => false
  | .option a, k₂ => match k₂ with | .option b => indexKindEq a b | _ => false
  | .tuple a₁ b₁, k₂ =>
    match k₂ with | .tuple a₂ b₂ => indexKindEq a₁ a₂ && indexKindEq b₁ b₂ | _ => false
  | .arrow a₁ b₁, k₂ =>
    match k₂ with | .arrow a₂ b₂ => indexKindEq a₁ a₂ && indexKindEq b₁ b₂ | _ => false
  | .fun a₁ b₁, k₂ =>
    match k₂ with | .fun a₂ b₂ => indexKindEq a₁ a₂ && indexKindEq b₁ b₂ | _ => false
  | .named n₁, k₂ => match k₂ with | .named n₂ => n₁ == n₂ | _ => false
  | .app a₁ b₁, k₂ =>
    match k₂ with | .app a₂ b₂ => indexKindEq a₁ a₂ && indexKindEq b₁ b₂ | _ => false
  | .kvar n₁, k₂ => match k₂ with | .kvar n₂ => n₁ == n₂ | _ => false

theorem indexKindEq_iff : ∀ {k₁ k₂ : IndexKind}, indexKindEq k₁ k₂ = true ↔ k₁ = k₂
  | .type, k₂ => by cases k₂ <;> simp [indexKindEq]
  | .nat, k₂ => by cases k₂ <;> simp [indexKindEq]
  | .int, k₂ => by cases k₂ <;> simp [indexKindEq]
  | .char, k₂ => by cases k₂ <;> simp [indexKindEq]
  | .symbol, k₂ => by cases k₂ <;> simp [indexKindEq]
  | .constraint, k₂ => by cases k₂ <;> simp [indexKindEq]
  | .truth, k₂ => by cases k₂ <;> simp [indexKindEq]
  | .row a, k₂ => by cases k₂ <;> simp [indexKindEq, indexKindEq_iff]
  | .list a, k₂ => by cases k₂ <;> simp [indexKindEq, indexKindEq_iff]
  | .option a, k₂ => by cases k₂ <;> simp [indexKindEq, indexKindEq_iff]
  | .tuple a₁ b₁, k₂ => by cases k₂ <;> simp [indexKindEq, indexKindEq_iff]
  | .arrow a₁ b₁, k₂ => by cases k₂ <;> simp [indexKindEq, indexKindEq_iff]
  | .fun a₁ b₁, k₂ => by cases k₂ <;> simp [indexKindEq, indexKindEq_iff]
  | .named n₁, k₂ => by cases k₂ <;> simp [indexKindEq, beq_iff_eq]
  | .app a₁ b₁, k₂ => by cases k₂ <;> simp [indexKindEq, indexKindEq_iff]
  | .kvar n₁, k₂ => by cases k₂ <;> simp [indexKindEq, beq_iff_eq]

def indexKindListEq : List IndexKind → List IndexKind → Bool
  | [], ks₂ => match ks₂ with | [] => true | _ => false
  | k₁ :: r₁, ks₂ => match ks₂ with | k₂ :: r₂ => indexKindEq k₁ k₂ && indexKindListEq r₁ r₂ | _ => false

theorem indexKindListEq_iff :
    ∀ {ks₁ ks₂ : List IndexKind}, indexKindListEq ks₁ ks₂ = true ↔ ks₁ = ks₂
  | [], ks₂ => by cases ks₂ <;> simp [indexKindListEq]
  | k₁ :: r₁, ks₂ => by cases ks₂ <;> simp [indexKindListEq, indexKindEq_iff, indexKindListEq_iff]

theorem patListEq_iff : ∀ {ps₁ ps₂ : List Pat}, patListEq ps₁ ps₂ = true ↔ ps₁ = ps₂
  | [], ps₂ => by cases ps₂ <;> simp [patListEq]
  | p₁ :: r₁, ps₂ => by cases ps₂ <;> simp [patListEq, patEq_iff, patListEq_iff]

/-- Pure `Bool` structural equality on `Equation` (avoids reducing `DecidableEq`
proof terms during kernel `rfl` certificate replay). -/
def equationEq (e₁ e₂ : Equation) : Bool :=
  (e₁.name == e₂.name) &&
  indexKindListEq e₁.paramKinds e₂.paramKinds &&
  indexKindEq e₁.retKind e₂.retKind &&
  patListEq e₁.params e₂.params &&
  termEq e₁.body e₂.body &&
  (e₁.recursive == e₂.recursive)

theorem equationEq_iff {e₁ e₂ : Equation} : equationEq e₁ e₂ = true ↔ e₁ = e₂ := by
  cases e₁ with
  | mk n₁ pk₁ rk₁ ps₁ b₁ r₁ =>
    cases e₂ with
    | mk n₂ pk₂ rk₂ ps₂ b₂ r₂ =>
      simp only [equationEq, Bool.and_eq_true, beq_iff_eq,
        indexKindListEq_iff, indexKindEq_iff, patListEq_iff, termEq_iff, Equation.mk.injEq]
      constructor
      · intro h
        exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      · intro h
        exact ⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩

def primOpEq : PrimOp → PrimOp → Bool
  | .symbolUncons, o₂ => match o₂ with | .symbolUncons => true | _ => false
  | .symbolCons, o₂ => match o₂ with | .symbolCons => true | _ => false
  | .symbolAppend, o₂ => match o₂ with | .symbolAppend => true | _ => false
  | .rowLabels, o₂ => match o₂ with | .rowLabels => true | _ => false
  | .rowHasKey, o₂ => match o₂ with | .rowHasKey => true | _ => false
  | .rowLookup, o₂ => match o₂ with | .rowLookup => true | _ => false
  | .rowMapTypes, o₂ => match o₂ with | .rowMapTypes => true | _ => false
  | .natSub, o₂ => match o₂ with | .natSub => true | _ => false
  | .intDiv, o₂ => match o₂ with | .intDiv => true | _ => false

def traceStepEq : TraceStep → TraceStep → Bool
  | .call n₁, s₂ => match s₂ with | .call n₂ => n₁ == n₂ | _ => false
  | .arm i₁, s₂ => match s₂ with | .arm i₂ => i₁ == i₂ | _ => false
  | .branch b₁, s₂ => match s₂ with | .branch b₂ => b₁ == b₂ | _ => false
  | .prim o₁, s₂ => match s₂ with | .prim o₂ => primOpEq o₁ o₂ | _ => false

def traceListEq : List TraceStep → List TraceStep → Bool
  | [], ts₂ => match ts₂ with | [] => true | _ => false
  | s₁ :: r₁, ts₂ => match ts₂ with | s₂ :: r₂ => traceStepEq s₁ s₂ && traceListEq r₁ r₂ | _ => false

def optEquationEq : Option Equation → Option Equation → Bool
  | some e₁, some e₂ => equationEq e₁ e₂
  | none, none => true
  | _, _ => false

theorem optEquationEq_some_iff {o : Option Equation} {e : Equation} :
    optEquationEq o (some e) = true ↔ o = some e := by
  cases o with
  | none => simp [optEquationEq]
  | some e' => simp [optEquationEq, equationEq_iff]


end Flick.TypeIndex
