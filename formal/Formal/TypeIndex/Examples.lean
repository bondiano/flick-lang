import Formal.TypeIndex.Examples.MapLaws

namespace Flick.TypeIndex

/-! ## 4. Strict Positivity Rejections (`bad_roll_rejected`, `contra_bad_rejected`) -/

/-- `kind Bad = Roll (Bad -> Truth)` -/
def badRollDecl : KindDecl where
  name := "Bad"
  params := []
  ctors := [("Roll", [.arrow (.named "Bad") .truth])]

/-- **Direct negative occurrence rejected (`bad_roll_rejected`)**: `checkKindDecls`
rejects `kind Bad = Roll (Bad -> Truth)` and its field violates `StrictlyPos`. -/
theorem bad_roll_rejected :
    checkKindDecls [badRollDecl] = false ∧
      ¬ StrictlyPos (lookupPosFlag (inferParamPos [badRollDecl]))
          (fun x => inRecGroup [badRollDecl] "Bad" x = true)
          (.arrow (.named "Bad") .truth) := by
  refine ⟨rfl, ?_⟩
  intro hsp
  cases hsp with
  | arrow hdom _ =>
    exact hdom (.here rfl)

/-- `kind Contra a = MkContra (a -> Truth)` -/
def contraDecl : KindDecl where
  name := "Contra"
  params := ["a"]
  ctors := [("MkContra", [.arrow (.kvar "a") .truth])]

/-- `kind Bad2 = Roll2 (Contra Bad2)` -/
def contraBadDecl : KindDecl where
  name := "Bad2"
  params := []
  ctors := [("Roll2", [.app (.named "Contra") (.named "Bad2")])]

/-- **Indirect negative occurrence rejected (`contra_bad_rejected`)**: `checkKindDecls`
infers parameter `0` of `Contra` as non-positive and rejects `Contra Bad2`, and its
field violates `StrictlyPos`. -/
theorem contra_bad_rejected :
    checkKindDecls [contraDecl, contraBadDecl] = false ∧
      ¬ StrictlyPos (lookupPosFlag (inferParamPos [contraDecl, contraBadDecl]))
          (fun x => inRecGroup [contraDecl, contraBadDecl] "Bad2" x = true)
          (.app (.named "Contra") (.named "Bad2")) := by
  refine ⟨rfl, ?_⟩
  intro hsp
  cases hsp with
  | appUnmentioned hunm =>
    exact hunm (.appR (.here rfl))
  | appSelf hhd _ =>
    cases hhd with
    | headSelf hp => cases hp
  | appContainerUnm _ hunm =>
    exact hunm (.here rfl)
  | appContainerPos hhd hpos _ =>
    cases hhd with
    | headContainer _ => cases hpos

/-! ## 5. Counterexamples at the Conversion Boundary -/

/-- `type let Always _ = Yes` -/
def alwaysEq : Equation where
  name := "Always"
  paramKinds := [.truth]
  retKind := .truth
  params := [.any]
  body := yesTerm
  recursive := false

def alwaysEnv : Env where
  equations := [alwaysEq]

theorem alwaysEnv_valid : alwaysEnv.Valid := by
  refine ⟨rfl, ?_⟩
  intro name eq h
  simp only [alwaysEnv, Env.lookupEq, List.find?] at h
  cases h1 : (alwaysEq.name == name) with
  | true =>
    rw [h1] at h
    injection h with h
    subst h
    refine ⟨rfl, ⟨[], .cons .any .nil, ?_⟩, fun hr => by cases hr⟩
    exact HasKind.ctor (c := .yes) (args := []) (fks := []) (rk := .truth) rfl (Nat.le_refl 0) .nil
  | false =>
    rw [h1] at h
    cases h

/-- **Invalid inversion of noninjective application (`noninjective_app_counterexample`)**:
`Always Yes` and `Always No` are provably convertible (`Verdict.proved`), yet
inverting the `type let` call to equate `Yes` and `No` is unsound (`Yes ≠ No`,
`Verdict.disproved`). -/
theorem noninjective_app_counterexample :
    checkConv alwaysEnv 20
        (honestCert alwaysEnv 20 (.call "Always" [yesTerm]) (.call "Always" [noTerm])) = .proved ∧
      Conv alwaysEnv (.call "Always" [yesTerm]) (.call "Always" [noTerm]) ∧
      yesTerm ≠ noTerm ∧
      checkConv alwaysEnv 20 (honestCert alwaysEnv 20 yesTerm noTerm) = .disproved :=
  ⟨rfl,
   checkConv_sound (fuel := 20)
     (cert := honestCert alwaysEnv 20 (.call "Always" [yesTerm]) (.call "Always" [noTerm]))
     alwaysEnv_valid rfl,
   (fun h => by cases h),
   rfl⟩

/-- `type let Pick b thn els = if b then thn else els` -/
def pickEq : Equation where
  name := "Pick"
  paramKinds := [.truth, .type, .type]
  retKind := .type
  params := [.var "b", .var "thn", .var "els"]
  body := .if_ (.var 2) (.var 1) (.var 0)
  recursive := false

def intTyTerm : Term := .ctor (.named "Int") []
def optionCtorTerm : Term := .ctor (.named "Option") []

/-- `Patch t = Row.MapTypes Option t` -/
def patchTerm (t : Term) : Term :=
  .prim .rowMapTypes [optionCtorTerm, t]

def patchEnv : Env where
  ctors :=
    [ { name := "Int", fieldKinds := [], resKind := .type }
    , { name := "Option", fieldKinds := [.type], resKind := .type } ]
  equations := [pickEq]

theorem patchEnv_valid : patchEnv.Valid := by
  refine ⟨rfl, ?_⟩
  intro name eq h
  simp only [patchEnv, Env.lookupEq, List.find?] at h
  cases h1 : (pickEq.name == name) with
  | true =>
    rw [h1] at h
    injection h with h
    subst h
    refine ⟨rfl, ⟨[.truth, .type, .type], .cons .var (.cons .var (.cons .var .nil)), ?_⟩,
      fun hr => by cases hr⟩
    exact .if_ (.var rfl) (.var rfl) (.var rfl)
  | false =>
    rw [h1] at h
    cases h

/-- `Patch Int` is well-kinded at `.type` (via `Option : Type -> Type <= Type ~> Type`),
yet outside `Row.MapTypes`'s closed-record domain. -/
theorem patchInt_well_kinded : HasKind patchEnv [] (patchTerm intTyTerm) .type := by
  have hInt : HasKind patchEnv [] intTyTerm .type :=
    HasKind.ctor (c := .named "Int") (args := []) (fks := []) (rk := .type) rfl (Nat.le_refl 0) .nil
  have hOptArrow : HasKind patchEnv [] optionCtorTerm (.arrow .type .type) :=
    HasKind.ctor (c := .named "Option") (args := []) (fks := [.type]) (rk := .type)
      rfl (Nat.zero_le 1) .nil
  have hOptFun : HasKind patchEnv [] optionCtorTerm (.fun .type .type) :=
    .sub hOptArrow (.arrow_fun (.refl .type) (.refl .type))
  have hp := HasKind.prim (E := patchEnv) (Γ := []) (op := .rowMapTypes)
    (args := [optionCtorTerm, intTyTerm]) (Nat.le_refl 2) (.cons hOptFun (.cons hInt .nil))
  simpa [PrimOp.paramKinds, PrimOp.retKind, funArrowKind, patchTerm] using hp

/-- **Unselected record obligation under lazy branch (`unselected_record_obligation_lazy`)**:
`Pick Yes Int (Patch Int)` leaves the unselected `else` branch suspended, normalizes
to `Int`, and verifies with `Verdict.proved`. -/
theorem unselected_record_obligation_lazy :
    evalNorm patchEnv 40 (.call "Pick" [yesTerm, intTyTerm, patchTerm intTyTerm]) =
      some intTyTerm ∧
    checkConv patchEnv 40
      (honestCert patchEnv 40
        (.call "Pick" [yesTerm, intTyTerm, patchTerm intTyTerm]) intTyTerm) = .proved ∧
    Conv patchEnv (.call "Pick" [yesTerm, intTyTerm, patchTerm intTyTerm]) intTyTerm :=
  ⟨rfl,
   rfl,
   checkConv_sound (fuel := 40)
     (cert := honestCert patchEnv 40 (.call "Pick" [yesTerm, intTyTerm, patchTerm intTyTerm]) intTyTerm)
     patchEnv_valid rfl⟩

/-- **Selected domain stop is never reflexive (`domain_stop_not_reflexive`)**:
selecting `Pick No Int (Patch Int)` stops with `EvalResult.domainErr`, and even the
syntactically identical obligation `Patch Int ~ Patch Int` is rejected with
`Verdict.outsideDomain` for every candidate trace pair. -/
theorem domain_stop_not_reflexive :
    normTraced patchEnv 40 (.call "Pick" [noTerm, intTyTerm, patchTerm intTyTerm]) = .domainErr ∧
    (∀ trL trR,
      checkConv patchEnv 40
        { lhs := patchTerm intTyTerm
          rhs := patchTerm intTyTerm
          equations := (honestCert patchEnv 40 intTyTerm intTyTerm).equations
          lhsTrace := trL
          rhsTrace := trR } = .outsideDomain) := by
  refine ⟨rfl, ?_⟩
  intro _ _
  rfl

/-! ## 6. Forged Conversion Witness Rejection -/

/-- Certificate with a forged equation digest on `"Map"`. -/
def forgedDigestCert : ConvCert :=
  { mapNotCert with
    equations := mapNotCert.equations.map fun ceq =>
      if ceq.eq.name == "Map" then { ceq with digest := ceq.digest + 1 }
      else ceq }

/-- **Forged equation digest rejected (`forged_witness_digest_rejected`)**:
tampering with an equation digest causes independent replay to return
`Verdict.invalidCertificate`. -/
theorem forged_witness_digest_rejected :
    checkConv mapNotEnv 60 forgedDigestCert = .invalidCertificate := rfl

/-- Certificate with a forged reduction step trace. -/
def forgedStepCert : ConvCert :=
  { mapNotCert with lhsTrace := [.call "Map"] }

/-- **Forged reduction trace rejected (`forged_witness_step_rejected`)**:
tampering with the recorded reduction steps causes independent replay to return
`Verdict.invalidCertificate`. -/
theorem forged_witness_step_rejected :
    checkConv mapNotEnv 60 forgedStepCert = .invalidCertificate := rfl

end Flick.TypeIndex
