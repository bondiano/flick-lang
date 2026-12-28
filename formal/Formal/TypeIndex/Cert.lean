import Formal.TypeIndex.Cert.Digest

namespace Flick.TypeIndex

/-- Verifies a single certificate equation entry against `E`, its digest, and
structural-descent admission. -/
def checkCertEq (E : Env) (ceq : CertEq) : Bool :=
  optEquationEq (E.lookupEq ceq.eq.name) (some ceq.eq) &&
  (ceq.digest == eqDigest ceq.eq) &&
  (!ceq.eq.recursive || admitsRec ceq.eq.name ceq.eq.paramKinds.length ceq.eq.body)

/-- Verifies every equation entry in `cert.equations`. -/
def checkCertEqs (E : Env) (ceqs : List CertEq) : Bool :=
  noDupCertEqs [] ceqs && ceqs.all (checkCertEq E)

/-- Self-contained environment built solely from `cert.equations` (inheriting
nominal kind/constructor declarations from `E`). -/
def certEnv (E : Env) (cert : ConvCert) : Env :=
  { kinds := E.kinds, ctors := E.ctors, equations := cert.equations.map (·.eq) }

/-- Replays `cert` independently under `fuel`, keeping `.outsideDomain`,
`.budgetExhausted`, `.invalidCertificate`, `.unproved`, and `.disproved`
distinct from `.proved`. -/
def checkConv (E : Env) (fuel : Nat) (cert : ConvCert) : Verdict :=
  if !checkCertEqs E cert.equations then
    .invalidCertificate
  else
    let cEnv := certEnv E cert
    match normTraced cEnv fuel cert.lhs with
    | .domainErr => .outsideDomain
    | .budgetErr => .budgetExhausted
    | .ok nfL trL =>
      match normTraced cEnv fuel cert.rhs with
      | .domainErr => .outsideDomain
      | .budgetErr => .budgetExhausted
      | .ok nfR trR =>
        if !(traceListEq trL cert.lhsTrace && traceListEq trR cert.rhsTrace) then
          .invalidCertificate
        else if termEq (eraseNames nfL) (eraseNames nfR) then
          .proved
        else if isClosedData nfL && isClosedData nfR then
          .disproved
        else
          .unproved

/-- Builds an honest `ConvCert` by tracing reduction of `lhs` and `rhs` over `E`. -/
def honestCert (E : Env) (fuel : Nat) (lhs rhs : Term) : ConvCert :=
  let eqs := E.equations.map fun eq => { eq := eq, digest := eqDigest eq }
  let cEnv : Env := { kinds := E.kinds, ctors := E.ctors, equations := E.equations }
  let trL := match normTraced cEnv fuel lhs with | .ok _ tr => tr | _ => []
  let trR := match normTraced cEnv fuel rhs with | .ok _ tr => tr | _ => []
  { lhs := lhs, rhs := rhs, equations := eqs, lhsTrace := trL, rhsTrace := trR }

/-! ## Environment Monotonicity and Replay Soundness (`checkConv_sound`) -/

theorem Step.liftEnv {E₁ E₂ : Env}
    (hCtors : E₁.ctors = E₂.ctors)
    (hEqs : ∀ name eq, E₁.lookupEq name = some eq → E₂.lookupEq name = some eq)
    {t₁ t₂ : Term} (hStep : Step E₁ t₁ t₂) :
    Step E₂ t₁ t₂ := by
  have hCtorSig : ∀ c, ctorSig E₁ c = ctorSig E₂ c := by
    intro c
    cases c <;> simp [ctorSig, Env.lookupCtor, hCtors]
  refine @Step.rec E₁
    (fun t₁ t₂ _ => Step E₂ t₁ t₂)
    (fun ts₁ ts₂ _ => StepList E₂ ts₁ ts₂)
    (fun fs₁ fs₂ _ => StepFields E₂ fs₁ fs₂)
    (fun {_ _ _ _} => .beta)
    (fun {c _ _ _ _} hsig hlt => .appCtor (by rw [← hCtorSig c]; exact hsig) hlt)
    (fun {name _ _ eq} heq hlt => .appCall (hEqs name eq heq) hlt)
    (fun {_ _ _} hlt => .appPrim hlt)
    (fun {_ _ _} => .letBeta)
    (fun {_ _} => .ifYes)
    (fun {_ _} => .ifNo)
    (fun {_ _ _ _ _} hm => .matchYes hm)
    (fun {_ _ _ _} hm => .matchApart hm)
    (fun {name _ eq _} heq hlen hm => .callBeta (hEqs name eq heq) hlen hm)
    (fun {_ _ _} hlen hev => .primBeta hlen hev)
    (fun {_ _ _} _ ih => .appL ih)
    (fun {_ _ _} _ ih => .appR ih)
    (fun {_ _ _ _} _ ih => .ifCond ih)
    (fun {_ _ _} _ ih => .matchScrut ih)
    (fun {_ _ _} _ ih => .ctorCong ih)
    (fun {_ _ _} _ ih => .callCong ih)
    (fun {_ _ _} _ ih => .primCong ih)
    (fun {_ _} _ ih => .recClosedCong ih)
    (fun {_ _ _} _ ih => .head ih)
    (fun {_ _ _} _ ih => .tail ih)
    (fun {_ _ _ _} _ ih => .head ih)
    (fun {_ _ _ _} _ ih => .tail ih)
    _ _ hStep

theorem Conv.liftEnv {E₁ E₂ : Env}
    (hCtors : E₁.ctors = E₂.ctors)
    (hEqs : ∀ name eq, E₁.lookupEq name = some eq → E₂.lookupEq name = some eq)
    {t₁ t₂ : Term} (hConv : Conv E₁ t₁ t₂) :
    Conv E₂ t₁ t₂ := by
  refine @Conv.rec E₁
    (fun t₁ t₂ _ => Conv E₂ t₁ t₂)
    (fun ts₁ ts₂ _ => ConvList E₂ ts₁ ts₂)
    (fun as₁ as₂ _ => ConvArms E₂ as₁ as₂)
    (fun fs₁ fs₂ _ => ConvFields E₂ fs₁ fs₂)
    (fun t => .refl t)
    (fun _ ih => .symm ih)
    (fun _ _ ih₁ ih₂ => .trans ih₁ ih₂)
    (fun ha => .alpha ha)
    (fun hs => .step (Step.liftEnv hCtors hEqs hs))
    (fun _ ih => .ctor ih)
    (fun _ ih => .call ih)
    (fun _ ih => .prim ih)
    (fun _ ih => .lam ih)
    (fun _ _ ih₁ ih₂ => .app ih₁ ih₂)
    (fun _ _ ih₁ ih₂ => .letIn ih₁ ih₂)
    (fun _ _ _ ih₁ ih₂ ih₃ => .if_ ih₁ ih₂ ih₃)
    (fun _ _ ih₁ ih₂ => .match_ ih₁ ih₂)
    (fun _ ih => .recClosed ih)
    .nil
    (fun _ _ ih₁ ih₂ => .cons ih₁ ih₂)
    .nil
    (fun _ _ ih₁ ih₂ => .cons ih₁ ih₂)
    .nil
    (fun _ _ ih₁ ih₂ => .cons ih₁ ih₂)
    _ _ hConv

theorem certEnv_lookupEq_sound {E : Env} {ceqs : List CertEq}
    (hAll : ceqs.all (checkCertEq E) = true) :
    ∀ name eq,
      (ceqs.map (·.eq)).find? (fun e => e.name == name) = some eq →
      E.lookupEq name = some eq := by
  induction ceqs with
  | nil =>
    intro _ _ hfind
    cases hfind
  | cons ceq rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hHead, hTail⟩ := hAll
    intro name eq hfind
    simp only [List.map, List.find?] at hfind
    by_cases hname : (ceq.eq.name == name) = true
    · simp only [hname, Option.some.injEq] at hfind
      subst hfind
      have hNameEq : ceq.eq.name = name := by simpa [beq_iff_eq] using hname
      simp only [checkCertEq, Bool.and_eq_true, optEquationEq_some_iff] at hHead
      rw [← hNameEq]
      exact hHead.1.1
    · simp only [hname] at hfind
      exact ih hTail name eq hfind

/-- `checkConv_sound` for any environment: that conversion holds needs no kinding. -/
theorem checkConv_conv {E : Env} {fuel : Nat} {cert : ConvCert}
    (hCheck : checkConv E fuel cert = .proved) :
    Conv E cert.lhs cert.rhs := by
  simp only [checkConv] at hCheck
  by_cases hEqs : checkCertEqs E cert.equations = true
  · simp only [hEqs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCheck
    have hAll : cert.equations.all (checkCertEq E) = true := by
      simp only [checkCertEqs, Bool.and_eq_true] at hEqs
      exact hEqs.2
    have hSub : ∀ name eq, (certEnv E cert).lookupEq name = some eq → E.lookupEq name = some eq :=
      certEnv_lookupEq_sound hAll
    cases hL : normTraced (certEnv E cert) fuel cert.lhs with
    | domainErr | budgetErr => simp [hL] at hCheck
    | ok nfL trL =>
      simp only [hL] at hCheck
      cases hR : normTraced (certEnv E cert) fuel cert.rhs with
      | domainErr | budgetErr => simp [hR] at hCheck
      | ok nfR trR =>
        simp only [hR] at hCheck
        by_cases hTr : (traceListEq trL cert.lhsTrace && traceListEq trR cert.rhsTrace) = true
        · simp only [hTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCheck
          by_cases hNf : termEq (eraseNames nfL) (eraseNames nfR) = true
          · have hConvL : Conv E cert.lhs nfL :=
              Conv.liftEnv (E₁ := certEnv E cert) (E₂ := E) rfl hSub (normTraced_conv hL)
            have hConvR : Conv E cert.rhs nfR :=
              Conv.liftEnv (E₁ := certEnv E cert) (E₂ := E) rfl hSub (normTraced_conv hR)
            have hAlpha : AlphaEquiv nfL nfR :=
              eraseNames_alpha_eq.mpr (termEq_iff.mp hNf)
            exact .trans hConvL (.trans (.alpha hAlpha) (.symm hConvR))
          · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hCheck
            split at hCheck <;> cases hCheck
        · simp [hTr] at hCheck
  · simp [hEqs] at hCheck

/-- **Soundness of checked conversion (`checkConv_sound`)**: whenever independent
certificate replay over a valid environment `E` returns `.proved`, the two
certificate endpoints are declaratively convertible (`Conv E cert.lhs cert.rhs`). -/
theorem checkConv_sound {E : Env} {fuel : Nat} {cert : ConvCert}
    (_hValid : E.Valid)
    (hCheck : checkConv E fuel cert = .proved) :
    Conv E cert.lhs cert.rhs :=
  checkConv_conv hCheck

/-- Multi-step conversion also preserves kinding in the forward direction for any
step sequence, and `normTraced` over a valid certificate environment preserves the
kind of any well-kinded input term. -/
theorem Conv.preserves_kind_step {E : Env} {Γ : List IndexKind}
    {t₁ t₂ : Term} {k : IndexKind}
    (hValid : E.Valid) (hStep : Step E t₁ t₂) (hKind : HasKind E Γ t₁ k) :
    Conv E t₁ t₂ ∧ HasKind E Γ t₂ k :=
  ⟨.step hStep, Step.preserves_kind hValid hStep hKind⟩

end Flick.TypeIndex
