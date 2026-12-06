import Formal.TypeIndex.Cert

/-!
# Higher-Order Index Examples, Laws, and Boundary Counterexamples

Mechanizes the canonical positive examples, inductive equational/operational laws,
strict-positivity rejections, and conversion-boundary counterexamples required by
`docs/formal/type-level.md` and `docs/formal/proofs.md`:
- `map_not_yes_no`: closed higher-order `Map Not [Yes, No] = [No, Yes]` proved by `rfl`.
- `map_id_blocked`: open `Map Id xs` stays neutral (`IsNeutral`) and `.unproved`.
- `map_id_law_conv` & `map_id_law_eval`: `Map Id xs` equals `xs` for all lists, proved
  by induction.
- `bad_roll_rejected` & `contra_bad_rejected`: direct (`Roll (Bad -> Truth)`) and
  indirect (`Contra Bad`) negative occurrences rejected by `checkKindDecls` and
  refuted in `StrictlyPos`.
- `noninjective_app_counterexample`: `Always Yes ~ Always No` is `.proved` while
  `Yes ~ No` is `.disproved` (`Yes ≠ No`).
- `unselected_record_obligation_lazy` vs `domain_stop_not_reflexive`: unselected
  `Patch Int` under lazy `Pick Yes Int (Patch Int)` normalizes to `Int`, whereas
  selected `Pick No Int (Patch Int)` and `Patch Int ~ Patch Int` stop with
  `.domainErr` / `.outsideDomain` prior to reflexivity.
- `forged_witness_digest_rejected` & `forged_witness_step_rejected`: tampered
  equation digests and tampered reduction traces are rejected with
  `Verdict.invalidCertificate`.
-/

namespace Flick.TypeIndex

/-! ## Shared Terms and Equations (`Not`, `Id`, `Map`) -/

def yesTerm : Term := .ctor .yes []
def noTerm : Term := .ctor .no []

/-- `type let Not b = match b { Yes -> No, No -> Yes }` -/
def notEq : Equation where
  name := "Not"
  paramKinds := [.truth]
  retKind := .truth
  params := [.var "b"]
  body := .match_ (.var 0)
    [ (.ctor .yes [], noTerm)
    , (.ctor .no [], yesTerm) ]
  recursive := false

/-- `type let Id x = x` at kind `k`. -/
def idEq (k : IndexKind) : Equation where
  name := "Id"
  paramKinds := [k]
  retKind := k
  params := [.var "x"]
  body := .var 0
  recursive := false

/-- `type let Map f xs = match xs { [] -> [], y :: ys -> f y :: Map f ys }`
Specialized at parameter kinds `(a ~> b) ~> List a ~> List b`.
Outer-to-inner parameter bindings `[f, xs]` place `xs` at `.var 0` and `f` at `.var 1`;
inside the `cons` arm `[y, ys]`, `ys` is `.var 0`, `y` is `.var 1`, `xs` is `.var 2`,
and `f` is `.var 3`. -/
def mapEq (a b : IndexKind) : Equation where
  name := "Map"
  paramKinds := [.fun a b, .list a]
  retKind := .list b
  params := [.var "f", .var "xs"]
  body := .match_ (.var 0)
    [ (.ctor .nil [], .ctor (.nil b) [])
    , (.ctor .cons [.var "y", .var "ys"],
       .ctor (.cons b)
         [ .app (.var 3) (.var 1)
         , .call "Map" [.var 3, .var 0] ]) ]
  recursive := true

def mapNotEnv : Env where
  equations := [notEq, mapEq .truth .truth]

def mapIdEnv (k : IndexKind) : Env where
  equations := [idEq k, mapEq k k]

theorem notEq_valid {E : Env} : Equation.Valid E notEq := by
  refine ⟨rfl, ⟨[.truth], .cons .var .nil, ?_⟩, fun h => by cases h⟩
  have hYes : HasKind E [.truth] yesTerm .truth :=
    HasKind.ctor (c := .yes) (args := []) (fks := []) (rk := .truth) rfl (Nat.le_refl 0) .nil
  have hNo : HasKind E [.truth] noTerm .truth :=
    HasKind.ctor (c := .no) (args := []) (fks := []) (rk := .truth) rfl (Nat.le_refl 0) .nil
  exact .match_ (.var rfl)
    (.cons .yes hNo (.cons .no hYes .nil))

theorem idEq_valid {E : Env} (k : IndexKind) : Equation.Valid E (idEq k) :=
  ⟨rfl, ⟨[k], .cons .var .nil, .var rfl⟩, fun h => by cases h⟩

theorem mapEq_admitsRec (a b : IndexKind) :
    admitsRec "Map" 2 (mapEq a b).body = true := rfl

theorem mapEq_valid {E : Env} {a b : IndexKind}
    (hLookup : E.lookupEq "Map" = some (mapEq a b)) :
    Equation.Valid E (mapEq a b) := by
  refine ⟨rfl, ⟨[.fun a b, .list a], .cons .var (.cons .var .nil), ?_⟩,
    fun _ => mapEq_admitsRec a b⟩
  have hNilArm : HasKind E ([].reverse ++ [.list a, .fun a b]) (.ctor (.nil b) []) (.list b) :=
    HasKind.ctor (c := .nil b) (args := []) (fks := []) (rk := .list b) rfl (Nat.le_refl 0) .nil
  let Γcons : List IndexKind := [a, .list a].reverse ++ [.list a, .fun a b]
  have hf : HasKind E Γcons (.var 3) (.fun a b) := .var rfl
  have hy : HasKind E Γcons (.var 1) a := .var rfl
  have hys : HasKind E Γcons (.var 0) (.list a) := .var rfl
  have hHead : HasKind E Γcons (.app (.var 3) (.var 1)) b := .app hf hy
  have hTail : HasKind E Γcons (.call "Map" [.var 3, .var 0]) (.list b) := by
    have hc := HasKind.call (E := E) (Γ := Γcons) (name := "Map")
      (args := [.var 3, .var 0]) hLookup (Nat.le_refl 2) (.cons hf (.cons hys .nil))
    simpa [mapEq, funArrowKind] using hc
  have hConsArm : HasKind E Γcons
      (.ctor (.cons b) [.app (.var 3) (.var 1), .call "Map" [.var 3, .var 0]]) (.list b) :=
    HasKind.ctor (c := .cons b) (args := [.app (.var 3) (.var 1), .call "Map" [.var 3, .var 0]])
      (fks := [b, .list b]) (rk := .list b) rfl (Nat.le_refl 2) (.cons hHead (.cons hTail .nil))
  exact .match_ (.var rfl)
    (.cons .nil hNilArm (.cons (.cons .var .var) hConsArm .nil))

theorem mapNotEnv_valid : mapNotEnv.Valid := by
  refine ⟨rfl, ?_⟩
  intro name eq h
  simp only [mapNotEnv, Env.lookupEq, List.find?] at h
  cases h1 : (notEq.name == name) with
  | true =>
    rw [h1] at h
    injection h with h
    subst h
    exact notEq_valid
  | false =>
    rw [h1] at h
    cases h2 : ((mapEq .truth .truth).name == name) with
    | true =>
      rw [h2] at h
      injection h with h
      subst h
      exact mapEq_valid rfl
    | false =>
      rw [h2] at h
      cases h

theorem mapIdEnv_valid (k : IndexKind) : (mapIdEnv k).Valid := by
  refine ⟨rfl, ?_⟩
  intro name eq h
  simp only [mapIdEnv, Env.lookupEq, List.find?] at h
  cases h1 : ((idEq k).name == name) with
  | true =>
    rw [h1] at h
    injection h with h
    subst h
    exact idEq_valid k
  | false =>
    rw [h1] at h
    cases h2 : ((mapEq k k).name == name) with
    | true =>
      rw [h2] at h
      injection h with h
      subst h
      exact mapEq_valid rfl
    | false =>
      rw [h2] at h
      cases h

/-! ## 1. Closed Higher-Order Map (`map_not_yes_no`, proved by `rfl`) -/

/-- **Closed boolean-list map (`map_not_yes_no`)**: `Map Not [Yes, No]` normalizes
to `[No, Yes]` directly by kernel definitional equality (`rfl`). -/
theorem map_not_yes_no :
    evalNorm mapNotEnv 60 (.call "Map" [.call "Not" [], ofList .truth [yesTerm, noTerm]]) =
      some (ofList .truth [noTerm, yesTerm]) := rfl

def mapNotCert : ConvCert :=
  honestCert mapNotEnv 60
    (.call "Map" [.call "Not" [], ofList .truth [yesTerm, noTerm]])
    (ofList .truth [noTerm, yesTerm])

theorem map_not_cert_proved : checkConv mapNotEnv 60 mapNotCert = .proved := rfl

theorem map_not_conv :
    Conv mapNotEnv
      (.call "Map" [.call "Not" [], ofList .truth [yesTerm, noTerm]])
      (ofList .truth [noTerm, yesTerm]) :=
  checkConv_sound mapNotEnv_valid map_not_cert_proved

/-! ## 2. Open Higher-Order Map Blocked on Abstract List (`map_id_blocked`) -/

def mapIdOpenCert : ConvCert :=
  honestCert (mapIdEnv .truth) 60
    (.call "Map" [.call "Id" [], .var 0])
    (.var 0)

/-- **Blocked open map (`map_id_blocked`)**: on an abstract list variable `.var 0`,
`Map Id (.var 0)` stops on a neutral `match` spine (`IsNeutral`) rather than
reducing to `.var 0`, and certificate replay reports `Verdict.unproved`. -/
theorem map_id_blocked :
    checkConv (mapIdEnv .truth) 60 mapIdOpenCert = .unproved ∧
      ∃ nf tr,
        normTraced (mapIdEnv .truth) 60 (.call "Map" [.call "Id" [], .var 0]) = .ok nf tr ∧
        IsNeutral nf ∧ nf ≠ .var 0 := by
  refine ⟨rfl, _, _, rfl, .match_ _ _, fun h => by cases h⟩

/-! ## 3. Identity-Map Law for All Lists (`map_id_law_conv` & `map_id_law_eval`) -/

/-- **Declarative identity-map law (`map_id_law_conv`)**: for every index kind `k`
and every list spine `xs` (including open element terms), `Map Id xs` is
declaratively convertible to `xs`, proved by induction on `xs`. -/
theorem map_id_law_conv (k : IndexKind) (xs : List Term) :
    Conv (mapIdEnv k) (.call "Map" [.call "Id" [], ofList k xs]) (ofList k xs) := by
  have hMapLookup : (mapIdEnv k).lookupEq "Map" = some (mapEq k k) := rfl
  have hIdLookup : (mapIdEnv k).lookupEq "Id" = some (idEq k) := rfl
  induction xs with
  | nil =>
    have hCall : Step (mapIdEnv k)
        (.call "Map" [.call "Id" [], .ctor (.nil k) []])
        (substBindings [.call "Id" [], .ctor (.nil k) []] (mapEq k k).body) :=
      Step.callBeta (bs := [.call "Id" [], .ctor (.nil k) []]) hMapLookup rfl rfl
    have hMatch : Step (mapIdEnv k)
        (substBindings [.call "Id" [], .ctor (.nil k) []] (mapEq k k).body)
        (.ctor (.nil k) []) :=
      Step.matchYes (bs := []) rfl
    exact .trans (.step hCall) (.step hMatch)
  | cons hd tl ih =>
    let consTm := Term.ctor (.cons k) [hd, ofList k tl]
    have hCall : Step (mapIdEnv k)
        (.call "Map" [.call "Id" [], consTm])
        (substBindings [.call "Id" [], consTm] (mapEq k k).body) :=
      Step.callBeta (bs := [.call "Id" [], consTm]) hMapLookup rfl rfl
    let arm1Subst : Term :=
      .ctor (.cons k) [.app (.call "Id" []) (.var 1), .call "Map" [.call "Id" [], .var 0]]
    have hApart : Step (mapIdEnv k)
        (substBindings [.call "Id" [], consTm] (mapEq k k).body)
        (.match_ consTm [(.ctor .cons [.var "y", .var "ys"], arm1Subst)]) :=
      Step.matchApart (scrut := consTm) (p := .ctor .nil []) (b := .ctor (.nil k) [])
        (rest := [(.ctor .cons [.var "y", .var "ys"], arm1Subst)]) rfl
    have hMatchCons : Step (mapIdEnv k)
        (.match_ consTm [(.ctor .cons [.var "y", .var "ys"], arm1Subst)])
        (.ctor (.cons k) [.app (.call "Id" []) hd, .call "Map" [.call "Id" [], ofList k tl]]) :=
      Step.matchYes (scrut := consTm) (p := .ctor .cons [.var "y", .var "ys"])
        (b := arm1Subst) (rest := []) (bs := [hd, ofList k tl]) rfl
    have hIdApp : Step (mapIdEnv k) (.app (.call "Id" []) hd) (.call "Id" [hd]) :=
      Step.appCall hIdLookup (Nat.zero_lt_succ 0)
    have hIdBeta : Step (mapIdEnv k) (.call "Id" [hd]) hd :=
      Step.callBeta (bs := [hd]) hIdLookup rfl rfl
    have hHeadConv : Conv (mapIdEnv k) (.app (.call "Id" []) hd) hd :=
      .trans (.step hIdApp) (.step hIdBeta)
    have hCong : Conv (mapIdEnv k)
        (.ctor (.cons k) [.app (.call "Id" []) hd, .call "Map" [.call "Id" [], ofList k tl]])
        (.ctor (.cons k) [hd, ofList k tl]) :=
      .ctor (.cons hHeadConv (.cons ih .nil))
    exact .trans (.step hCall)
      (.trans (.step hApart)
        (.trans (.step hMatchCons) hCong))

/-- Encodes a `List Bool` as a closed `Truth` list term. -/
def ofBoolList (bs : List Bool) : Term :=
  ofList .truth (bs.map fun b => if b then yesTerm else noTerm)

/-- Weak-head value produced by forcing `ofBoolList bs`. -/
def boolListVal : List Bool → Val
  | [] => .ctor (.nil .truth) []
  | b :: tl =>
    .ctor (.cons .truth)
      [ .delayed (if b then yesTerm else noTerm) []
      , .delayed (ofBoolList tl) [] ]

private theorem force_ofBoolList (bs : List Bool) :
    forceCore 2 (mapIdEnv .truth) (.delayed (ofBoolList bs) []) =
      .ok (boolListVal bs) [] := by
  cases bs <;> rfl

private theorem map_id_call_eval (bs : List Bool) :
    ∀ {thF thXs : ThunkVal} {kF kX : Nat} {trF trX : List TraceStep},
      forceCore kF (mapIdEnv .truth) thF = .ok (.partialCall "Id" []) trF →
      forceCore kX (mapIdEnv .truth) thXs = .ok (boolListVal bs) trX →
      ∃ fuel v tr₁ tr₂,
        evalCallCore fuel (mapIdEnv .truth) "Map" (mapEq .truth .truth) [thF, thXs] = .ok v tr₁ ∧
        normValCore fuel (mapIdEnv .truth) v = .ok (ofBoolList bs) tr₂ := by
  induction bs with
  | nil =>
    intro thF thXs kF kX trF trX _ hx
    let base := kX + 1
    have hxLift :
        forceCore (base + 1) (mapIdEnv .truth) thXs = .ok (.ctor (.nil .truth) []) trX :=
      (eval_norm_mono kX (mapIdEnv .truth) (by omega)).2.1 thXs
        (.ok (.ctor (.nil .truth) []) trX) (by simp) hx
    refine ⟨base + 4, .ctor (.nil .truth) [], [.call "Map"] ++ trX ++ [.arm 0], [], ?_, rfl⟩
    change evalCallCore (base + 4) (mapIdEnv .truth) "Map" (mapEq .truth .truth) [thF, thXs] = _
    simp only [evalCallCore, mapEq, matchThunkListCore, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, evalCore, List.getElem?_cons_zero]
    rw [hxLift]
    rfl
  | cons b tl ih =>
    intro thF thXs kF kX trF trX hf hx
    let bTm : Term := if b then yesTerm else noTerm
    let thB : ThunkVal := .delayed bTm []
    let thTl : ThunkVal := .delayed (ofBoolList tl) []
    let env₁ : List ThunkVal := [thTl, thB, thXs, thF]
    let thF' : ThunkVal := .delayed (.var 3) env₁
    let thXs' : ThunkVal := .delayed (.var 0) env₁
    have hf' : forceCore (kF + 2) (mapIdEnv .truth) thF' = .ok (.partialCall "Id" []) trF := hf
    have hx' : forceCore 4 (mapIdEnv .truth) thXs' = .ok (boolListVal tl) [] :=
      force_ofBoolList tl
    obtain ⟨fuelTl, vTl, tr₁, tr₂, hCallTl, hNormTl⟩ := ih hf' hx'
    let M : Nat := kF + kX + fuelTl + 2
    have hxLift :
        forceCore (M + 9) (mapIdEnv .truth) thXs =
          .ok (.ctor (.cons .truth) [thB, thTl]) trX :=
      (eval_norm_mono kX (mapIdEnv .truth) (by omega)).2.1 thXs
        (.ok (.ctor (.cons .truth) [thB, thTl]) trX) (by simp) hx
    have hfLift :
        forceCore (M + 6) (mapIdEnv .truth) thF = .ok (.partialCall "Id" []) trF :=
      (eval_norm_mono kF (mapIdEnv .truth) (by omega)).2.1 thF
        (.ok (.partialCall "Id" []) trF) (by simp) hf
    have hCallTlLift :
        evalCallCore (M + 6) (mapIdEnv .truth) "Map" (mapEq .truth .truth) [thF', thXs'] =
          .ok vTl tr₁ :=
      (eval_norm_mono fuelTl (mapIdEnv .truth) (by omega)).2.2.2.1
        "Map" (mapEq .truth .truth) [thF', thXs'] (.ok vTl tr₁) (by simp) hCallTl
    have hNormTlLift :
        normValCore (M + 8) (mapIdEnv .truth) vTl = .ok (ofBoolList tl) tr₂ :=
      (eval_norm_mono fuelTl (mapIdEnv .truth) (by omega)).2.2.2.2.2.2.2.2.1
        vTl (.ok (ofBoolList tl) tr₂) (by simp) hNormTl
    let vCons : Val :=
      .ctor (.cons .truth)
        [ .delayed (.app (.var 3) (.var 1)) env₁
        , .delayed (.call "Map" [.var 3, .var 0]) env₁ ]
    refine ⟨M + 12, vCons, [.call "Map"] ++ (trX ++ [.arm 1]),
      (trF ++ [.call "Id"]) ++ (tr₁ ++ tr₂), ?_, ?_⟩
    · change evalCallCore (M + 12) (mapIdEnv .truth) "Map" (mapEq .truth .truth) [thF, thXs] = _
      simp only [evalCallCore, mapEq, matchThunkListCore, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, evalCore, List.getElem?_cons_zero]
      rw [hxLift]
      rfl
    · change normValCore (M + 12) (mapIdEnv .truth) vCons = _
      have hHead :
          normThunkCore (M + 10) (mapIdEnv .truth) (.delayed (.app (.var 3) (.var 1)) env₁) =
            .ok bTm (trF ++ [.call "Id"]) := by
        have hForceHead :
            forceCore (M + 9) (mapIdEnv .truth) (.delayed (.app (.var 3) (.var 1)) env₁) =
              .ok (.ctor (if b then .yes else .no) []) (trF ++ [.call "Id"]) := by
          change (match evalCore (M + 7) (mapIdEnv .truth) env₁ (.var 3) with
            | .ok vf trFn =>
              match evalAppCore (M + 7) (mapIdEnv .truth) vf (.delayed (.var 1) env₁) with
              | .ok vr trApp => EvalResult.ok vr (trFn ++ trApp)
              | .domainErr => .domainErr
              | .budgetErr => .budgetErr
            | .domainErr => .domainErr
            | .budgetErr => .budgetErr) = _
          have hv3 :
              evalCore (M + 7) (mapIdEnv .truth) env₁ (.var 3) =
                forceCore (M + 6) (mapIdEnv .truth) thF := rfl
          rw [hv3, hfLift]
          cases b <;> rfl
        simp only [normThunkCore, hForceHead, normValCore, normThunkListCore, List.append_nil]
        cases b <;> rfl
      have hTail :
          normThunkCore (M + 9) (mapIdEnv .truth) (.delayed (.call "Map" [.var 3, .var 0]) env₁) =
            .ok (ofBoolList tl) (tr₁ ++ tr₂) := by
        have hForceTail :
            forceCore (M + 8) (mapIdEnv .truth) (.delayed (.call "Map" [.var 3, .var 0]) env₁) =
              .ok vTl tr₁ := by
          change evalCallCore (M + 6) (mapIdEnv .truth) "Map" (mapEq .truth .truth) [thF', thXs'] = _
          exact hCallTlLift
        simp only [normThunkCore, hForceTail, hNormTlLift]
      simp only [normValCore, vCons, normThunkListCore, hHead, hTail, List.append_nil]
      rfl

/-- **Operational identity-map law (`map_id_law_eval`)**: for every closed boolean
list `bs`, there is a finite fuel budget at which `evalNorm` normalizes
`Map Id (ofBoolList bs)` to `ofBoolList bs` (and by `normTraced_fuel_det`, every
sufficient fuel budget produces the exact same result), proved by induction on `bs`. -/
theorem map_id_law_eval (bs : List Bool) :
    ∃ fuel,
      evalNorm (mapIdEnv .truth) fuel (.call "Map" [.call "Id" [], ofBoolList bs]) =
        some (ofBoolList bs) := by
  have hf0 : forceCore 2 (mapIdEnv .truth) (.delayed (.call "Id" []) []) =
      .ok (.partialCall "Id" []) [] := rfl
  have hx0 : forceCore 2 (mapIdEnv .truth) (.delayed (ofBoolList bs) []) =
      .ok (boolListVal bs) [] := force_ofBoolList bs
  obtain ⟨fuel, v, tr₁, tr₂, hCall, hNorm⟩ := map_id_call_eval bs hf0 hx0
  refine ⟨fuel + 3, ?_⟩
  have hNormLift : normValCore (fuel + 2) (mapIdEnv .truth) v = .ok (ofBoolList bs) tr₂ :=
    (eval_norm_mono fuel (mapIdEnv .truth) (by omega)).2.2.2.2.2.2.2.2.1
      v (.ok (ofBoolList bs) tr₂) (by simp) hNorm
  have hForce :
      forceCore (fuel + 2) (mapIdEnv .truth)
        (.delayed (.call "Map" [.call "Id" [], ofBoolList bs]) []) = .ok v tr₁ := by
    change evalCallCore fuel (mapIdEnv .truth) "Map" (mapEq .truth .truth)
      [.delayed (.call "Id" []) [], .delayed (ofBoolList bs) []] = .ok v tr₁
    exact hCall
  simp only [evalNorm, normTraced, normThunkCore, hForce, hNormLift]


end Flick.TypeIndex
