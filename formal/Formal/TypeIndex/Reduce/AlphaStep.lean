import Formal.TypeIndex.Reduce.Mono

namespace Flick.TypeIndex

/-! ## Determinism Modulo Binder Names (`normTraced_alpha_det`) -/

/-- Erases surface binder-name hints in a top-level `Equation`. -/
def eraseNamesEq (eq : Equation) : Equation :=
  { eq with params := eraseNamesPatList eq.params, body := eraseNames eq.body }

/-- Erases surface binder-name hints in all equations of `E`. -/
def eraseNamesEnv (E : Env) : Env :=
  { E with equations := E.equations.map eraseNamesEq }

@[simp] theorem ctorSig_eraseNamesEnv (E : Env) (c : Ctor) :
    ctorSig (eraseNamesEnv E) c = ctorSig E c := by
  cases c <;> rfl

theorem lookupEq_eraseNamesEnv (E : Env) (name : String) :
    (eraseNamesEnv E).lookupEq name = (E.lookupEq name).map eraseNamesEq := by
  simp only [eraseNamesEnv, Env.lookupEq]
  induction E.equations with
  | nil => rfl
  | cons eq rest ih =>
    simp only [List.map, List.find?]
    have hn : (eraseNamesEq eq).name = eq.name := rfl
    rw [hn]
    split <;> simp [ih]

mutual
  def eraseNamesVal : Val → Val
    | .lam _ dom body env => .lam "" dom (eraseNames body) (eraseNamesThunkList env)
    | .ctor c args => .ctor c (eraseNamesThunkList args)
    | .partialCall name args => .partialCall name (eraseNamesThunkList args)
    | .partialPrim op args => .partialPrim op (eraseNamesThunkList args)
    | .sym s => .sym s
    | .chr c => .chr c
    | .int n => .int n
    | .recClosed fs => .recClosed (eraseNamesThunkFields fs)
    | .neu n => .neu (eraseNamesNeutral n)

  def eraseNamesThunk : ThunkVal → ThunkVal
    | .delayed expr env => .delayed (eraseNames expr) (eraseNamesThunkList env)
    | .ready v => .ready (eraseNamesVal v)

  def eraseNamesNeutral : Neutral → Neutral
    | .var i => .var i
    | .app fn arg => .app (eraseNamesNeutral fn) (eraseNamesThunk arg)
    | .callWait name args => .callWait name (eraseNamesThunkList args)
    | .primWait op args => .primWait op (eraseNamesThunkList args)
    | .ifWait c y n => .ifWait (eraseNamesNeutral c) (eraseNamesThunk y) (eraseNamesThunk n)
    | .matchWait s arms env =>
      .matchWait (eraseNamesVal s) (eraseNamesArms arms) (eraseNamesThunkList env)

  def eraseNamesThunkList : List ThunkVal → List ThunkVal
    | [] => []
    | th :: rest => eraseNamesThunk th :: eraseNamesThunkList rest

  def eraseNamesThunkFields : List (String × ThunkVal) → List (String × ThunkVal)
    | [] => []
    | (l, th) :: rest => (l, eraseNamesThunk th) :: eraseNamesThunkFields rest
end

@[simp] theorem eraseNamesThunkList_length (ths : List ThunkVal) :
    (eraseNamesThunkList ths).length = ths.length := by
  induction ths with
  | nil => rfl
  | cons _ _ ih => simp [eraseNamesThunkList, ih]

theorem eraseNamesThunkList_append (xs ys : List ThunkVal) :
    eraseNamesThunkList (xs ++ ys) = eraseNamesThunkList xs ++ eraseNamesThunkList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eraseNamesThunkList, ih]

theorem eraseNamesThunkList_reverse (xs : List ThunkVal) :
    eraseNamesThunkList xs.reverse = (eraseNamesThunkList xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eraseNamesThunkList, eraseNamesThunkList_append, ih]

theorem eraseNamesThunkList_getElem? (ths : List ThunkVal) :
    ∀ i : Nat, (eraseNamesThunkList ths)[i]? = (ths[i]?).map eraseNamesThunk := by
  intro i
  induction ths generalizing i with
  | nil => rfl
  | cons th rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

@[simp] theorem eraseNamesThunkList_suspend (env : List ThunkVal) (ts : List Term) :
    eraseNamesThunkList (suspendList env ts) =
      suspendList (eraseNamesThunkList env) (eraseNamesList ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [suspendList, eraseNamesThunkList, eraseNamesThunk, eraseNamesList, ih]

@[simp] theorem eraseNamesThunkFields_suspend (env : List ThunkVal) (fs : List (String × Term)) :
    eraseNamesThunkFields (suspendFields env fs) =
      suspendFields (eraseNamesThunkList env) (eraseNamesFields fs) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨l, t⟩ := f
    simp [suspendFields, eraseNamesThunkFields, eraseNamesThunk, eraseNamesFields, ih]

mutual
  theorem quoteVal_eraseNames (v : Val) :
      quoteVal (eraseNamesVal v) = eraseNames (quoteVal v) := by
    cases v with
    | lam _ dom body env =>
      simp [eraseNamesVal, quoteVal, eraseNames, eraseNames_subst,
        eraseNames_liftSubst, eraseNames_envSubst, quoteThunkList_eraseNames]
    | ctor c args =>
      simp [eraseNamesVal, quoteVal, eraseNames, quoteThunkList_eraseNames]
    | partialCall name args =>
      simp [eraseNamesVal, quoteVal, eraseNames, quoteThunkList_eraseNames]
    | partialPrim op args =>
      simp [eraseNamesVal, quoteVal, eraseNames, quoteThunkList_eraseNames]
    | sym _ | chr _ | int _ => rfl
    | recClosed fs =>
      simp [eraseNamesVal, quoteVal, eraseNames, quoteThunkFields_eraseNames]
    | neu n =>
      exact quoteNeutral_eraseNames n

  theorem quoteThunk_eraseNames (th : ThunkVal) :
      quoteThunk (eraseNamesThunk th) = eraseNames (quoteThunk th) := by
    cases th with
    | delayed expr env =>
      simp [eraseNamesThunk, quoteThunk, eraseNames_subst, eraseNames_envSubst,
        quoteThunkList_eraseNames]
    | ready v =>
      exact quoteVal_eraseNames v

  theorem quoteNeutral_eraseNames (n : Neutral) :
      quoteNeutral (eraseNamesNeutral n) = eraseNames (quoteNeutral n) := by
    cases n with
    | var _ => rfl
    | app fn arg =>
      simp [eraseNamesNeutral, quoteNeutral, eraseNames,
        quoteNeutral_eraseNames fn, quoteThunk_eraseNames arg]
    | callWait name args =>
      simp [eraseNamesNeutral, quoteNeutral, eraseNames, quoteThunkList_eraseNames]
    | primWait op args =>
      simp [eraseNamesNeutral, quoteNeutral, eraseNames, quoteThunkList_eraseNames]
    | ifWait c y m =>
      simp [eraseNamesNeutral, quoteNeutral, eraseNames,
        quoteNeutral_eraseNames c, quoteThunk_eraseNames y, quoteThunk_eraseNames m]
    | matchWait s arms env =>
      simp [eraseNamesNeutral, quoteNeutral, eraseNames, quoteVal_eraseNames s,
        eraseNamesArms_subst, eraseNames_envSubst, quoteThunkList_eraseNames]

  theorem quoteThunkList_eraseNames (ths : List ThunkVal) :
      quoteThunkList (eraseNamesThunkList ths) = eraseNamesList (quoteThunkList ths) := by
    cases ths with
    | nil => rfl
    | cons th rest =>
      simp [eraseNamesThunkList, quoteThunkList, eraseNamesList,
        quoteThunk_eraseNames th, quoteThunkList_eraseNames rest]

  theorem quoteThunkFields_eraseNames (fs : List (String × ThunkVal)) :
      quoteThunkFields (eraseNamesThunkFields fs) = eraseNamesFields (quoteThunkFields fs) := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, th⟩ := f
      simp [eraseNamesThunkFields, quoteThunkFields, eraseNamesFields,
        quoteThunk_eraseNames th, quoteThunkFields_eraseNames rest]
end


abbrev AlphaProps (fuel : Nat) (E : Env) : Prop :=
    (∀ env t,
      evalCore fuel (eraseNamesEnv E) (eraseNamesThunkList env) (eraseNames t) =
        (evalCore fuel E env t).map eraseNamesVal) ∧
    (∀ th,
      forceCore fuel (eraseNamesEnv E) (eraseNamesThunk th) =
        (forceCore fuel E th).map eraseNamesVal) ∧
    (∀ vf thArg,
      evalAppCore fuel (eraseNamesEnv E) (eraseNamesVal vf) (eraseNamesThunk thArg) =
        (evalAppCore fuel E vf thArg).map eraseNamesVal) ∧
    (∀ name eq ths,
      evalCallCore fuel (eraseNamesEnv E) name (eraseNamesEq eq) (eraseNamesThunkList ths) =
        (evalCallCore fuel E name eq ths).map eraseNamesVal) ∧
    (∀ op ths,
      evalPrimCore fuel (eraseNamesEnv E) op (eraseNamesThunkList ths) =
        (evalPrimCore fuel E op ths).map eraseNamesVal) ∧
    (∀ env idx vs arms,
      evalArmsCore fuel (eraseNamesEnv E) (eraseNamesThunkList env) idx
        (eraseNamesVal vs) (eraseNamesArms arms) =
        (evalArmsCore fuel E env idx vs arms).map eraseNamesVal) ∧
    (∀ p v,
      matchValCore fuel (eraseNamesEnv E) (eraseNamesPat p) (eraseNamesVal v) =
        (matchValCore fuel E p v).map (fun (v', res) => (eraseNamesVal v', res.map eraseNamesThunkList))) ∧
    (∀ ps ths,
      matchThunkListCore fuel (eraseNamesEnv E) (eraseNamesPatList ps) (eraseNamesThunkList ths) =
        (matchThunkListCore fuel E ps ths).map
          (fun (ths', res) => (eraseNamesThunkList ths', res.map eraseNamesThunkList))) ∧
    (∀ v,
      normValCore fuel (eraseNamesEnv E) (eraseNamesVal v) =
        (normValCore fuel E v).map eraseNames) ∧
    (∀ th,
      normThunkCore fuel (eraseNamesEnv E) (eraseNamesThunk th) =
        (normThunkCore fuel E th).map eraseNames) ∧
    (∀ ths,
      normThunkListCore fuel (eraseNamesEnv E) (eraseNamesThunkList ths) =
        (normThunkListCore fuel E ths).map eraseNamesList) ∧
    (∀ fs,
      normThunkFieldsCore fuel (eraseNamesEnv E) (eraseNamesThunkFields fs) =
        (normThunkFieldsCore fuel E fs).map eraseNamesFields)

theorem alpha_step_1_to_6 (n : Nat) (E : Env) (ih : AlphaProps n E) :
    (∀ env t,
      evalCore (n + 1) (eraseNamesEnv E) (eraseNamesThunkList env) (eraseNames t) =
        (evalCore (n + 1) E env t).map eraseNamesVal) ∧
    (∀ th,
      forceCore (n + 1) (eraseNamesEnv E) (eraseNamesThunk th) =
        (forceCore (n + 1) E th).map eraseNamesVal) ∧
    (∀ vf thArg,
      evalAppCore (n + 1) (eraseNamesEnv E) (eraseNamesVal vf) (eraseNamesThunk thArg) =
        (evalAppCore (n + 1) E vf thArg).map eraseNamesVal) ∧
    (∀ name eq ths,
      evalCallCore (n + 1) (eraseNamesEnv E) name (eraseNamesEq eq) (eraseNamesThunkList ths) =
        (evalCallCore (n + 1) E name eq ths).map eraseNamesVal) ∧
    (∀ op ths,
      evalPrimCore (n + 1) (eraseNamesEnv E) op (eraseNamesThunkList ths) =
        (evalPrimCore (n + 1) E op ths).map eraseNamesVal) ∧
    (∀ env idx vs arms,
      evalArmsCore (n + 1) (eraseNamesEnv E) (eraseNamesThunkList env) idx
        (eraseNamesVal vs) (eraseNamesArms arms) =
        (evalArmsCore (n + 1) E env idx vs arms).map eraseNamesVal) := by
    obtain ⟨ihEval, ihForce, ihApp, ihCall, ihPrim, ihArms,
      ihMatchVal, ihMatchList, ihNormVal, ihNormThunk, ihNormList, ihNormFields⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. evalCore
      intro env t
      cases t with
      | var i =>
        simp only [eraseNames, evalCore, eraseNamesThunkList_getElem?, eraseNamesThunkList_length]
        cases env[i]? with
        | none => rfl
        | some th => exact ihForce th
      | lam _ dom body => rfl
      | ctor c args =>
        simp [eraseNames, evalCore, EvalResult.map, eraseNamesVal]
      | sym _ | chr _ | int _ => rfl
      | recClosed fs =>
        simp [eraseNames, evalCore, EvalResult.map, eraseNamesVal]
      | letIn _ val body =>
        simp only [eraseNames, evalCore]
        exact ihEval (.delayed val env :: env) body
      | app fn arg =>
        simp only [eraseNames, evalCore, ihEval env fn]
        cases evalCore n E env fn with
        | domainErr | budgetErr => rfl
        | ok vf trFn =>
          simp only [EvalResult.map]
          have ha := ihApp vf (.delayed arg env)
          simp only [eraseNamesThunk] at ha
          rw [ha]
          cases evalAppCore n E vf (.delayed arg env) <;> rfl
      | call name args =>
        simp only [eraseNames, evalCore, lookupEq_eraseNamesEnv,
          suspendList_length, eraseNamesList_length]
        cases E.lookupEq name with
        | none =>
          simp [EvalResult.map, eraseNamesVal, eraseNamesNeutral, eraseNamesThunkList_suspend]
        | some eq =>
          have hpk : (eraseNamesEq eq).paramKinds = eq.paramKinds := rfl
          simp only [Option.map, hpk]
          split
          · simp [EvalResult.map, eraseNamesVal, eraseNamesThunkList_suspend]
          · split
            · have hc := ihCall name eq (suspendList env args)
              simpa [eraseNamesThunkList_suspend] using hc
            · rfl
      | prim op args =>
        simp only [eraseNames, evalCore, suspendList_length, eraseNamesList_length]
        split
        · simp [EvalResult.map, eraseNamesVal]
        · split
          · have hp := ihPrim op (suspendList env args)
            simpa [eraseNamesThunkList_suspend] using hp
          · rfl
      | if_ cond yes no =>
        simp only [eraseNames, evalCore, ihEval env cond]
        cases evalCore n E env cond with
        | domainErr | budgetErr => rfl
        | ok vc trC =>
          simp only [EvalResult.map]
          cases vc with
          | ctor c cArgs =>
            cases c <;> try rfl
            · -- yes
              cases cArgs with
              | cons _ _ => rfl
              | nil =>
                simp only [eraseNamesVal, eraseNamesThunkList]
                have hy := ihForce (.delayed yes env)
                simp only [eraseNamesThunk] at hy
                rw [hy]
                cases forceCore n E (.delayed yes env) <;> rfl
            · -- no
              cases cArgs with
              | cons _ _ => rfl
              | nil =>
                simp only [eraseNamesVal, eraseNamesThunkList]
                have hn := ihForce (.delayed no env)
                simp only [eraseNamesThunk] at hn
                rw [hn]
                cases forceCore n E (.delayed no env) <;> rfl
          | neu _ | partialCall _ _ | partialPrim _ _
          | lam _ _ _ _ | sym _ | chr _ | int _ | recClosed _ => rfl
      | match_ scrut arms =>
        simp only [eraseNames, evalCore, ihEval env scrut]
        cases evalCore n E env scrut with
        | domainErr | budgetErr => rfl
        | ok vs trS =>
          simp only [EvalResult.map, ihArms env 0 vs arms]
          cases evalArmsCore n E env 0 vs arms <;> rfl
    · -- 2. forceCore
      intro th
      cases th with
      | ready _ => rfl
      | delayed expr env => exact ihEval env expr
    · -- 3. evalAppCore
      intro vf thArg
      cases vf with
      | lam _ _ body closEnv =>
        simp only [eraseNamesVal, evalAppCore]
        exact ihEval (thArg :: closEnv) body
      | ctor c args =>
        simp only [eraseNamesVal, evalAppCore, ctorSig_eraseNamesEnv, eraseNamesThunkList_length]
        cases ctorSig E c with
        | none => rfl
        | some pair =>
          obtain ⟨fks, _⟩ := pair
          simp only
          split
          · simp [EvalResult.map, eraseNamesVal, eraseNamesThunkList_append, eraseNamesThunkList]
          · rfl
      | partialCall name args =>
        simp only [eraseNamesVal, evalAppCore, lookupEq_eraseNamesEnv, eraseNamesThunkList_length]
        cases E.lookupEq name with
        | none => rfl
        | some eq =>
          have hpk : (eraseNamesEq eq).paramKinds = eq.paramKinds := rfl
          simp only [Option.map, hpk]
          split
          · simp only [List.length_append, List.length_singleton, eraseNamesThunkList_length]
            split
            · simp [EvalResult.map, eraseNamesVal, eraseNamesThunkList_append, eraseNamesThunkList]
            · split
              · have hc := ihCall name eq (args ++ [thArg])
                simpa [eraseNamesThunkList_append, eraseNamesThunkList] using hc
              · rfl
          · rfl
      | partialPrim op args =>
        simp only [eraseNamesVal, evalAppCore, eraseNamesThunkList_length]
        split
        · simp only [List.length_append, List.length_singleton, eraseNamesThunkList_length]
          split
          · simp [EvalResult.map, eraseNamesVal, eraseNamesThunkList_append, eraseNamesThunkList]
          · split
            · have hp := ihPrim op (args ++ [thArg])
              simpa [eraseNamesThunkList_append, eraseNamesThunkList] using hp
            · rfl
        · rfl
      | neu _ | sym _ | chr _ | int _ | recClosed _ => rfl
    · -- 4. evalCallCore
      intro name eq ths
      simp only [evalCallCore, eraseNamesEq, ihMatchList eq.params ths]
      cases matchThunkListCore n E eq.params ths with
      | domainErr | budgetErr => rfl
      | ok pairM trM =>
        obtain ⟨ths', resM⟩ := pairM
        cases resM with
        | yes bThs =>
          simp only [EvalResult.map, Matched.map, ← eraseNamesThunkList_reverse,
            ihEval bThs.reverse eq.body]
          cases evalCore n E bThs.reverse eq.body <;> rfl
        | apart | unknown => rfl
    · -- 5. evalPrimCore
      intro op ths
      simp only [evalPrimCore]
      by_cases hmt : (op == .rowMapTypes) = true
      · simp only [hmt, ↓reduceIte]
        cases ths with
        | nil => rfl
        | cons thFn rest1 =>
          cases rest1 with
          | nil => rfl
          | cons thRec rest2 =>
            cases rest2 with
            | cons _ _ => rfl
            | nil =>
              simp only [eraseNamesThunkList, ihForce thRec]
              cases forceCore n E thRec with
              | domainErr | budgetErr => rfl
              | ok vRec trRec =>
                simp only [EvalResult.map, quoteThunk_eraseNames, quoteVal_eraseNames]
                have heqArgs :
                    [eraseNames (quoteThunk thFn), eraseNames (quoteVal vRec)] =
                      eraseNamesList [quoteThunk thFn, quoteVal vRec] := rfl
                rw [heqArgs, evalPrimStep_eraseNames]
                cases evalPrimStep .rowMapTypes [quoteThunk thFn, quoteVal vRec] with
                | domainErr | stuck => rfl
                | ok resTerm =>
                  simp only [PrimStepRes.map]
                  have hev := ihEval [] resTerm
                  simp only [eraseNamesThunkList] at hev
                  rw [hev]
                  cases evalCore n E [] resTerm <;> rfl
      · simp only [hmt, Bool.false_eq_true, ↓reduceIte, ihNormList ths]
        cases normThunkListCore n E ths with
        | domainErr | budgetErr => rfl
        | ok normArgs trArgs =>
          simp only [EvalResult.map, evalPrimStep_eraseNames]
          cases evalPrimStep op normArgs with
          | domainErr => rfl
          | stuck =>
            simp [PrimStepRes.map, eraseNamesVal, eraseNamesNeutral,
              eraseNamesThunkList_suspend, eraseNamesThunkList]
          | ok resTerm =>
            simp only [PrimStepRes.map]
            have hev := ihEval [] resTerm
            simp only [eraseNamesThunkList] at hev
            rw [hev]
            cases evalCore n E [] resTerm <;> rfl
    · -- 6. evalArmsCore
      intro env idx vs arms
      cases arms with
      | nil => rfl
      | cons arm rest =>
        obtain ⟨p, b⟩ := arm
        simp only [eraseNamesArms, evalArmsCore, ihMatchVal p vs]
        cases matchValCore n E p vs with
        | domainErr | budgetErr => rfl
        | ok pairM trM =>
          obtain ⟨vs', resM⟩ := pairM
          cases resM with
          | yes bThs =>
            simp only [EvalResult.map, Matched.map]
            have henvEq :
                (eraseNamesThunkList bThs).reverse ++ eraseNamesThunkList env =
                  eraseNamesThunkList (bThs.reverse ++ env) := by
              rw [eraseNamesThunkList_append, eraseNamesThunkList_reverse]
            rw [henvEq, ihEval (bThs.reverse ++ env) b]
            cases evalCore n E (bThs.reverse ++ env) b <;> rfl
          | apart =>
            simp only [EvalResult.map, Matched.map, ihArms env (idx + 1) vs' rest]
            cases evalArmsCore n E env (idx + 1) vs' rest <;> rfl
          | unknown => rfl

end Flick.TypeIndex
