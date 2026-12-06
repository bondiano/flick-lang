import Formal.TypeIndex.Reduce.Nbe

namespace Flick.TypeIndex

abbrev MonoProps (fuel₁ fuel₂ : Nat) (E : Env) : Prop :=
    (∀ env t r, r ≠ .budgetErr → evalCore fuel₁ E env t = r → evalCore fuel₂ E env t = r) ∧
    (∀ th r, r ≠ .budgetErr → forceCore fuel₁ E th = r → forceCore fuel₂ E th = r) ∧
    (∀ vf thArg r, r ≠ .budgetErr → evalAppCore fuel₁ E vf thArg = r → evalAppCore fuel₂ E vf thArg = r) ∧
    (∀ name eq ths r, r ≠ .budgetErr → evalCallCore fuel₁ E name eq ths = r → evalCallCore fuel₂ E name eq ths = r) ∧
    (∀ op ths r, r ≠ .budgetErr → evalPrimCore fuel₁ E op ths = r → evalPrimCore fuel₂ E op ths = r) ∧
    (∀ env idx vs arms r, r ≠ .budgetErr → evalArmsCore fuel₁ E env idx vs arms = r → evalArmsCore fuel₂ E env idx vs arms = r) ∧
    (∀ p v r, r ≠ .budgetErr → matchValCore fuel₁ E p v = r → matchValCore fuel₂ E p v = r) ∧
    (∀ ps ths r, r ≠ .budgetErr → matchThunkListCore fuel₁ E ps ths = r → matchThunkListCore fuel₂ E ps ths = r) ∧
    (∀ v r, r ≠ .budgetErr → normValCore fuel₁ E v = r → normValCore fuel₂ E v = r) ∧
    (∀ th r, r ≠ .budgetErr → normThunkCore fuel₁ E th = r → normThunkCore fuel₂ E th = r) ∧
    (∀ ths r, r ≠ .budgetErr → normThunkListCore fuel₁ E ths = r → normThunkListCore fuel₂ E ths = r) ∧
    (∀ fs r, r ≠ .budgetErr → normThunkFieldsCore fuel₁ E fs = r → normThunkFieldsCore fuel₂ E fs = r)

theorem mono_step_1_to_6 (n m : Nat) (E : Env) (ihm : MonoProps n m E) :
    (∀ env t r, r ≠ .budgetErr → evalCore (n + 1) E env t = r → evalCore (m + 1) E env t = r) ∧
    (∀ th r, r ≠ .budgetErr → forceCore (n + 1) E th = r → forceCore (m + 1) E th = r) ∧
    (∀ vf thArg r, r ≠ .budgetErr → evalAppCore (n + 1) E vf thArg = r → evalAppCore (m + 1) E vf thArg = r) ∧
    (∀ name eq ths r, r ≠ .budgetErr → evalCallCore (n + 1) E name eq ths = r → evalCallCore (m + 1) E name eq ths = r) ∧
    (∀ op ths r, r ≠ .budgetErr → evalPrimCore (n + 1) E op ths = r → evalPrimCore (m + 1) E op ths = r) ∧
    (∀ env idx vs arms r, r ≠ .budgetErr → evalArmsCore (n + 1) E env idx vs arms = r → evalArmsCore (m + 1) E env idx vs arms = r) := by
      obtain ⟨ihEval, ihForce, ihApp, ihCall, ihPrim, ihArms,
        ihMatchVal, ihMatchList, ihNormVal, ihNormThunk, ihNormList, ihNormFields⟩ := ihm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. evalCore
        intro env t r hnb h
        cases t with
        | var i =>
          simp only [evalCore] at h ⊢
          cases hi : env[i]? with
          | none => simpa [hi] using h
          | some th =>
            simp only [hi] at h
            exact ihForce th r hnb h
        | lam _ _ _ | ctor _ _ | sym _ | chr _ | int _ | recClosed _ =>
          simpa [evalCore] using h
        | letIn _ val body =>
          simp only [evalCore] at h ⊢
          exact ihEval (.delayed val env :: env) body r hnb h
        | app fn arg =>
          simp only [evalCore] at h ⊢
          cases hfn : evalCore n E env fn with
          | budgetErr => simp [hfn] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihEval env fn .domainErr (by simp) hfn]
            simpa [hfn] using h
          | ok vf trFn =>
            rw [ihEval env fn (.ok vf trFn) (by simp) hfn]
            dsimp only
            simp only [hfn] at h
            cases happ : evalAppCore n E vf (.delayed arg env) with
            | budgetErr => simp [happ] at h; exact absurd h.symm hnb
            | domainErr =>
              rw [ihApp vf (.delayed arg env) .domainErr (by simp) happ]
              simpa [happ] using h
            | ok vr trApp =>
              rw [ihApp vf (.delayed arg env) (.ok vr trApp) (by simp) happ]
              simpa [happ] using h
        | call name args =>
          simp only [evalCore] at h ⊢
          cases heq : E.lookupEq name with
          | none => simpa [heq] using h
          | some eq =>
            simp only [heq] at h ⊢
            by_cases hc : (suspendList env args).length < eq.paramKinds.length
            · simp only [hc, ↓reduceIte] at h ⊢; exact h
            · simp only [hc, ↓reduceIte] at h ⊢
              by_cases hc2 : ((suspendList env args).length == eq.paramKinds.length) = true
              · simp only [hc2, ↓reduceIte] at h ⊢
                exact ihCall name eq (suspendList env args) r hnb h
              · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
        | prim op args =>
          simp only [evalCore] at h ⊢
          by_cases hc : (suspendList env args).length < op.arity
          · simp only [hc, ↓reduceIte] at h ⊢; exact h
          · simp only [hc, ↓reduceIte] at h ⊢
            by_cases hc2 : ((suspendList env args).length == op.arity) = true
            · simp only [hc2, ↓reduceIte] at h ⊢
              exact ihPrim op (suspendList env args) r hnb h
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
        | if_ cond yes no =>
          simp only [evalCore] at h ⊢
          cases hc : evalCore n E env cond with
          | budgetErr => simp [hc] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihEval env cond .domainErr (by simp) hc]
            simpa [hc] using h
          | ok vc trC =>
            rw [ihEval env cond (.ok vc trC) (by simp) hc]
            dsimp only
            simp only [hc] at h
            cases vc with
            | ctor c cArgs =>
              cases c <;> try (simpa using h)
              · cases cArgs with
                | cons _ _ => simpa using h
                | nil =>
                  cases hy : forceCore n E (.delayed yes env) with
                  | budgetErr => simp [hy] at h; exact absurd h.symm hnb
                  | domainErr =>
                    rw [ihForce (.delayed yes env) .domainErr (by simp) hy]
                    simpa [hy] using h
                  | ok vy trY =>
                    rw [ihForce (.delayed yes env) (.ok vy trY) (by simp) hy]
                    simpa [hy] using h
              · cases cArgs with
                | cons _ _ => simpa using h
                | nil =>
                  cases hn : forceCore n E (.delayed no env) with
                  | budgetErr => simp [hn] at h; exact absurd h.symm hnb
                  | domainErr =>
                    rw [ihForce (.delayed no env) .domainErr (by simp) hn]
                    simpa [hn] using h
                  | ok vn trN =>
                    rw [ihForce (.delayed no env) (.ok vn trN) (by simp) hn]
                    simpa [hn] using h
            | _ => simpa using h
        | match_ scrut arms =>
          simp only [evalCore] at h ⊢
          cases hs : evalCore n E env scrut with
          | budgetErr => simp [hs] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihEval env scrut .domainErr (by simp) hs]
            simpa [hs] using h
          | ok vs trS =>
            rw [ihEval env scrut (.ok vs trS) (by simp) hs]
            dsimp only
            simp only [hs] at h
            cases hm : evalArmsCore n E env 0 vs arms with
            | budgetErr => simp [hm] at h; exact absurd h.symm hnb
            | domainErr =>
              rw [ihArms env 0 vs arms .domainErr (by simp) hm]
              simpa [hm] using h
            | ok vm trM =>
              rw [ihArms env 0 vs arms (.ok vm trM) (by simp) hm]
              simpa [hm] using h
      · -- 2. forceCore
        intro th r hnb h
        cases th with
        | ready _ => simpa [forceCore] using h
        | delayed expr env =>
          simp only [forceCore] at h ⊢
          exact ihEval env expr r hnb h
      · -- 3. evalAppCore
        intro vf thArg r hnb h
        cases vf with
        | lam _ _ body closEnv =>
          simp only [evalAppCore] at h ⊢
          exact ihEval (thArg :: closEnv) body r hnb h
        | ctor c args =>
          simpa [evalAppCore] using h
        | partialCall name args =>
          simp only [evalAppCore] at h ⊢
          cases heq : E.lookupEq name with
          | none => simpa [heq] using h
          | some eq =>
            simp only [heq] at h ⊢
            by_cases hc1 : args.length < eq.paramKinds.length
            · simp only [hc1, ↓reduceIte] at h ⊢
              by_cases hc2 : (args ++ [thArg]).length < eq.paramKinds.length
              · simp only [hc2, ↓reduceIte] at h ⊢; exact h
              · simp only [hc2, ↓reduceIte] at h ⊢
                by_cases hc3 : ((args ++ [thArg]).length == eq.paramKinds.length) = true
                · simp only [hc3, ↓reduceIte] at h ⊢
                  exact ihCall name eq (args ++ [thArg]) r hnb h
                · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
            · simp only [hc1, ↓reduceIte] at h ⊢; exact h
        | partialPrim op args =>
          simp only [evalAppCore] at h ⊢
          by_cases hc1 : args.length < op.arity
          · simp only [hc1, ↓reduceIte] at h ⊢
            by_cases hc2 : (args ++ [thArg]).length < op.arity
            · simp only [hc2, ↓reduceIte] at h ⊢; exact h
            · simp only [hc2, ↓reduceIte] at h ⊢
              by_cases hc3 : ((args ++ [thArg]).length == op.arity) = true
              · simp only [hc3, ↓reduceIte] at h ⊢
                exact ihPrim op (args ++ [thArg]) r hnb h
              · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
          · simp only [hc1, ↓reduceIte] at h ⊢; exact h
        | neu _ | sym _ | chr _ | int _ | recClosed _ =>
          simpa [evalAppCore] using h
      · -- 4. evalCallCore
        intro name eq ths r hnb h
        simp only [evalCallCore] at h ⊢
        cases hml : matchThunkListCore n E eq.params ths with
        | budgetErr => simp [hml] at h; exact absurd h.symm hnb
        | domainErr =>
          rw [ihMatchList eq.params ths .domainErr (by simp) hml]
          simpa [hml] using h
        | ok pairM trM =>
          rw [ihMatchList eq.params ths (.ok pairM trM) (by simp) hml]
          obtain ⟨ths', resM⟩ := pairM
          simp only [hml] at h
          cases resM with
          | yes bThs =>
            dsimp only at h ⊢
            cases hb : evalCore n E bThs.reverse eq.body with
            | budgetErr => simp [hb] at h; exact absurd h.symm hnb
            | domainErr =>
              rw [ihEval bThs.reverse eq.body .domainErr (by simp) hb]
              simpa [hb] using h
            | ok vr trB =>
              rw [ihEval bThs.reverse eq.body (.ok vr trB) (by simp) hb]
              simpa [hb] using h
          | apart | unknown => simpa using h
      · -- 5. evalPrimCore
        intro op ths r hnb h
        simp only [evalPrimCore] at h ⊢
        by_cases hmt : (op == .rowMapTypes) = true
        · simp only [hmt, ↓reduceIte] at h ⊢
          cases ths with
          | nil => exact h
          | cons thFn rest1 =>
            cases rest1 with
            | nil => exact h
            | cons thRec rest2 =>
              cases rest2 with
              | cons _ _ => exact h
              | nil =>
                dsimp only at h ⊢
                cases hrec : forceCore n E thRec with
                | budgetErr => simp [hrec] at h; exact absurd h.symm hnb
                | domainErr =>
                  rw [ihForce thRec .domainErr (by simp) hrec]
                  simpa [hrec] using h
                | ok vRec trRec =>
                  rw [ihForce thRec (.ok vRec trRec) (by simp) hrec]
                  dsimp only
                  simp only [hrec] at h
                  cases hpstep : evalPrimStep .rowMapTypes [quoteThunk thFn, quoteVal vRec] with
                  | domainErr | stuck => simpa [hpstep] using h
                  | ok resTerm =>
                    simp only [hpstep] at h ⊢
                    cases hres : evalCore n E [] resTerm with
                    | budgetErr => simp [hres] at h; exact absurd h.symm hnb
                    | domainErr =>
                      rw [ihEval [] resTerm .domainErr (by simp) hres]
                      simpa [hres] using h
                    | ok vr trRes =>
                      rw [ihEval [] resTerm (.ok vr trRes) (by simp) hres]
                      simpa [hres] using h
        · simp only [hmt, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hnl : normThunkListCore n E ths with
          | budgetErr => simp [hnl] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihNormList ths .domainErr (by simp) hnl]
            simpa [hnl] using h
          | ok normArgs trArgs =>
            rw [ihNormList ths (.ok normArgs trArgs) (by simp) hnl]
            dsimp only
            simp only [hnl] at h
            cases hpstep : evalPrimStep op normArgs with
            | domainErr | stuck => simpa [hpstep] using h
            | ok resTerm =>
              simp only [hpstep] at h ⊢
              cases hres : evalCore n E [] resTerm with
              | budgetErr => simp [hres] at h; exact absurd h.symm hnb
              | domainErr =>
                rw [ihEval [] resTerm .domainErr (by simp) hres]
                simpa [hres] using h
              | ok vr trRes =>
                rw [ihEval [] resTerm (.ok vr trRes) (by simp) hres]
                simpa [hres] using h
      · -- 6. evalArmsCore
        intro env idx vs arms r hnb h
        cases arms with
        | nil => simpa [evalArmsCore] using h
        | cons arm rest =>
          obtain ⟨p, b⟩ := arm
          simp only [evalArmsCore] at h ⊢
          cases hmv : matchValCore n E p vs with
          | budgetErr => simp [hmv] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihMatchVal p vs .domainErr (by simp) hmv]
            simpa [hmv] using h
          | ok pairM trM =>
            rw [ihMatchVal p vs (.ok pairM trM) (by simp) hmv]
            obtain ⟨vs', resM⟩ := pairM
            simp only [hmv] at h
            cases resM with
            | yes bThs =>
              dsimp only at h ⊢
              cases hb : evalCore n E (bThs.reverse ++ env) b with
              | budgetErr => simp [hb] at h; exact absurd h.symm hnb
              | domainErr =>
                rw [ihEval (bThs.reverse ++ env) b .domainErr (by simp) hb]
                simpa [hb] using h
              | ok vr trB =>
                rw [ihEval (bThs.reverse ++ env) b (.ok vr trB) (by simp) hb]
                simpa [hb] using h
            | apart =>
              dsimp only at h ⊢
              cases hr : evalArmsCore n E env (idx + 1) vs' rest with
              | budgetErr => simp [hr] at h; exact absurd h.symm hnb
              | domainErr =>
                rw [ihArms env (idx + 1) vs' rest .domainErr (by simp) hr]
                simpa [hr] using h
              | ok vr trR =>
                rw [ihArms env (idx + 1) vs' rest (.ok vr trR) (by simp) hr]
                simpa [hr] using h
            | unknown => exact h

end Flick.TypeIndex
