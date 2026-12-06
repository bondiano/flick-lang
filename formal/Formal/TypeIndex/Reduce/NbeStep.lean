import Formal.TypeIndex.Reduce.Apart

namespace Flick.TypeIndex

abbrev NbeProps (fuel : Nat) (E : Env) : Prop :=
    (∀ env t v tr,
      evalCore fuel E env t = .ok v tr →
      Conv E (t.subst (envSubst (quoteThunkList env))) (quoteVal v)) ∧
    (∀ th v tr,
      forceCore fuel E th = .ok v tr →
      Conv E (quoteThunk th) (quoteVal v)) ∧
    (∀ vf thArg vr tr,
      evalAppCore fuel E vf thArg = .ok vr tr →
      Conv E (.app (quoteVal vf) (quoteThunk thArg)) (quoteVal vr)) ∧
    (∀ name eq ths vr tr,
      E.lookupEq name = some eq →
      ths.length = eq.paramKinds.length →
      evalCallCore fuel E name eq ths = .ok vr tr →
      Conv E (.call name (quoteThunkList ths)) (quoteVal vr)) ∧
    (∀ op ths vr tr,
      ths.length = op.arity →
      evalPrimCore fuel E op ths = .ok vr tr →
      Conv E (.prim op (quoteThunkList ths)) (quoteVal vr)) ∧
    (∀ env idx vs arms vr tr,
      evalArmsCore fuel E env idx vs arms = .ok vr tr →
      Conv E (.match_ (quoteVal vs) (substArms (envSubst (quoteThunkList env)) arms)) (quoteVal vr)) ∧
    (∀ p v v' res tr,
      matchValCore fuel E p v = .ok (v', res) tr →
      Conv E (quoteVal v) (quoteVal v')) ∧
    (∀ ps ths ths' res tr,
      matchThunkListCore fuel E ps ths = .ok (ths', res) tr →
      ConvList E (quoteThunkList ths) (quoteThunkList ths') ∧ ths'.length = ths.length) ∧
    (∀ v nf tr,
      normValCore fuel E v = .ok nf tr →
      Conv E (quoteVal v) nf) ∧
    (∀ th nf tr,
      normThunkCore fuel E th = .ok nf tr →
      Conv E (quoteThunk th) nf) ∧
    (∀ ths nfs tr,
      normThunkListCore fuel E ths = .ok nfs tr →
      ConvList E (quoteThunkList ths) nfs ∧ nfs.length = ths.length) ∧
    (∀ fs nfs tr,
      normThunkFieldsCore fuel E fs = .ok nfs tr →
      ConvFields E (quoteThunkFields fs) nfs)

theorem nbe_step_1_to_5 (n : Nat) (E : Env) (ih : NbeProps n E) :
    (∀ env t v tr,
      evalCore (n + 1) E env t = .ok v tr →
      Conv E (t.subst (envSubst (quoteThunkList env))) (quoteVal v)) ∧
    (∀ th v tr,
      forceCore (n + 1) E th = .ok v tr →
      Conv E (quoteThunk th) (quoteVal v)) ∧
    (∀ vf thArg vr tr,
      evalAppCore (n + 1) E vf thArg = .ok vr tr →
      Conv E (.app (quoteVal vf) (quoteThunk thArg)) (quoteVal vr)) ∧
    (∀ name eq ths vr tr,
      E.lookupEq name = some eq →
      ths.length = eq.paramKinds.length →
      evalCallCore (n + 1) E name eq ths = .ok vr tr →
      Conv E (.call name (quoteThunkList ths)) (quoteVal vr)) ∧
    (∀ op ths vr tr,
      ths.length = op.arity →
      evalPrimCore (n + 1) E op ths = .ok vr tr →
      Conv E (.prim op (quoteThunkList ths)) (quoteVal vr)) := by
    obtain ⟨ihEval, ihForce, ihApp, ihCall, ihPrim, ihArms,
      ihMatchVal, ihMatchList, ihNormVal, ihNormThunk, ihNormList, ihNormFields⟩ := ih
    have ⟨_, _, hMatchValProps, hMatchListProps⟩ := eval_apart_and_match_props n E
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. evalCore
      intro env t v tr h
      cases t with
      | var i =>
        simp only [evalCore] at h
        cases hi : env[i]? with
        | some th =>
          rw [hi] at h
          have hq : (Term.var i).subst (envSubst (quoteThunkList env)) = quoteThunk th := by
            simp [Term.subst, envSubst, quoteThunkList_getElem?, hi]
          rw [hq]
          exact ihForce th v tr h
        | none =>
          rw [hi] at h
          simp only [EvalResult.ok.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp [Term.subst, envSubst, quoteThunkList_getElem?, hi, quoteVal, quoteNeutral]
          exact .refl _
      | lam hint dom body =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .refl _
      | ctor c args =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp only [Term.subst, quoteVal, quoteThunkList_suspend]
        exact .refl _
      | sym s =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .refl _
      | chr c =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .refl _
      | int m =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .refl _
      | recClosed fs =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp only [Term.subst, quoteVal, quoteThunkFields_suspend]
        exact .refl _
      | letIn hint val body =>
        simp only [evalCore] at h
        have hstep : Conv E
            ((Term.letIn hint val body).subst (envSubst (quoteThunkList env)))
            (body.subst (envSubst (quoteThunkList (.delayed val env :: env)))) := by
          simp only [Term.subst, quoteThunkList, quoteThunk]
          rw [← substOne_liftSubst_envSubst]
          exact .step .letBeta
        exact .trans hstep (ihEval _ body v tr h)
      | app fn arg =>
        simp only [evalCore] at h
        cases hfn : evalCore n E env fn with
        | domainErr | budgetErr => simp [hfn] at h
        | ok vf trFn =>
          simp only [hfn] at h
          cases happ : evalAppCore n E vf (.delayed arg env) with
          | domainErr | budgetErr => simp [happ] at h
          | ok vr trApp =>
            simp only [happ, EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            have hc1 : Conv E
                ((Term.app fn arg).subst (envSubst (quoteThunkList env)))
                (.app (quoteVal vf) (quoteThunk (.delayed arg env))) :=
              .app (ihEval env fn vf trFn hfn) (.refl _)
            exact .trans hc1 (ihApp vf (.delayed arg env) vr trApp happ)
      | call name args =>
        simp only [evalCore] at h
        cases heq : E.lookupEq name with
        | none =>
          simp only [heq, EvalResult.ok.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp only [Term.subst, quoteVal, quoteNeutral, quoteThunkList_suspend]
          exact .refl _
        | some eq =>
          simp only [heq] at h
          split at h
          · simp only [EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            simp only [Term.subst, quoteVal, quoteThunkList_suspend]
            exact .refl _
          · split at h
            · rename_i _ hlenB
              simp only [beq_iff_eq] at hlenB
              have hc := ihCall name eq (suspendList env args) v tr heq hlenB h
              simpa [Term.subst, quoteThunkList_suspend] using hc
            · cases h
      | prim op args =>
        simp only [evalCore] at h
        split at h
        · simp only [EvalResult.ok.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp only [Term.subst, quoteVal, quoteThunkList_suspend]
          exact .refl _
        · split at h
          · rename_i _ hlenB
            simp only [beq_iff_eq] at hlenB
            have hc := ihPrim op (suspendList env args) v tr hlenB h
            simpa [Term.subst, quoteThunkList_suspend] using hc
          · cases h
      | if_ cond yes no =>
        simp only [evalCore] at h
        cases hc : evalCore n E env cond with
        | domainErr | budgetErr => simp [hc] at h
        | ok vc trC =>
          simp only [hc] at h
          have hcondConv := ihEval env cond vc trC hc
          have hifCong : Conv E
              ((Term.if_ cond yes no).subst (envSubst (quoteThunkList env)))
              (.if_ (quoteVal vc) (quoteThunk (.delayed yes env)) (quoteThunk (.delayed no env))) :=
            .if_ hcondConv (.refl _) (.refl _)
          cases vc with
          | ctor c cArgs =>
            cases c <;> try (simp at h; done)
            · -- yes
              cases cArgs with
              | nil =>
                cases hy : forceCore n E (.delayed yes env) with
                | domainErr | budgetErr => simp [hy] at h
                | ok vy trY =>
                  simp only [hy, EvalResult.ok.injEq] at h
                  obtain ⟨rfl, _⟩ := h
                  exact .trans hifCong (.trans (.step .ifYes) (ihForce _ vy trY hy))
              | cons _ _ => simp at h
            · -- no
              cases cArgs with
              | nil =>
                cases hn : forceCore n E (.delayed no env) with
                | domainErr | budgetErr => simp [hn] at h
                | ok vn trN =>
                  simp only [hn, EvalResult.ok.injEq] at h
                  obtain ⟨rfl, _⟩ := h
                  exact .trans hifCong (.trans (.step .ifNo) (ihForce _ vn trN hn))
              | cons _ _ => simp at h
          | neu nc =>
            simp only [EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact hifCong
          | partialCall cname cargs =>
            simp only [EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact hifCong
          | partialPrim cop cargs =>
            simp only [EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact hifCong
          | lam _ _ _ _ | sym _ | chr _ | int _ | recClosed _ =>
            simp at h
      | match_ scrut arms =>
        simp only [evalCore] at h
        cases hs : evalCore n E env scrut with
        | domainErr | budgetErr => simp [hs] at h
        | ok vs trS =>
          simp only [hs] at h
          cases hm : evalArmsCore n E env 0 vs arms with
          | domainErr | budgetErr => simp [hm] at h
          | ok vm trM =>
            simp only [hm, EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            have hscrutConv := ihEval env scrut vs trS hs
            have hmatchCong : Conv E
                ((Term.match_ scrut arms).subst (envSubst (quoteThunkList env)))
                (.match_ (quoteVal vs) (substArms (envSubst (quoteThunkList env)) arms)) :=
              .match_ hscrutConv (ConvArms.refl E _)
            exact .trans hmatchCong (ihArms env 0 vs arms vm trM hm)
    · -- 2. forceCore
      intro th v tr h
      cases th with
      | ready w =>
        simp only [forceCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .refl _
      | delayed expr env =>
        simp only [forceCore] at h
        exact ihEval env expr v tr h
    · -- 3. evalAppCore
      intro vf thArg vr tr h
      cases vf with
      | lam hint dom body closEnv =>
        simp only [evalAppCore] at h
        have hstep : Conv E
            (.app (quoteVal (.lam hint dom body closEnv)) (quoteThunk thArg))
            (body.subst (envSubst (quoteThunkList (thArg :: closEnv)))) := by
          simp only [quoteVal, quoteThunkList]
          rw [← substOne_liftSubst_envSubst]
          exact .step .beta
        exact .trans hstep (ihEval (thArg :: closEnv) body vr tr h)
      | ctor c args =>
        simp only [evalAppCore] at h
        cases hsig : ctorSig E c with
        | none => simp [hsig] at h
        | some pair =>
          obtain ⟨fks, rk⟩ := pair
          simp only [hsig] at h
          split at h
          · rename_i hlt
            simp only [EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            simp only [quoteVal, quoteThunkList_append, quoteThunkList]
            exact .step (.appCtor hsig (by simpa using hlt))
          · cases h
      | partialCall name args =>
        simp only [evalAppCore] at h
        cases heq : E.lookupEq name with
        | none => simp [heq] at h
        | some eq =>
          simp only [heq] at h
          split at h
          · rename_i hlt
            have hstep : Conv E
                (.app (quoteVal (.partialCall name args)) (quoteThunk thArg))
                (.call name (quoteThunkList (args ++ [thArg]))) := by
              simp only [quoteVal, quoteThunkList_append, quoteThunkList]
              exact .step (.appCall heq (by simpa using hlt))
            split at h
            · simp only [EvalResult.ok.injEq] at h
              obtain ⟨rfl, _⟩ := h
              exact hstep
            · split at h
              · rename_i _ hlenEq
                simp only [beq_iff_eq] at hlenEq
                exact .trans hstep (ihCall name eq (args ++ [thArg]) vr tr heq hlenEq h)
              · cases h
          · cases h
      | partialPrim op args =>
        simp only [evalAppCore] at h
        split at h
        · rename_i hlt
          have hstep : Conv E
              (.app (quoteVal (.partialPrim op args)) (quoteThunk thArg))
              (.prim op (quoteThunkList (args ++ [thArg]))) := by
            simp only [quoteVal, quoteThunkList_append, quoteThunkList]
            exact .step (.appPrim (by simpa [primOp_paramKinds_length] using hlt))
          split at h
          · simp only [EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact hstep
          · split at h
            · rename_i _ hlenEq
              simp only [beq_iff_eq] at hlenEq
              exact .trans hstep (ihPrim op (args ++ [thArg]) vr tr hlenEq h)
            · cases h
        · cases h
      | neu nc =>
        simp only [evalAppCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .refl _
      | sym _ | chr _ | int _ | recClosed _ =>
        simp [evalAppCore] at h
    · -- 4. evalCallCore
      intro name eq ths vr tr heq hlen h
      simp only [evalCallCore] at h
      cases hml : matchThunkListCore n E eq.params ths with
      | domainErr | budgetErr => simp [hml] at h
      | ok pairM trM =>
        obtain ⟨ths', resM⟩ := pairM
        simp only [hml] at h
        obtain ⟨hconvArgs, hlenThs'⟩ := ihMatchList eq.params ths ths' resM trM hml
        obtain ⟨_, hyesM, _⟩ := hMatchListProps eq.params ths ths' resM trM hml
        have hcallCong : Conv E (.call name (quoteThunkList ths)) (.call name (quoteThunkList ths')) :=
          .call hconvArgs
        cases resM with
        | yes bThs =>
          cases hb : evalCore n E bThs.reverse eq.body with
          | domainErr | budgetErr => simp [hb] at h
          | ok vr' trB =>
            simp only [hb, EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            have hlenQ : (quoteThunkList ths').length = eq.paramKinds.length := by
              simp [hlenThs', hlen]
            have hstep : Conv E (.call name (quoteThunkList ths'))
                (substBindings (quoteThunkList bThs) eq.body) :=
              .step (.callBeta heq hlenQ (hyesM bThs rfl))
            have hbodyConv := ihEval bThs.reverse eq.body vr' trB hb
            rw [quoteThunkList_reverse] at hbodyConv
            exact .trans hcallCong (.trans hstep hbodyConv)
        | apart | unknown =>
          simp only [EvalResult.ok.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact hcallCong
    · -- 5. evalPrimCore
      intro op ths vr tr hlen h
      simp only [evalPrimCore] at h
      by_cases hmt : (op == .rowMapTypes) = true
      · simp only [hmt, ↓reduceIte] at h
        have hop : op = .rowMapTypes := by simpa [beq_iff_eq] using hmt
        subst hop
        cases ths with
        | nil => simp at h
        | cons thFn rest1 =>
          cases rest1 with
          | nil => simp at h
          | cons thRec rest2 =>
            cases rest2 with
            | cons _ _ => simp at h
            | nil =>
              cases hrec : forceCore n E thRec with
              | domainErr | budgetErr => simp [hrec] at h
              | ok vRec trRec =>
                simp only [hrec] at h
                have hrecConv := ihForce thRec vRec trRec hrec
                have hprimCong : Conv E
                    (.prim .rowMapTypes (quoteThunkList [thFn, thRec]))
                    (.prim .rowMapTypes [quoteThunk thFn, quoteVal vRec]) :=
                  .prim (.cons (.refl _) (.cons hrecConv .nil))
                cases hpstep : evalPrimStep .rowMapTypes [quoteThunk thFn, quoteVal vRec] with
                | domainErr => simp [hpstep] at h
                | stuck =>
                  simp only [hpstep, EvalResult.ok.injEq] at h
                  obtain ⟨rfl, _⟩ := h
                  exact hprimCong
                | ok resTerm =>
                  simp only [hpstep] at h
                  cases hres : evalCore n E [] resTerm with
                  | domainErr | budgetErr => simp [hres] at h
                  | ok vr' trRes =>
                    simp only [hres, EvalResult.ok.injEq] at h
                    obtain ⟨rfl, _⟩ := h
                    have hbeta : Conv E (.prim .rowMapTypes [quoteThunk thFn, quoteVal vRec]) resTerm :=
                      .step (.primBeta rfl hpstep)
                    have hev := ihEval [] resTerm vr' trRes hres
                    simp only [quoteThunkList, envSubst_nil, Term.subst_var] at hev
                    exact .trans hprimCong (.trans hbeta hev)
      · simp only [hmt, Bool.false_eq_true, ↓reduceIte] at h
        cases hnl : normThunkListCore n E ths with
        | domainErr | budgetErr => simp [hnl] at h
        | ok normArgs trArgs =>
          simp only [hnl] at h
          obtain ⟨hconvArgs, hlenNorm⟩ := ihNormList ths normArgs trArgs hnl
          have hprimCong : Conv E (.prim op (quoteThunkList ths)) (.prim op normArgs) :=
            .prim hconvArgs
          cases hpstep : evalPrimStep op normArgs with
          | domainErr => simp [hpstep] at h
          | stuck =>
            simp only [hpstep, EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            simpa [quoteVal, quoteNeutral, quoteThunkList_suspend, quoteThunkList,
              envSubst_nil, substList_var] using hprimCong
          | ok resTerm =>
            simp only [hpstep] at h
            cases hres : evalCore n E [] resTerm with
            | domainErr | budgetErr => simp [hres] at h
            | ok vr' trRes =>
              simp only [hres, EvalResult.ok.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hlenPK : normArgs.length = op.paramKinds.length := by
                rw [primOp_paramKinds_length, hlenNorm, hlen]
              have hbeta : Conv E (.prim op normArgs) resTerm :=
                .step (.primBeta hlenPK hpstep)
              have hev := ihEval [] resTerm vr' trRes hres
              simp only [quoteThunkList, envSubst_nil, Term.subst_var] at hev
              exact .trans hprimCong (.trans hbeta hev)

end Flick.TypeIndex
