import Formal.TypeIndex.Reduce.NbeStep

namespace Flick.TypeIndex

theorem eval_norm_conv_all (fuel : Nat) (E : Env) : NbeProps fuel E := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intros; contradiction)
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := nbe_step_1_to_5 n E ih
    obtain ⟨ihEval, ihForce, ihApp, ihCall, ihPrim, ihArms,
      ihMatchVal, ihMatchList, ihNormVal, ihNormThunk, ihNormList, ihNormFields⟩ := ih
    have ⟨_, _, hMatchValProps, hMatchListProps⟩ := eval_apart_and_match_props n E
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 6. evalArmsCore
      intro env idx vs arms vr tr h
      simp only [evalArmsCore] at h
      cases arms with
      | nil => simp at h
      | cons arm rest =>
        obtain ⟨p, b⟩ := arm
        cases hmv : matchValCore n E p vs with
        | domainErr | budgetErr => simp [hmv] at h
        | ok pairM trM =>
          obtain ⟨vs', resM⟩ := pairM
          simp only [hmv] at h
          have hvsConv := ihMatchVal p vs vs' resM trM hmv
          obtain ⟨_, hyesM, hapartM⟩ := hMatchValProps p vs vs' resM trM hmv
          have hcong : Conv E
              (.match_ (quoteVal vs) (substArms (envSubst (quoteThunkList env)) ((p, b) :: rest)))
              (.match_ (quoteVal vs') (substArms (envSubst (quoteThunkList env)) ((p, b) :: rest))) :=
            .match_ hvsConv (ConvArms.refl E _)
          cases resM with
          | yes bThs =>
            cases hb : evalCore n E (bThs.reverse ++ env) b with
            | domainErr | budgetErr => simp [hb] at h
            | ok vr' trB =>
              simp only [hb, EvalResult.ok.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hmPat := hyesM bThs rfl
              have hbinds : (quoteThunkList bThs).length = p.binds :=
                matchPat_binds_length hmPat
              have hstep : Conv E
                  (.match_ (quoteVal vs') (substArms (envSubst (quoteThunkList env)) ((p, b) :: rest)))
                  (b.subst (envSubst (quoteThunkList (bThs.reverse ++ env)))) := by
                simp only [substArms]
                have hs := Step.matchYes (E := E)
                  (b := b.subst (liftSubst p.binds (envSubst (quoteThunkList env))))
                  (rest := substArms (envSubst (quoteThunkList env)) rest)
                  hmPat
                have heqSubst :
                    substBindings (quoteThunkList bThs)
                      (b.subst (liftSubst p.binds (envSubst (quoteThunkList env)))) =
                    b.subst (envSubst (quoteThunkList (bThs.reverse ++ env))) := by
                  rw [substBindings_liftSubst_envSubst (quoteThunkList bThs)
                    (quoteThunkList env) b hbinds,
                    quoteThunkList_append, quoteThunkList_reverse]
                rw [← heqSubst]
                exact .step hs
              exact .trans hcong (.trans hstep (ihEval (bThs.reverse ++ env) b vr' trB hb))
          | apart =>
            cases hr : evalArmsCore n E env (idx + 1) vs' rest with
            | domainErr | budgetErr => simp [hr] at h
            | ok vr' trR =>
              simp only [hr, EvalResult.ok.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hmApart := hapartM rfl
              have hstep : Conv E
                  (.match_ (quoteVal vs') (substArms (envSubst (quoteThunkList env)) ((p, b) :: rest)))
                  (.match_ (quoteVal vs') (substArms (envSubst (quoteThunkList env)) rest)) :=
                .step (.matchApart hmApart)
              exact .trans hcong (.trans hstep (ihArms env (idx + 1) vs' rest vr' trR hr))
          | unknown =>
            simp only [EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact hcong
    · -- 7. matchValCore
      intro p v v' res tr h
      cases p with
      | any | var _ =>
        simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, _⟩, _⟩ := h
        exact .refl _
      | or p₁ p₂ =>
        simp only [matchValCore] at h
        cases hm₁ : matchValCore n E p₁ v with
        | domainErr | budgetErr => simp [hm₁] at h
        | ok pair₁ tr₁ =>
          obtain ⟨v₁, res₁⟩ := pair₁
          have hc₁ := ihMatchVal p₁ v v₁ res₁ tr₁ hm₁
          cases res₁ with
          | yes _ =>
            simp only [hm₁, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, _⟩, _⟩ := h
            exact hc₁
          | apart =>
            simp only [hm₁] at h
            cases hm₂ : matchValCore n E p₂ v₁ with
            | domainErr | budgetErr => simp [hm₂] at h
            | ok pair₂ tr₂ =>
              obtain ⟨v₂, res₂⟩ := pair₂
              have hc₂ := ihMatchVal p₂ v₁ v₂ res₂ tr₂ hm₂
              cases res₂ <;>
                (simp only [hm₂, EvalResult.ok.injEq, Prod.mk.injEq] at h;
                 obtain ⟨⟨rfl, _⟩, _⟩ := h;
                 exact .trans hc₁ hc₂)
          | unknown =>
            simp only [hm₁] at h
            cases hm₂ : matchValCore n E p₂ v₁ with
            | domainErr | budgetErr => simp [hm₂] at h
            | ok pair₂ tr₂ =>
              obtain ⟨v₂, res₂⟩ := pair₂
              have hc₂ := ihMatchVal p₂ v₁ v₂ res₂ tr₂ hm₂
              cases res₂ <;>
                (simp only [hm₂, EvalResult.ok.injEq, Prod.mk.injEq] at h;
                 obtain ⟨⟨rfl, _⟩, _⟩ := h;
                 exact .trans hc₁ hc₂)
      | ctor tag fs =>
        cases v with
        | ctor c ths =>
          simp only [matchValCore] at h
          split at h
          · cases hml : matchThunkListCore n E fs ths with
            | domainErr | budgetErr => simp [hml] at h
            | ok pairL trL =>
              obtain ⟨ths', resL⟩ := pairL
              simp only [hml, EvalResult.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, _⟩, _⟩ := h
              exact .ctor (ihMatchList fs ths ths' resL trL hml).1
          · simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, _⟩, _⟩ := h
            exact .refl _
        | _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, _⟩, _⟩ := h
          exact .refl _
      | sym s =>
        cases v with
        | sym s' =>
          simp only [matchValCore] at h
          split at h <;>
            (simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h;
             obtain ⟨⟨rfl, _⟩, _⟩ := h;
             exact .refl _)
        | _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, _⟩, _⟩ := h
          exact .refl _
      | chr c =>
        cases v with
        | chr c' =>
          simp only [matchValCore] at h
          split at h <;>
            (simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h;
             obtain ⟨⟨rfl, _⟩, _⟩ := h;
             exact .refl _)
        | _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, _⟩, _⟩ := h
          exact .refl _
      | int m =>
        cases v with
        | int m' =>
          simp only [matchValCore] at h
          split at h <;>
            (simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h;
             obtain ⟨⟨rfl, _⟩, _⟩ := h;
             exact .refl _)
        | _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, _⟩, _⟩ := h
          exact .refl _
    · -- 8. matchThunkListCore
      intro ps ths ths' res tr h
      cases ps with
      | nil =>
        cases ths <;>
          (simp only [matchThunkListCore, EvalResult.ok.injEq, Prod.mk.injEq] at h;
           obtain ⟨⟨rfl, _⟩, _⟩ := h;
           exact ⟨ConvList.refl E _, rfl⟩)
      | cons p psRest =>
        cases ths with
        | nil =>
          simp only [matchThunkListCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, _⟩, _⟩ := h
          exact ⟨.nil, rfl⟩
        | cons th thsRest =>
          cases hp : p with
          | any =>
            rw [hp] at h
            simp only [matchThunkListCore] at h
            cases hml : matchThunkListCore n E psRest thsRest with
            | domainErr | budgetErr => simp [hml] at h
            | ok pair₂ tr₂ =>
              obtain ⟨rThs, res₂⟩ := pair₂
              simp only [hml, EvalResult.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, _⟩, _⟩ := h
              obtain ⟨hcML, hlenML⟩ := ihMatchList psRest thsRest rThs res₂ tr₂ hml
              exact ⟨.cons (.refl _) hcML, by simp [hlenML]⟩
          | var _ =>
            rw [hp] at h
            simp only [matchThunkListCore] at h
            cases hml : matchThunkListCore n E psRest thsRest with
            | domainErr | budgetErr => simp [hml] at h
            | ok pair₂ tr₂ =>
              obtain ⟨rThs, res₂⟩ := pair₂
              simp only [hml] at h
              obtain ⟨hcML, hlenML⟩ := ihMatchList psRest thsRest rThs res₂ tr₂ hml
              cases res₂ <;>
                (simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h;
                 obtain ⟨⟨rfl, _⟩, _⟩ := h;
                 exact ⟨.cons (.refl _) hcML, by simp [hlenML]⟩)
          | or _ _ | ctor _ _ | sym _ | chr _ | int _ =>
            rw [hp] at h
            simp only [matchThunkListCore] at h
            rw [← hp] at h
            cases hf : forceCore n E th with
            | domainErr | budgetErr => simp [hf] at h
            | ok v₁ tr₁ =>
              simp only [hf] at h
              have hcF := ihForce th v₁ tr₁ hf
              cases hmv : matchValCore n E p v₁ with
              | domainErr | budgetErr => simp [hmv] at h
              | ok pair₁ tr₂ =>
                obtain ⟨v₁', res₁⟩ := pair₁
                simp only [hmv] at h
                have hcMV := ihMatchVal p v₁ v₁' res₁ tr₂ hmv
                cases res₁ with
                | apart =>
                  simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨⟨rfl, _⟩, _⟩ := h
                  exact ⟨.cons (.trans hcF hcMV) (ConvList.refl E _), rfl⟩
                | yes b₁ =>
                  cases hml : matchThunkListCore n E psRest thsRest with
                  | domainErr | budgetErr => simp [hml] at h
                  | ok pair₂ tr₃ =>
                    obtain ⟨rThs, res₂⟩ := pair₂
                    simp only [hml] at h
                    obtain ⟨hcML, hlenML⟩ := ihMatchList psRest thsRest rThs res₂ tr₃ hml
                    cases res₂ <;>
                      (simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h;
                       obtain ⟨⟨rfl, _⟩, _⟩ := h;
                       exact ⟨.cons (.trans hcF hcMV) hcML, by simp [hlenML]⟩)
                | unknown =>
                  cases hml : matchThunkListCore n E psRest thsRest with
                  | domainErr | budgetErr => simp [hml] at h
                  | ok pair₂ tr₃ =>
                    obtain ⟨rThs, res₂⟩ := pair₂
                    simp only [hml] at h
                    obtain ⟨hcML, hlenML⟩ := ihMatchList psRest thsRest rThs res₂ tr₃ hml
                    cases res₂ <;>
                      (simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h;
                       obtain ⟨⟨rfl, _⟩, _⟩ := h;
                       exact ⟨.cons (.trans hcF hcMV) hcML, by simp [hlenML]⟩)
    · -- 9. normValCore
      intro v nf tr h
      cases v with
      | ctor c ths =>
        simp only [normValCore] at h
        cases hnl : normThunkListCore n E ths with
        | domainErr | budgetErr => simp [hnl] at h
        | ok args trL =>
          simp only [hnl, EvalResult.ok.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact .ctor (ihNormList ths args trL hnl).1
      | recClosed fs =>
        simp only [normValCore] at h
        cases hnf : normThunkFieldsCore n E fs with
        | domainErr | budgetErr => simp [hnf] at h
        | ok fields trF =>
          simp only [hnf, EvalResult.ok.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact .recClosed (ihNormFields fs fields trF hnf)
      | lam _ _ _ _ | partialCall _ _ | partialPrim _ _
      | sym _ | chr _ | int _ | neu _ =>
        simp only [normValCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .refl _
    · -- 10. normThunkCore
      intro th nf tr h
      simp only [normThunkCore] at h
      cases hf : forceCore n E th with
      | domainErr | budgetErr => simp [hf] at h
      | ok v tr₁ =>
        simp only [hf] at h
        cases hnv : normValCore n E v with
        | domainErr | budgetErr => simp [hnv] at h
        | ok nf' tr₂ =>
          simp only [hnv, EvalResult.ok.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact .trans (ihForce th v tr₁ hf) (ihNormVal v nf' tr₂ hnv)
    · -- 11. normThunkListCore
      intro ths nfs tr h
      cases ths with
      | nil =>
        simp only [normThunkListCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨.nil, rfl⟩
      | cons th rest =>
        simp only [normThunkListCore] at h
        cases h1 : normThunkCore n E th with
        | domainErr | budgetErr => simp [h1] at h
        | ok nf₁ tr₁ =>
          simp only [h1] at h
          cases h2 : normThunkListCore n E rest with
          | domainErr | budgetErr => simp [h2] at h
          | ok nfs₂ tr₂ =>
            simp only [h2, EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            obtain ⟨hc₂, hlen₂⟩ := ihNormList rest nfs₂ tr₂ h2
            exact ⟨.cons (ihNormThunk th nf₁ tr₁ h1) hc₂, by simp [hlen₂]⟩
    · -- 12. normThunkFieldsCore
      intro fs nfs tr h
      cases fs with
      | nil =>
        simp only [normThunkFieldsCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .nil
      | cons field rest =>
        obtain ⟨l, th⟩ := field
        simp only [normThunkFieldsCore] at h
        cases h1 : normThunkCore n E th with
        | domainErr | budgetErr => simp [h1] at h
        | ok nf₁ tr₁ =>
          simp only [h1] at h
          cases h2 : normThunkFieldsCore n E rest with
          | domainErr | budgetErr => simp [h2] at h
          | ok nfs₂ tr₂ =>
            simp only [h2, EvalResult.ok.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact .cons (ihNormThunk th nf₁ tr₁ h1) (ihNormFields rest nfs₂ tr₂ h2)

/-- **NbE quotation bridge (`evalTraced_quote_conv`)**: weak-head evaluation of `t`
in environment `env` quotes to a `Term` declaratively convertible (`Conv`) to `t`
under the quoted environment substitution. -/
theorem evalTraced_quote_conv {E : Env} {fuel : Nat} {env : List ThunkVal}
    {t : Term} {v : Val} {tr : List TraceStep}
    (h : evalTraced E fuel env t = .ok v tr) :
    Conv E (t.subst (envSubst (quoteThunkList env))) (quote v) :=
  (eval_norm_conv_all fuel E).1 env t v tr h

/-- **Deep normalization soundness (`normTraced_conv`)**: deep normalization of `t`
produces a `Term` declaratively convertible (`Conv`) to `t`. -/
theorem normTraced_conv {E : Env} {fuel : Nat} {t nf : Term} {tr : List TraceStep}
    (h : normTraced E fuel t = .ok nf tr) :
    Conv E t nf := by
  have hc := (eval_norm_conv_all fuel E).2.2.2.2.2.2.2.2.2.1 (.delayed t []) nf tr h
  simpa [quoteThunk, quoteThunkList, envSubst_nil, Term.subst_var] using hc


end Flick.TypeIndex
