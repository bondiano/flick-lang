import Formal.TypeIndex.Reduce.Prims
import Formal.TypeIndex.Reduce.PrimsErase
import Formal.TypeIndex.Reduce.Step
import Formal.TypeIndex.Reduce.Domain
import Formal.TypeIndex.Reduce.Eval
import Formal.TypeIndex.Reduce.ApartStep
import Formal.TypeIndex.Reduce.Apart
import Formal.TypeIndex.Reduce.NbeStep
import Formal.TypeIndex.Reduce.Nbe
import Formal.TypeIndex.Reduce.MonoStep
import Formal.TypeIndex.Reduce.Mono
import Formal.TypeIndex.Reduce.AlphaStep

namespace Flick.TypeIndex

private theorem eval_norm_eraseNames (fuel : Nat) (E : Env) : AlphaProps fuel E := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intros; rfl)
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := alpha_step_1_to_6 n E ih
    obtain ⟨ihEval, ihForce, ihApp, ihCall, ihPrim, ihArms,
      ihMatchVal, ihMatchList, ihNormVal, ihNormThunk, ihNormList, ihNormFields⟩ := ih
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 7. matchValCore
      intro p v
      cases p with
      | any | var _ => rfl
      | or p₁ p₂ =>
        simp only [eraseNamesPat, matchValCore, ihMatchVal p₁ v]
        cases matchValCore n E p₁ v with
        | domainErr | budgetErr => rfl
        | ok pair₁ tr₁ =>
          obtain ⟨v₁, res₁⟩ := pair₁
          cases res₁ with
          | yes _ => rfl
          | apart | unknown =>
            simp only [EvalResult.map, Matched.map, ihMatchVal p₂ v₁]
            cases matchValCore n E p₂ v₁ with
            | domainErr | budgetErr => rfl
            | ok pair₂ tr₂ =>
              obtain ⟨v₂, res₂⟩ := pair₂
              cases res₂ <;> rfl
      | ctor tag fs =>
        cases v with
        | ctor c ths =>
          simp only [eraseNamesPat, eraseNamesVal, matchValCore,
            eraseNamesPatList_length, eraseNamesThunkList_length]
          split
          · simp only [ihMatchList fs ths]
            cases matchThunkListCore n E fs ths <;> rfl
          · rfl
        | _ => rfl
      | sym s =>
        cases v with
        | sym s' =>
          simp only [eraseNamesPat, eraseNamesVal, matchValCore]
          split <;> rfl
        | _ => rfl
      | chr c =>
        cases v with
        | chr c' =>
          simp only [eraseNamesPat, eraseNamesVal, matchValCore]
          split <;> rfl
        | _ => rfl
      | int m =>
        cases v with
        | int m' =>
          simp only [eraseNamesPat, eraseNamesVal, matchValCore]
          split <;> rfl
        | _ => rfl
    · -- 8. matchThunkListCore
      intro ps ths
      cases ps with
      | nil =>
        cases ths <;> rfl
      | cons p psRest =>
        cases ths with
        | nil =>
          cases p <;> rfl
        | cons th thsRest =>
          cases hp : p with
          | any =>
            simp only [eraseNamesPatList, eraseNamesPat, eraseNamesThunkList,
              matchThunkListCore, ihMatchList psRest thsRest]
            cases matchThunkListCore n E psRest thsRest <;> rfl
          | var _ =>
            simp only [eraseNamesPatList, eraseNamesPat, eraseNamesThunkList,
              matchThunkListCore, ihMatchList psRest thsRest]
            cases matchThunkListCore n E psRest thsRest with
            | domainErr | budgetErr => rfl
            | ok pair₂ tr₂ =>
              obtain ⟨rThs, res₂⟩ := pair₂
              cases res₂ <;> rfl
          | or _ _ | ctor _ _ | sym _ | chr _ | int _ =>
            have hLHS : matchThunkListCore (n + 1) (eraseNamesEnv E)
                (eraseNamesPatList (p :: psRest)) (eraseNamesThunkList (th :: thsRest)) =
                (match forceCore n (eraseNamesEnv E) (eraseNamesThunk th) with
                 | .ok v₁ tr₁ =>
                   match matchValCore n (eraseNamesEnv E) (eraseNamesPat p) v₁ with
                   | .ok (v₁', .apart) tr₂ =>
                     EvalResult.ok (.ready v₁' :: eraseNamesThunkList thsRest, .apart) (tr₁ ++ tr₂)
                   | .ok (v₁', .yes b₁) tr₂ =>
                     match matchThunkListCore n (eraseNamesEnv E) (eraseNamesPatList psRest)
                         (eraseNamesThunkList thsRest) with
                     | .ok (rThs, .apart) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .apart) (tr₁ ++ tr₂ ++ tr₃)
                     | .ok (rThs, .yes b₂) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .yes (b₁ ++ b₂)) (tr₁ ++ tr₂ ++ tr₃)
                     | .ok (rThs, .unknown) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .unknown) (tr₁ ++ tr₂ ++ tr₃)
                     | .domainErr => .domainErr
                     | .budgetErr => .budgetErr
                   | .ok (v₁', .unknown) tr₂ =>
                     match matchThunkListCore n (eraseNamesEnv E) (eraseNamesPatList psRest)
                         (eraseNamesThunkList thsRest) with
                     | .ok (rThs, .apart) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .apart) (tr₁ ++ tr₂ ++ tr₃)
                     | .ok (rThs, _) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .unknown) (tr₁ ++ tr₂ ++ tr₃)
                     | .domainErr => .domainErr
                     | .budgetErr => .budgetErr
                   | .domainErr => .domainErr
                   | .budgetErr => .budgetErr
                 | .domainErr => .domainErr
                 | .budgetErr => .budgetErr) := by
              rw [hp]; rfl
            have hRHS : matchThunkListCore (n + 1) E (p :: psRest) (th :: thsRest) =
                (match forceCore n E th with
                 | .ok v₁ tr₁ =>
                   match matchValCore n E p v₁ with
                   | .ok (v₁', .apart) tr₂ =>
                     EvalResult.ok (.ready v₁' :: thsRest, .apart) (tr₁ ++ tr₂)
                   | .ok (v₁', .yes b₁) tr₂ =>
                     match matchThunkListCore n E psRest thsRest with
                     | .ok (rThs, .apart) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .apart) (tr₁ ++ tr₂ ++ tr₃)
                     | .ok (rThs, .yes b₂) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .yes (b₁ ++ b₂)) (tr₁ ++ tr₂ ++ tr₃)
                     | .ok (rThs, .unknown) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .unknown) (tr₁ ++ tr₂ ++ tr₃)
                     | .domainErr => .domainErr
                     | .budgetErr => .budgetErr
                   | .ok (v₁', .unknown) tr₂ =>
                     match matchThunkListCore n E psRest thsRest with
                     | .ok (rThs, .apart) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .apart) (tr₁ ++ tr₂ ++ tr₃)
                     | .ok (rThs, _) tr₃ =>
                       EvalResult.ok (.ready v₁' :: rThs, .unknown) (tr₁ ++ tr₂ ++ tr₃)
                     | .domainErr => .domainErr
                     | .budgetErr => .budgetErr
                   | .domainErr => .domainErr
                   | .budgetErr => .budgetErr
                 | .domainErr => .domainErr
                 | .budgetErr => .budgetErr) := by
              rw [hp]; rfl
            rw [← hp, hLHS, hRHS, ihForce th]
            cases forceCore n E th with
            | domainErr | budgetErr => rfl
            | ok v₁ tr₁ =>
              dsimp only [EvalResult.map]
              rw [ihMatchVal p v₁]
              cases matchValCore n E p v₁ with
              | domainErr | budgetErr => rfl
              | ok pair₁ tr₂ =>
                obtain ⟨v₁', res₁⟩ := pair₁
                cases res₁ with
                | apart => rfl
                | yes b₁ =>
                  dsimp only [EvalResult.map, Matched.map]
                  rw [ihMatchList psRest thsRest]
                  cases matchThunkListCore n E psRest thsRest with
                  | domainErr | budgetErr => rfl
                  | ok pair₂ tr₃ =>
                    obtain ⟨rThs, res₂⟩ := pair₂
                    cases res₂ <;>
                      simp [EvalResult.map, Matched.map, eraseNamesThunkList,
                        eraseNamesThunk, eraseNamesThunkList_append]
                | unknown =>
                  dsimp only [EvalResult.map, Matched.map]
                  rw [ihMatchList psRest thsRest]
                  cases matchThunkListCore n E psRest thsRest with
                  | domainErr | budgetErr => rfl
                  | ok pair₂ tr₃ =>
                    obtain ⟨rThs, res₂⟩ := pair₂
                    cases res₂ <;> rfl
    · -- 9. normValCore
      intro v
      have hq := quoteVal_eraseNames v
      cases v with
      | ctor c ths =>
        simp only [eraseNamesVal, normValCore, ihNormList ths]
        cases normThunkListCore n E ths <;> rfl
      | recClosed fs =>
        simp only [eraseNamesVal, normValCore, ihNormFields fs]
        cases normThunkFieldsCore n E fs <;> rfl
      | lam _ _ _ _ | partialCall _ _ | partialPrim _ _
      | sym _ | chr _ | int _ | neu _ =>
        dsimp only [eraseNamesVal, normValCore, EvalResult.map] at hq ⊢
        exact congrArg (EvalResult.ok · []) hq
    · -- 10. normThunkCore
      intro th
      simp only [normThunkCore, ihForce th]
      cases forceCore n E th with
      | domainErr | budgetErr => rfl
      | ok v tr₁ =>
        simp only [EvalResult.map, ihNormVal v]
        cases normValCore n E v <;> rfl
    · -- 11. normThunkListCore
      intro ths
      cases ths with
      | nil => rfl
      | cons th rest =>
        simp only [eraseNamesThunkList, normThunkListCore, ihNormThunk th]
        cases normThunkCore n E th with
        | domainErr | budgetErr => rfl
        | ok nf₁ tr₁ =>
          simp only [EvalResult.map, ihNormList rest]
          cases normThunkListCore n E rest <;> rfl
    · -- 12. normThunkFieldsCore
      intro fs
      cases fs with
      | nil => rfl
      | cons field rest =>
        obtain ⟨l, th⟩ := field
        simp only [eraseNamesThunkFields, normThunkFieldsCore, ihNormThunk th]
        cases normThunkCore n E th with
        | domainErr | budgetErr => rfl
        | ok nf₁ tr₁ =>
          simp only [EvalResult.map, ihNormFields rest]
          cases normThunkFieldsCore n E rest <;> rfl

theorem normTraced_eraseNames (E : Env) (fuel : Nat) (t : Term) :
    normTraced (eraseNamesEnv E) fuel (eraseNames t) =
      (normTraced E fuel t).map eraseNames :=
  (eval_norm_eraseNames fuel E).2.2.2.2.2.2.2.2.2.1 (.delayed t [])

/-- **Determinism modulo binder names (`normTraced_alpha_det`)**: α-equivalent
index terms normalize with identical stop behavior, identical reduction trace,
and α-equivalent normal forms. -/
theorem normTraced_alpha_det (E : Env) (fuel : Nat) {t₁ t₂ : Term}
    (hAlpha : AlphaEquiv t₁ t₂) :
    (normTraced E fuel t₁).map eraseNames = (normTraced E fuel t₂).map eraseNames := by
  rw [← normTraced_eraseNames, ← normTraced_eraseNames, eraseNames_alpha_eq.mp hAlpha]

theorem normTraced_alpha_ok {E : Env} {fuel : Nat} {t₁ t₂ nf₁ : Term} {tr : List TraceStep}
    (hAlpha : AlphaEquiv t₁ t₂)
    (h₁ : normTraced E fuel t₁ = .ok nf₁ tr) :
    ∃ nf₂, normTraced E fuel t₂ = .ok nf₂ tr ∧ AlphaEquiv nf₁ nf₂ := by
  have hdet := normTraced_alpha_det E fuel hAlpha
  rw [h₁] at hdet
  cases h₂ : normTraced E fuel t₂ with
  | domainErr | budgetErr =>
    rw [h₂] at hdet
    cases hdet
  | ok nf₂ tr₂ =>
    rw [h₂] at hdet
    simp only [EvalResult.map, EvalResult.ok.injEq] at hdet
    obtain ⟨heq, rfl⟩ := hdet
    exact ⟨nf₂, rfl, eraseNames_alpha_eq.mpr heq⟩

end Flick.TypeIndex
