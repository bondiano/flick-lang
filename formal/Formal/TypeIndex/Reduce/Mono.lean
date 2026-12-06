import Formal.TypeIndex.Reduce.MonoStep

namespace Flick.TypeIndex

theorem eval_norm_mono (fuel₁ : Nat) (E : Env) :
    ∀ {fuel₂ : Nat}, fuel₁ ≤ fuel₂ → MonoProps fuel₁ fuel₂ E := by
  induction fuel₁ with
  | zero =>
    intro fuel₂ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intros
      rename_i r hnb h
      exact absurd h.symm hnb
  | succ n ih =>
    intro fuel₂ hle
    cases fuel₂ with
    | zero => omega
    | succ m =>
      have hnm : n ≤ m := by omega
      have ihm := ih hnm
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mono_step_1_to_6 n m E ihm
      obtain ⟨ihEval, ihForce, ihApp, ihCall, ihPrim, ihArms,
        ihMatchVal, ihMatchList, ihNormVal, ihNormThunk, ihNormList, ihNormFields⟩ := ihm
      refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- 7. matchValCore
        intro p v r hnb h
        cases p with
        | any | var _ | sym _ | chr _ | int _ =>
          simpa [matchValCore] using h
        | or p₁ p₂ =>
          simp only [matchValCore] at h ⊢
          cases hm₁ : matchValCore n E p₁ v with
          | budgetErr => simp [hm₁] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihMatchVal p₁ v .domainErr (by simp) hm₁]
            simpa [hm₁] using h
          | ok pair₁ tr₁ =>
            rw [ihMatchVal p₁ v (.ok pair₁ tr₁) (by simp) hm₁]
            obtain ⟨v₁, res₁⟩ := pair₁
            simp only [hm₁] at h
            cases res₁ with
            | yes _ => exact h
            | apart | unknown =>
              dsimp only at h ⊢
              cases hm₂ : matchValCore n E p₂ v₁ with
              | budgetErr => simp [hm₂] at h; exact absurd h.symm hnb
              | domainErr =>
                rw [ihMatchVal p₂ v₁ .domainErr (by simp) hm₂]
                simpa [hm₂] using h
              | ok pair₂ tr₂ =>
                rw [ihMatchVal p₂ v₁ (.ok pair₂ tr₂) (by simp) hm₂]
                simpa [hm₂] using h
        | ctor tag fs =>
          cases v with
          | ctor c ths =>
            simp only [matchValCore] at h ⊢
            by_cases hcond : (c.tag == tag && fs.length == ths.length) = true
            · simp only [hcond, ↓reduceIte] at h ⊢
              cases hml : matchThunkListCore n E fs ths with
              | budgetErr => simp [hml] at h; exact absurd h.symm hnb
              | domainErr =>
                rw [ihMatchList fs ths .domainErr (by simp) hml]
                simpa [hml] using h
              | ok pairL trL =>
                rw [ihMatchList fs ths (.ok pairL trL) (by simp) hml]
                simpa [hml] using h
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact h
          | _ => simpa [matchValCore] using h
      · -- 8. matchThunkListCore
        intro ps ths r hnb h
        cases ps with
        | nil =>
          cases ths <;> simpa [matchThunkListCore] using h
        | cons p psRest =>
          cases ths with
          | nil =>
            cases p <;> simpa [matchThunkListCore] using h
          | cons th thsRest =>
            cases hp : p with
            | any =>
              rw [hp] at h
              simp only [matchThunkListCore] at h ⊢
              cases hml : matchThunkListCore n E psRest thsRest with
              | budgetErr => simp [hml] at h; exact absurd h.symm hnb
              | domainErr =>
                rw [ihMatchList psRest thsRest .domainErr (by simp) hml]
                simpa [hml] using h
              | ok pair₂ tr₂ =>
                rw [ihMatchList psRest thsRest (.ok pair₂ tr₂) (by simp) hml]
                simpa [hml] using h
            | var _ =>
              rw [hp] at h
              simp only [matchThunkListCore] at h ⊢
              cases hml : matchThunkListCore n E psRest thsRest with
              | budgetErr => simp [hml] at h; exact absurd h.symm hnb
              | domainErr =>
                rw [ihMatchList psRest thsRest .domainErr (by simp) hml]
                simpa [hml] using h
              | ok pair₂ tr₂ =>
                rw [ihMatchList psRest thsRest (.ok pair₂ tr₂) (by simp) hml]
                simpa [hml] using h
            | or _ _ | ctor _ _ | sym _ | chr _ | int _ =>
              rw [hp] at h
              simp only [matchThunkListCore] at h ⊢
              rw [← hp] at h ⊢
              cases hf : forceCore n E th with
              | budgetErr => simp [hf] at h; exact absurd h.symm hnb
              | domainErr =>
                rw [ihForce th .domainErr (by simp) hf]
                simpa [hf] using h
              | ok v₁ tr₁ =>
                rw [ihForce th (.ok v₁ tr₁) (by simp) hf]
                dsimp only
                simp only [hf] at h
                cases hmv : matchValCore n E p v₁ with
                | budgetErr => simp [hmv] at h; exact absurd h.symm hnb
                | domainErr =>
                  rw [ihMatchVal p v₁ .domainErr (by simp) hmv]
                  simpa [hmv] using h
                | ok pair₁ tr₂ =>
                  rw [ihMatchVal p v₁ (.ok pair₁ tr₂) (by simp) hmv]
                  obtain ⟨v₁', res₁⟩ := pair₁
                  simp only [hmv] at h
                  cases res₁ with
                  | apart => exact h
                  | yes b₁ | unknown =>
                    dsimp only at h ⊢
                    cases hml : matchThunkListCore n E psRest thsRest with
                    | budgetErr => simp [hml] at h; exact absurd h.symm hnb
                    | domainErr =>
                      rw [ihMatchList psRest thsRest .domainErr (by simp) hml]
                      simpa [hml] using h
                    | ok pair₂ tr₃ =>
                      rw [ihMatchList psRest thsRest (.ok pair₂ tr₃) (by simp) hml]
                      simpa [hml] using h
      · -- 9. normValCore
        intro v r hnb h
        cases v with
        | ctor c ths =>
          simp only [normValCore] at h ⊢
          cases hnl : normThunkListCore n E ths with
          | budgetErr => simp [hnl] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihNormList ths .domainErr (by simp) hnl]
            simpa [hnl] using h
          | ok args trL =>
            rw [ihNormList ths (.ok args trL) (by simp) hnl]
            simpa [hnl] using h
        | recClosed fs =>
          simp only [normValCore] at h ⊢
          cases hnf : normThunkFieldsCore n E fs with
          | budgetErr => simp [hnf] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihNormFields fs .domainErr (by simp) hnf]
            simpa [hnf] using h
          | ok fields trF =>
            rw [ihNormFields fs (.ok fields trF) (by simp) hnf]
            simpa [hnf] using h
        | _ => simpa [normValCore] using h
      · -- 10. normThunkCore
        intro th r hnb h
        simp only [normThunkCore] at h ⊢
        cases hf : forceCore n E th with
        | budgetErr => simp [hf] at h; exact absurd h.symm hnb
        | domainErr =>
          rw [ihForce th .domainErr (by simp) hf]
          simpa [hf] using h
        | ok v tr₁ =>
          rw [ihForce th (.ok v tr₁) (by simp) hf]
          dsimp only
          simp only [hf] at h
          cases hnv : normValCore n E v with
          | budgetErr => simp [hnv] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihNormVal v .domainErr (by simp) hnv]
            simpa [hnv] using h
          | ok nf tr₂ =>
            rw [ihNormVal v (.ok nf tr₂) (by simp) hnv]
            simpa [hnv] using h
      · -- 11. normThunkListCore
        intro ths r hnb h
        cases ths with
        | nil => simpa [normThunkListCore] using h
        | cons th rest =>
          simp only [normThunkListCore] at h ⊢
          cases h1 : normThunkCore n E th with
          | budgetErr => simp [h1] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihNormThunk th .domainErr (by simp) h1]
            simpa [h1] using h
          | ok nf₁ tr₁ =>
            rw [ihNormThunk th (.ok nf₁ tr₁) (by simp) h1]
            dsimp only
            simp only [h1] at h
            cases h2 : normThunkListCore n E rest with
            | budgetErr => simp [h2] at h; exact absurd h.symm hnb
            | domainErr =>
              rw [ihNormList rest .domainErr (by simp) h2]
              simpa [h2] using h
            | ok nfs₂ tr₂ =>
              rw [ihNormList rest (.ok nfs₂ tr₂) (by simp) h2]
              simpa [h2] using h
      · -- 12. normThunkFieldsCore
        intro fs r hnb h
        cases fs with
        | nil => simpa [normThunkFieldsCore] using h
        | cons field rest =>
          obtain ⟨l, th⟩ := field
          simp only [normThunkFieldsCore] at h ⊢
          cases h1 : normThunkCore n E th with
          | budgetErr => simp [h1] at h; exact absurd h.symm hnb
          | domainErr =>
            rw [ihNormThunk th .domainErr (by simp) h1]
            simpa [h1] using h
          | ok nf₁ tr₁ =>
            rw [ihNormThunk th (.ok nf₁ tr₁) (by simp) h1]
            dsimp only
            simp only [h1] at h
            cases h2 : normThunkFieldsCore n E rest with
            | budgetErr => simp [h2] at h; exact absurd h.symm hnb
            | domainErr =>
              rw [ihNormFields rest .domainErr (by simp) h2]
              simpa [h2] using h
            | ok nfs₂ tr₂ =>
              rw [ihNormFields rest (.ok nfs₂ tr₂) (by simp) h2]
              simpa [h2] using h

/-- **Fuel-budget determinism (`normTraced_fuel_det`)**: any two fuel budgets that
finish without exhausting fuel produce identical outcomes and traces. -/
theorem normTraced_fuel_det (E : Env) {fuel₁ fuel₂ : Nat} {t : Term}
    (h₁ : normTraced E fuel₁ t ≠ .budgetErr)
    (h₂ : normTraced E fuel₂ t ≠ .budgetErr) :
    normTraced E fuel₁ t = normTraced E fuel₂ t := by
  by_cases hle : fuel₁ ≤ fuel₂
  · exact ((eval_norm_mono fuel₁ E hle).2.2.2.2.2.2.2.2.2.1 (.delayed t [])
      (normTraced E fuel₁ t) h₁ rfl).symm
  · have hle' : fuel₂ ≤ fuel₁ := by omega
    exact (eval_norm_mono fuel₂ E hle').2.2.2.2.2.2.2.2.2.1 (.delayed t [])
      (normTraced E fuel₂ t) h₂ rfl


end Flick.TypeIndex
