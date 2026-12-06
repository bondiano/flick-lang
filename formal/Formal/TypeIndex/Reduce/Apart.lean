import Formal.TypeIndex.Reduce.ApartStep

namespace Flick.TypeIndex

theorem eval_apart_and_match_props (fuel : Nat) (E : Env) : ApartProps fuel E := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ h; cases h
    · intro _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := apart_step_123 n E ih
    obtain ⟨ihEval, ihForce, ihMatchVal, ihMatchList⟩ := ih
    refine ⟨h1, h2, h3, ?_⟩
    · -- matchThunkListCore
      intro ps ths ths' res tr h
      cases ps with
      | nil =>
        cases ths with
        | nil =>
          simp only [matchThunkListCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          refine ⟨.nil, ?_, fun ha => (by cases ha)⟩
          intro bThs hy
          cases hy
          rfl
        | cons _ _ =>
          simp only [matchThunkListCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreservedList.refl _, fun _ hy => (by cases hy), fun _ => rfl⟩
      | cons p psRest =>
        cases ths with
        | nil =>
          simp only [matchThunkListCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨.nil, fun _ hy => (by cases hy), fun _ => rfl⟩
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
              obtain ⟨⟨rfl, rfl⟩, _⟩ := h
              obtain ⟨hapML, hyesML, hapartML⟩ := ihMatchList psRest thsRest rThs res₂ tr₂ hml
              refine ⟨.cons (ApartPreserved.refl _) hapML, ?_, ?_⟩
              · intro bThs hy
                simp [quoteThunkList, matchPatList, matchPat, hyesML bThs hy]
              · intro ha
                simp [quoteThunkList, matchPatList, matchPat, hapartML ha]
          | var hint =>
            rw [hp] at h
            simp only [matchThunkListCore] at h
            cases hml : matchThunkListCore n E psRest thsRest with
            | domainErr | budgetErr => simp [hml] at h
            | ok pair₂ tr₂ =>
              obtain ⟨rThs, res₂⟩ := pair₂
              simp only [hml] at h
              obtain ⟨hapML, hyesML, hapartML⟩ := ihMatchList psRest thsRest rThs res₂ tr₂ hml
              cases res₂ with
              | apart =>
                simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                refine ⟨.cons (ApartPreserved.refl _) hapML, fun _ hy => (by cases hy), ?_⟩
                intro _
                simp [quoteThunkList, matchPatList, matchPat, hapartML rfl]
              | yes b₂ =>
                simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                refine ⟨.cons (ApartPreserved.refl _) hapML, ?_, fun ha => (by cases ha)⟩
                intro bThs hy
                cases hy
                simp [quoteThunkList, matchPatList, matchPat, hyesML b₂ rfl]
              | unknown =>
                simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                exact ⟨.cons (ApartPreserved.refl _) hapML,
                  fun _ hy => (by cases hy), fun ha => (by cases ha)⟩
          | or _ _ | ctor _ _ | sym _ | chr _ | int _ =>
            rw [hp] at h
            simp only [matchThunkListCore] at h
            rw [← hp] at h ⊢
            cases hf : forceCore n E th with
            | domainErr | budgetErr => simp [hf] at h
            | ok v₁ tr₁ =>
              simp only [hf] at h
              have hapF := ihForce th v₁ tr₁ hf
              cases hmv : matchValCore n E p v₁ with
              | domainErr | budgetErr => simp [hmv] at h
              | ok pair₁ tr₂ =>
                obtain ⟨v₁', res₁⟩ := pair₁
                simp only [hmv] at h
                obtain ⟨hapMV, hyesMV, hapartMV⟩ := ihMatchVal p v₁ v₁' res₁ tr₂ hmv
                cases res₁ with
                | apart =>
                  simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                  refine ⟨.cons (hapF.trans hapMV) (ApartPreservedList.refl _),
                    fun _ hy => (by cases hy), ?_⟩
                  intro _
                  simp [quoteThunkList, quoteThunk, matchPatList, hapartMV rfl]
                | yes b₁ =>
                  cases hml : matchThunkListCore n E psRest thsRest with
                  | domainErr | budgetErr => simp [hml] at h
                  | ok pair₂ tr₃ =>
                    obtain ⟨rThs, res₂⟩ := pair₂
                    simp only [hml] at h
                    obtain ⟨hapML, hyesML, hapartML⟩ := ihMatchList psRest thsRest rThs res₂ tr₃ hml
                    cases res₂ with
                    | apart =>
                      simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                      refine ⟨.cons (hapF.trans hapMV) hapML, fun _ hy => (by cases hy), ?_⟩
                      intro _
                      simp only [quoteThunkList, quoteThunk, matchPatList, hapartML rfl]
                      exact matchPatList_apart_right' (matchPat p (quoteVal v₁'))
                    | yes b₂ =>
                      simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                      refine ⟨.cons (hapF.trans hapMV) hapML, ?_, fun ha => (by cases ha)⟩
                      intro bThs hy
                      cases hy
                      simp [quoteThunkList, quoteThunk, matchPatList,
                        hyesMV b₁ rfl, hyesML b₂ rfl, quoteThunkList_append]
                    | unknown =>
                      simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                      exact ⟨.cons (hapF.trans hapMV) hapML,
                        fun _ hy => (by cases hy), fun ha => (by cases ha)⟩
                | unknown =>
                  cases hml : matchThunkListCore n E psRest thsRest with
                  | domainErr | budgetErr => simp [hml] at h
                  | ok pair₂ tr₃ =>
                    obtain ⟨rThs, res₂⟩ := pair₂
                    simp only [hml] at h
                    obtain ⟨hapML, _, hapartML⟩ := ihMatchList psRest thsRest rThs res₂ tr₃ hml
                    cases res₂ with
                    | apart =>
                      simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                      refine ⟨.cons (hapF.trans hapMV) hapML, fun _ hy => (by cases hy), ?_⟩
                      intro _
                      simp only [quoteThunkList, quoteThunk, matchPatList, hapartML rfl]
                      exact matchPatList_apart_right' (matchPat p (quoteVal v₁'))
                    | yes _ | unknown =>
                      simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                      exact ⟨.cons (hapF.trans hapMV) hapML,
                        fun _ hy => (by cases hy), fun ha => (by cases ha)⟩


end Flick.TypeIndex
