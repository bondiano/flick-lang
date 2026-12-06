import Formal.TypeIndex.Reduce.Eval

namespace Flick.TypeIndex

/-! ## Apartness Preservation Across Single-Force Refinement -/

/-- `t₁` and `t₂` agree on every apartness judgment (`matchPat p t₁ = .apart → matchPat p t₂ = .apart`). -/
def ApartPreserved (t₁ t₂ : Term) : Prop :=
  ∀ p : Pat, matchPat p t₁ = .apart → matchPat p t₂ = .apart

theorem ApartPreserved.refl (t : Term) : ApartPreserved t t :=
  fun _ h => h

theorem ApartPreserved.trans {t₁ t₂ t₃ : Term}
    (h₁₂ : ApartPreserved t₁ t₂) (h₂₃ : ApartPreserved t₂ t₃) : ApartPreserved t₁ t₃ :=
  fun p hp => h₂₃ p (h₁₂ p hp)

theorem not_apart_of_isNeutralHead {t : Term} (h : isNeutralHead t = true) :
    ∀ p : Pat, matchPat p t ≠ .apart
  | .any => by simp [matchPat]
  | .var _ => by simp [matchPat]
  | .or p₁ p₂ => by
    simp only [matchPat]
    intro hap
    have ih₁ := not_apart_of_isNeutralHead h p₁
    cases hm₁ : matchPat p₁ t <;> cases hm₂ : matchPat p₂ t <;>
      simp [hm₁, hm₂] at hap
    exact ih₁ hm₁
  | .ctor _ _ => by cases t <;> simp [isNeutralHead] at h <;> simp [matchPat]
  | .sym _ => by cases t <;> simp [isNeutralHead] at h <;> simp [matchPat]
  | .chr _ => by cases t <;> simp [isNeutralHead] at h <;> simp [matchPat]
  | .int _ => by cases t <;> simp [isNeutralHead] at h <;> simp [matchPat]

inductive ApartPreservedList : List Term → List Term → Prop where
  | nil : ApartPreservedList [] []
  | cons {t₁ t₂ ts₁ ts₂} :
      ApartPreserved t₁ t₂ → ApartPreservedList ts₁ ts₂ →
      ApartPreservedList (t₁ :: ts₁) (t₂ :: ts₂)

theorem ApartPreservedList.refl : ∀ ts : List Term, ApartPreservedList ts ts
  | [] => .nil
  | t :: ts => .cons (ApartPreserved.refl t) (ApartPreservedList.refl ts)

theorem ApartPreservedList.length_eq :
    ∀ {ts₁ ts₂ : List Term}, ApartPreservedList ts₁ ts₂ → ts₁.length = ts₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [ApartPreservedList.length_eq h]

theorem matchPatList_apart_right' (m : Matched (List Term)) :
    (match m, (Matched.apart : Matched (List Term)) with
     | .apart, _ => Matched.apart
     | _, .apart => Matched.apart
     | .yes b₁, .yes b₂ => Matched.yes (b₁ ++ b₂)
     | _, _ => Matched.unknown) = .apart := by
  cases m <;> rfl

theorem ApartPreservedList.matchPatList {ts₁ ts₂ : List Term}
    (h : ApartPreservedList ts₁ ts₂) :
    ∀ ps : List Pat, matchPatList ps ts₁ = .apart → matchPatList ps ts₂ = .apart := by
  induction h with
  | nil =>
    intro ps h
    exact h
  | @cons t₁ t₂ r₁ r₂ ht _ ihr =>
    intro ps h
    cases ps with
    | nil => rfl
    | cons p psRest =>
      simp only [_root_.Flick.TypeIndex.matchPatList] at h ⊢
      have hdisj : matchPat p t₁ = .apart ∨ _root_.Flick.TypeIndex.matchPatList psRest r₁ = .apart := by
        cases hp : matchPat p t₁ <;> cases hps : _root_.Flick.TypeIndex.matchPatList psRest r₁ <;>
          simp [hp, hps] at h <;> simp
      rcases hdisj with hp | hps
      · simp [ht p hp]
      · rw [ihr psRest hps]
        exact matchPatList_apart_right' (matchPat p t₂)

theorem ApartPreserved.ctor {c : Ctor} {args₁ args₂ : List Term}
    (h : ApartPreservedList args₁ args₂) :
    ApartPreserved (.ctor c args₁) (.ctor c args₂) := by
  intro p
  exact go h p
where
  go {c : Ctor} {args₁ args₂ : List Term} (h : ApartPreservedList args₁ args₂) :
      ∀ p : Pat, matchPat p (.ctor c args₁) = .apart → matchPat p (.ctor c args₂) = .apart
    | .any, hp => by simp [matchPat] at hp
    | .var _, hp => by simp [matchPat] at hp
    | .or p₁ p₂, hp => by
      simp only [matchPat] at hp ⊢
      have ⟨h₁, h₂⟩ :
          matchPat p₁ (.ctor c args₁) = .apart ∧ matchPat p₂ (.ctor c args₁) = .apart := by
        cases hm₁ : matchPat p₁ (.ctor c args₁) <;> cases hm₂ : matchPat p₂ (.ctor c args₁) <;>
          simp [hm₁, hm₂] at hp
        exact ⟨rfl, rfl⟩
      simp [go h p₁ h₁, go h p₂ h₂]
    | .ctor tag fs, hp => by
      have hlen := ApartPreservedList.length_eq h
      simp only [matchPat, ← hlen] at hp ⊢
      split at hp
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        exact h.matchPatList fs hp
      · rename_i hcond
        simp [hcond]
    | .sym _, _ | .chr _, _ | .int _, _ => rfl


abbrev ApartProps (fuel : Nat) (E : Env) : Prop :=
    (∀ env t v tr,
      evalCore fuel E env t = .ok v tr →
      ApartPreserved (t.subst (envSubst (quoteThunkList env))) (quoteVal v)) ∧
    (∀ th v tr,
      forceCore fuel E th = .ok v tr →
      ApartPreserved (quoteThunk th) (quoteVal v)) ∧
    (∀ p v v' res tr,
      matchValCore fuel E p v = .ok (v', res) tr →
      ApartPreserved (quoteVal v) (quoteVal v') ∧
      (∀ bThs, res = .yes bThs → matchPat p (quoteVal v') = .yes (quoteThunkList bThs)) ∧
      (res = .apart → matchPat p (quoteVal v') = .apart)) ∧
    (∀ ps ths ths' res tr,
      matchThunkListCore fuel E ps ths = .ok (ths', res) tr →
      ApartPreservedList (quoteThunkList ths) (quoteThunkList ths') ∧
      (∀ bThs, res = .yes bThs → matchPatList ps (quoteThunkList ths') = .yes (quoteThunkList bThs)) ∧
      (res = .apart → matchPatList ps (quoteThunkList ths') = .apart))

theorem apart_step_123 (n : Nat) (E : Env) (ih : ApartProps n E) :
    (∀ env t v tr,
      evalCore (n + 1) E env t = .ok v tr →
      ApartPreserved (t.subst (envSubst (quoteThunkList env))) (quoteVal v)) ∧
    (∀ th v tr,
      forceCore (n + 1) E th = .ok v tr →
      ApartPreserved (quoteThunk th) (quoteVal v)) ∧
    (∀ p v v' res tr,
      matchValCore (n + 1) E p v = .ok (v', res) tr →
      ApartPreserved (quoteVal v) (quoteVal v') ∧
      (∀ bThs, res = .yes bThs → matchPat p (quoteVal v') = .yes (quoteThunkList bThs)) ∧
      (res = .apart → matchPat p (quoteVal v') = .apart)) := by
    obtain ⟨ihEval, ihForce, ihMatchVal, ihMatchList⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · -- evalCore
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
          exact ApartPreserved.refl _
      | lam hint dom body =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ApartPreserved.refl _
      | ctor c args =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp only [Term.subst, quoteVal, quoteThunkList_suspend]
        exact ApartPreserved.refl _
      | sym s =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ApartPreserved.refl _
      | chr c =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ApartPreserved.refl _
      | int m =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ApartPreserved.refl _
      | recClosed fs =>
        simp only [evalCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp only [Term.subst, quoteVal, quoteThunkFields_suspend]
        exact ApartPreserved.refl _
      | letIn _ _ _ | app _ _ | call _ _ | prim _ _ | if_ _ _ _ | match_ _ _ =>
        intro p hp
        exfalso
        exact not_apart_of_isNeutralHead rfl p hp
    · -- forceCore
      intro th v tr h
      cases th with
      | ready w =>
        simp only [forceCore, EvalResult.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ApartPreserved.refl _
      | delayed expr env =>
        simp only [forceCore] at h
        exact ihEval env expr v tr h
    · -- matchValCore
      intro p v v' res tr h
      cases p with
      | any =>
        simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, _⟩ := h
        refine ⟨ApartPreserved.refl _, ?_, fun ha => (by cases ha)⟩
        intro bThs hy
        cases hy
        rfl
      | var _ =>
        simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, _⟩ := h
        refine ⟨ApartPreserved.refl _, ?_, fun ha => (by cases ha)⟩
        intro bThs hy
        cases hy
        rfl
      | or p₁ p₂ =>
        simp only [matchValCore] at h
        cases hm₁ : matchValCore n E p₁ v with
        | domainErr | budgetErr => simp [hm₁] at h
        | ok pair₁ tr₁ =>
          obtain ⟨v₁, res₁⟩ := pair₁
          have ⟨hap₁, hyes₁, hapart₁⟩ := ihMatchVal p₁ v v₁ res₁ tr₁ hm₁
          cases res₁ with
          | yes b₁ =>
            simp only [hm₁, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, _⟩ := h
            refine ⟨hap₁, ?_, fun ha => (by cases ha)⟩
            intro bThs hy
            cases hy
            have hp₁ := hyes₁ b₁ rfl
            simp [matchPat, hp₁, quoteThunkList]
          | apart =>
            simp only [hm₁] at h
            cases hm₂ : matchValCore n E p₂ v₁ with
            | domainErr | budgetErr => simp [hm₂] at h
            | ok pair₂ tr₂ =>
              obtain ⟨v₂, res₂⟩ := pair₂
              have ⟨hap₂, hyes₂, hapart₂⟩ := ihMatchVal p₂ v₁ v₂ res₂ tr₂ hm₂
              have hp₁Apart : matchPat p₁ (quoteVal v₂) = .apart :=
                hap₂ p₁ (hapart₁ rfl)
              cases res₂ with
              | yes b₂ =>
                simp only [hm₂, EvalResult.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                refine ⟨hap₁.trans hap₂, ?_, fun ha => (by cases ha)⟩
                intro bThs hy
                cases hy
                have hp₂ := hyes₂ b₂ rfl
                simp [matchPat, hp₁Apart, hp₂, quoteThunkList]
              | apart =>
                simp only [hm₂, EvalResult.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                refine ⟨hap₁.trans hap₂, fun _ hy => (by cases hy), ?_⟩
                intro _
                simp [matchPat, hp₁Apart, hapart₂ rfl]
              | unknown =>
                simp only [hm₂, EvalResult.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                exact ⟨hap₁.trans hap₂, fun _ hy => (by cases hy), fun ha => (by cases ha)⟩
          | unknown =>
            simp only [hm₁] at h
            cases hm₂ : matchValCore n E p₂ v₁ with
            | domainErr | budgetErr => simp [hm₂] at h
            | ok pair₂ tr₂ =>
              obtain ⟨v₂, res₂⟩ := pair₂
              have ⟨hap₂, hyes₂, _⟩ := ihMatchVal p₂ v₁ v₂ res₂ tr₂ hm₂
              cases res₂ with
              | yes b₂ =>
                simp only [hm₂, EvalResult.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                refine ⟨hap₁.trans hap₂, ?_, fun ha => (by cases ha)⟩
                intro bThs hy
                cases hy
                have hp₂ := hyes₂ b₂ rfl
                simp only [matchPat, hp₂, quoteThunkList]
                cases matchPat p₁ (quoteVal v₂) <;> rfl
              | apart | unknown =>
                simp only [hm₂, EvalResult.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, _⟩ := h
                exact ⟨hap₁.trans hap₂, fun _ hy => (by cases hy), fun ha => (by cases ha)⟩
      | ctor tag fs =>
        cases v with
        | ctor c ths =>
          simp only [matchValCore] at h
          by_cases hcond : (c.tag == tag && fs.length == ths.length) = true
          · simp only [hcond, ↓reduceIte] at h
            cases hml : matchThunkListCore n E fs ths with
            | domainErr | budgetErr => simp [hml] at h
            | ok pairL trL =>
              obtain ⟨ths', resL⟩ := pairL
              simp only [hml, EvalResult.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, _⟩ := h
              obtain ⟨hapL, hyesL, hapartL⟩ := ihMatchList fs ths ths' resL trL hml
              have hlenEq : ths'.length = ths.length := by
                have hq := ApartPreservedList.length_eq hapL
                simpa using hq.symm
              refine ⟨ApartPreserved.ctor hapL, ?_, ?_⟩
              · intro bThs hy
                simp [quoteVal, matchPat, hlenEq, hcond, hyesL bThs hy]
              · intro ha
                simp [quoteVal, matchPat, hlenEq, hcond, hapartL ha]
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, _⟩ := h
            refine ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), ?_⟩
            intro _
            simp [quoteVal, matchPat, hcond]
        | sym _ | chr _ | int _ | recClosed _ | lam _ _ _ _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), fun _ => rfl⟩
        | partialCall _ _ | partialPrim _ _ | neu _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), fun ha => (by cases ha)⟩
      | sym s =>
        cases v with
        | sym s' =>
          simp only [matchValCore] at h
          by_cases hs : (s == s') = true
          · simp only [hs, ↓reduceIte, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, _⟩ := h
            refine ⟨ApartPreserved.refl _, ?_, fun ha => (by cases ha)⟩
            intro bThs hy
            cases hy
            simp [quoteVal, matchPat, hs, quoteThunkList]
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, _⟩ := h
            refine ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), ?_⟩
            intro _
            simp [quoteVal, matchPat, hs]
        | ctor _ _ | chr _ | int _ | recClosed _ | lam _ _ _ _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), fun _ => rfl⟩
        | partialCall _ _ | partialPrim _ _ | neu _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), fun ha => (by cases ha)⟩
      | chr c =>
        cases v with
        | chr c' =>
          simp only [matchValCore] at h
          by_cases hc : (c == c') = true
          · simp only [hc, ↓reduceIte, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, _⟩ := h
            refine ⟨ApartPreserved.refl _, ?_, fun ha => (by cases ha)⟩
            intro bThs hy
            cases hy
            simp [quoteVal, matchPat, hc, quoteThunkList]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, _⟩ := h
            refine ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), ?_⟩
            intro _
            simp [quoteVal, matchPat, hc]
        | ctor _ _ | sym _ | int _ | recClosed _ | lam _ _ _ _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), fun _ => rfl⟩
        | partialCall _ _ | partialPrim _ _ | neu _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), fun ha => (by cases ha)⟩
      | int m =>
        cases v with
        | int m' =>
          simp only [matchValCore] at h
          by_cases hm : (m == m') = true
          · simp only [hm, ↓reduceIte, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, _⟩ := h
            refine ⟨ApartPreserved.refl _, ?_, fun ha => (by cases ha)⟩
            intro bThs hy
            cases hy
            simp [quoteVal, matchPat, hm, quoteThunkList]
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, EvalResult.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, _⟩ := h
            refine ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), ?_⟩
            intro _
            simp [quoteVal, matchPat, hm]
        | ctor _ _ | sym _ | chr _ | recClosed _ | lam _ _ _ _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), fun _ => rfl⟩
        | partialCall _ _ | partialPrim _ _ | neu _ =>
          simp only [matchValCore, EvalResult.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, _⟩ := h
          exact ⟨ApartPreserved.refl _, fun _ hy => (by cases hy), fun ha => (by cases ha)⟩

end Flick.TypeIndex
