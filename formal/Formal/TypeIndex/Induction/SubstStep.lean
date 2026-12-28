import Formal.TypeIndex.Induction.Scoped
import Formal.TypeIndex.Reduce

/-!
# Reduction and conversion under a substitution

Conversion proved of open terms holds at every instance of their variables:
matching (`matchPat_yes_subst`), a primitive that gives a value
(`evalPrimStep_subst`), one step (`Step.subst`) and conversion (`Conv.subst`) are
stable under a parallel substitution in an environment whose equations are closed.
`Conv.subst_conv` is the congruence that a rewrite uses: convertible terms may
replace the variables of any term.
-/

namespace Flick.TypeIndex

private theorem substList_append (σ : Nat → Term) (xs ys : List Term) :
    substList σ (xs ++ ys) = substList σ xs ++ substList σ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [substList, ih]

private theorem substList_eq_map (σ : Nat → Term) (ts : List Term) :
    substList σ ts = ts.map (Term.subst σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [substList, ih]

/-! ## Matching -/

mutual
  theorem matchPat_yes_subst (σ : Nat → Term) :
      ∀ {p : Pat} {t : Term} {bs : List Term},
        matchPat p t = .yes bs → matchPat p (t.subst σ) = .yes (substList σ bs)
    | .any, _, _, h => by simp [matchPat] at h; subst h; rfl
    | .var _, _, _, h => by simp [matchPat] at h; subst h; rfl
    | .or p₁ p₂, t, bs, h => by
      simp only [matchPat] at h
      cases h₁ : matchPat p₁ t with
      | yes b₁ =>
        simp [h₁] at h
        subst h
        simp [matchPat, matchPat_yes_subst σ h₁, substList]
      | apart | unknown =>
        cases h₂ : matchPat p₂ t <;> simp [h₁, h₂] at h
        subst h
        simp only [matchPat, matchPat_yes_subst σ h₂]
        cases matchPat p₁ (t.subst σ) <;> rfl
    | .ctor tag fs, t, bs, h => by
      cases t <;> simp only [matchPat] at h <;> try cases h
      rename_i c args
      split at h
      · rename_i hc
        simp only [Term.subst, matchPat, substList_length, hc, ↓reduceIte]
        exact matchPatList_yes_subst σ h
      · cases h
    | .sym s, t, bs, h => by
      cases t <;> simp only [matchPat] at h <;> try cases h
      split at h <;> cases h
      rename_i hs
      simp [Term.subst, matchPat, hs, substList]
    | .chr c, t, bs, h => by
      cases t <;> simp only [matchPat] at h <;> try cases h
      split at h <;> cases h
      rename_i hs
      simp [Term.subst, matchPat, hs, substList]
    | .int n, t, bs, h => by
      cases t <;> simp only [matchPat] at h <;> try cases h
      split at h <;> cases h
      rename_i hs
      simp [Term.subst, matchPat, hs, substList]

  theorem matchPatList_yes_subst (σ : Nat → Term) :
      ∀ {ps : List Pat} {ts bs : List Term},
        matchPatList ps ts = .yes bs → matchPatList ps (substList σ ts) = .yes (substList σ bs)
    | [], [], _, h => by simp [matchPatList] at h; subst h; rfl
    | p :: ps, t :: ts, bs, h => by
      simp only [matchPatList] at h
      cases hp : matchPat p t <;> cases hps : matchPatList ps ts <;> simp [hp, hps] at h
      subst h
      simp [substList, matchPatList, matchPat_yes_subst σ hp, matchPatList_yes_subst σ hps,
        substList_append]
    | [], _ :: _, _, h => by simp [matchPatList] at h
    | _ :: _, [], _, h => by simp [matchPatList] at h
end

/-! ## Primitives -/

private theorem subst_ofNat (σ : Nat → Term) : ∀ n : Nat, (ofNat n).subst σ = ofNat n
  | 0 => rfl
  | n + 1 => by simp [ofNat, Term.subst, substList, subst_ofNat σ n]

private theorem toNat?_subst (σ : Nat → Term) :
    ∀ {t : Term} {n : Nat}, toNat? t = some n → t.subst σ = t := by
  intro t
  induction t using toNat?.induct with
  | case1 => intros; rfl
  | case2 rest ih =>
    intro n h
    simp only [toNat?, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, _⟩ := h
    simp [Term.subst, substList, ih hm]
  | case3 t h1 h2 =>
    intro n h
    simp [toNat?] at h

private theorem substFields_insertField (σ : Nat → Term) (l : String) (t : Term)
    (fs : List (String × Term)) :
    substFields σ (insertField (l, t) fs) = insertField (l, t.subst σ) (substFields σ fs) := by
  induction fs with
  | nil => rfl
  | cons hd rest ih =>
    obtain ⟨l', t'⟩ := hd
    simp only [insertField, substFields]
    split
    · rfl
    · split
      · rfl
      · simp [substFields, ih]

private theorem substFields_canonicalFields (σ : Nat → Term) (fs : List (String × Term)) :
    substFields σ (canonicalFields fs) = canonicalFields (substFields σ fs) := by
  induction fs with
  | nil => rfl
  | cons hd rest ih =>
    obtain ⟨l, t⟩ := hd
    simp [canonicalFields, substFields, substFields_insertField, ih]

private theorem substFields_eq_map (σ : Nat → Term) (fs : List (String × Term)) :
    substFields σ fs = fs.map fun (l, t) => (l, t.subst σ) := by
  induction fs with
  | nil => rfl
  | cons hd rest ih => obtain ⟨l, t⟩ := hd; simp [substFields, ih]

private theorem subst_labels (σ : Nat → Term) (fs : List (String × Term)) :
    (ofList .symbol (fs.map fun (l, _) => .sym l.toList)).subst σ =
      ofList .symbol ((substFields σ fs).map fun (l, _) => .sym l.toList) := by
  induction fs with
  | nil => rfl
  | cons hd rest ih =>
    obtain ⟨l, t⟩ := hd
    simp only [List.map_cons, ofList, Term.subst, substList, ih, substFields]

private theorem no_value {b : Bool} {res : Term}
    (h : (if b then PrimStepRes.stuck else .domainErr) = .ok res) : False := by
  cases b <;> cases h

/-- A primitive that gives a value gives the value of its arguments' instance. -/
theorem evalPrimStep_subst (σ : Nat → Term) {op : PrimOp} {args : List Term} {res : Term}
    (h : evalPrimStep op args = .ok res) :
    evalPrimStep op (substList σ args) = .ok (res.subst σ) := by
  unfold evalPrimStep at h
  split at h
  · split at h
    · split at h <;> (cases h; rename_i hu; simp [substList, Term.subst, evalPrimStep, hu])
    · exact (no_value h).elim
  · split at h
    · cases h; rfl
    · exact (no_value h).elim
  · split at h
    · cases h; rfl
    · exact (no_value h).elim
  · split at h
    · cases h
      simp only [substList, Term.subst, evalPrimStep, ← substFields_canonicalFields, subst_labels]
    · exact (no_value h).elim
  · split at h
    · rename_i k fs
      have hany : (canonicalFields (substFields σ fs)).any (fun (l, _) => l == String.ofList k) =
          (canonicalFields fs).any (fun (l, _) => l == String.ofList k) := by
        rw [← substFields_canonicalFields, substFields_eq_map, List.any_map]
        rfl
      split at h <;> cases h <;> rename_i hf <;>
        simp only [substList, Term.subst, evalPrimStep, hany, hf] <;> rfl
    · exact (no_value h).elim
  · split at h
    · rename_i k fs
      have hfind : (canonicalFields (substFields σ fs)).find?
            (fun (l, _) => l == String.ofList k) =
          ((canonicalFields fs).find? (fun (l, _) => l == String.ofList k)).map
            fun (l, t) => (l, t.subst σ) := by
        rw [← substFields_canonicalFields, substFields_eq_map, List.find?_map]
        rfl
      split at h <;> cases h <;> rename_i hf <;>
        simp only [substList, Term.subst, evalPrimStep, hfind, hf] <;> rfl
    · exact (no_value h).elim
  · split at h
    · cases h
      simp only [substList, Term.subst, evalPrimStep, ← substFields_canonicalFields]
      simp only [substFields_eq_map, List.map_map]
      rfl
    · exact (no_value h).elim
  · split at h
    · rename_i a b ha hb
      split at h <;> cases h
      rename_i c hc
      simp [substList, toNat?_subst σ ha, toNat?_subst σ hb, evalPrimStep, ha, hb, hc, subst_ofNat]
    · exact (no_value h).elim
  · split at h
    · split at h
      · rename_i q r hq
        split at h <;> cases h
        rename_i q' hq'
        simp [substList, Term.subst, evalPrimStep, hq, hq']
      · cases h
    · exact (no_value h).elim
  · cases h

/-! ## Steps -/

private theorem substBindings_subst (σ : Nat → Term) (bs : List Term) (t : Term) :
    (substBindings bs t).subst σ =
      substBindings (substList σ bs) (t.subst (liftSubst bs.length σ)) := by
  simp only [substBindings]
  rw [Term.subst_comp, Term.subst_comp]
  congr 1
  funext i
  have hrev : (substList σ bs).reverse = bs.reverse.map (Term.subst σ) := by
    rw [substList_eq_map, List.map_reverse]
  by_cases hi : i < bs.length
  · have hget : bs.reverse[i]? = some (bs.reverse[i]'(by simpa using hi)) :=
      List.getElem?_eq_getElem _
    simp only [liftSubst, hi, ↓reduceIte, Term.subst, envSubst, hrev, List.getElem?_map, hget,
      Option.map_some]
  · have hnone : bs.reverse[i]? = none := List.getElem?_eq_none (by simp; omega)
    have hlen : bs.length = (substList σ bs).reverse.length := by simp
    simp only [liftSubst, hi, ↓reduceIte, envSubst, hnone, List.length_reverse]
    rw [hlen, shift_subst_envSubst]
    simp [Term.subst]

private theorem substOne_subst (σ : Nat → Term) (u t : Term) :
    (substOne u t).subst σ = substOne (u.subst σ) (t.subst (liftSubst 1 σ)) :=
  substBindings_subst σ [u] t

/-- What a call of a closed equation runs is the instance of what it ran. -/
private theorem substBindings_closed_subst (σ : Nat → Term) {bs : List Term} {body : Term}
    (h : body.scoped bs.length = true) :
    (substBindings bs body).subst σ = substBindings (substList σ bs) body := by
  rw [substBindings_subst]
  congr 1
  rw [← Term.subst_var body, Term.subst_comp]
  refine Term.subst_ext (fun i hi => ?_) body h
  simp [Term.subst, liftSubst, hi]

private theorem substList_snoc (σ : Nat → Term) (args : List Term) (arg : Term) :
    substList σ (args ++ [arg]) = substList σ args ++ [arg.subst σ] := by
  simp [substList_append, substList]

/-- **A step is stable under substitution.** -/
theorem Step.subst {E : Env} (hE : E.Closed) {t₁ t₂ : Term} (h : Step E t₁ t₂) :
    ∀ σ : Nat → Term, Step E (t₁.subst σ) (t₂.subst σ) := by
  refine @Step.rec E
    (fun t₁ t₂ _ => ∀ σ, Step E (t₁.subst σ) (t₂.subst σ))
    (fun ts₁ ts₂ _ => ∀ σ, StepList E (substList σ ts₁) (substList σ ts₂))
    (fun fs₁ fs₂ _ => ∀ σ, StepFields E (substFields σ fs₁) (substFields σ fs₂))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t₁ t₂ h
  · intro hint dom body arg σ
    rw [substOne_subst]
    exact .beta
  · intro c args arg fks rk hsig hlt σ
    simp only [Term.subst, substList_snoc]
    exact .appCtor hsig (by simpa using hlt)
  · intro name args arg eq heq hlt σ
    simp only [Term.subst, substList_snoc]
    exact .appCall heq (by simpa using hlt)
  · intro op args arg hlt σ
    simp only [Term.subst, substList_snoc]
    exact .appPrim (by simpa using hlt)
  · intro hint val body σ
    rw [substOne_subst]
    exact .letBeta
  · intros; exact .ifYes
  · intros; exact .ifNo
  · intro scrut p b rest bs hm σ
    rw [substBindings_subst, matchPat_binds_length hm]
    exact .matchYes (matchPat_yes_subst σ hm)
  · intro scrut p b rest hm σ
    exact .matchApart (apart_subst_stable σ hm)
  · intro name args eq bs heq hlen hm σ
    have hs : eq.body.scoped bs.length = true := by
      rw [matchPatList_binds_length hm]
      exact hE name eq heq
    rw [substBindings_closed_subst σ hs]
    exact .callBeta heq (by simpa using hlen) (matchPatList_yes_subst σ hm)
  · intro op args res hlen hev σ
    exact .primBeta (by simpa using hlen) (evalPrimStep_subst σ hev)
  · intro _ _ _ _ ih σ; exact .appL (ih σ)
  · intro _ _ _ _ ih σ; exact .appR (ih σ)
  · intro _ _ _ _ _ ih σ; exact .ifCond (ih σ)
  · intro _ _ _ _ ih σ; exact .matchScrut (ih σ)
  · intro _ _ _ _ ih σ; exact .ctorCong (ih σ)
  · intro _ _ _ _ ih σ; exact .callCong (ih σ)
  · intro _ _ _ _ ih σ; exact .primCong (ih σ)
  · intro _ _ _ ih σ; exact .recClosedCong (ih σ)
  · intro _ _ _ _ ih σ; exact .head (ih σ)
  · intro _ _ _ _ ih σ; exact .tail (ih σ)
  · intro _ _ _ _ _ ih σ; exact .head (ih σ)
  · intro _ _ _ _ _ ih σ; exact .tail (ih σ)

/-! ## Conversion -/

/-- **Conversion is stable under substitution**: what converts with its variables
open converts at every instance of them. -/
theorem Conv.subst {E : Env} (hE : E.Closed) {t₁ t₂ : Term} (h : Conv E t₁ t₂) :
    ∀ σ : Nat → Term, Conv E (t₁.subst σ) (t₂.subst σ) := by
  refine @Conv.rec E
    (fun t₁ t₂ _ => ∀ σ, Conv E (t₁.subst σ) (t₂.subst σ))
    (fun ts₁ ts₂ _ => ∀ σ, ConvList E (substList σ ts₁) (substList σ ts₂))
    (fun as₁ as₂ _ => ∀ σ, ConvArms E (substArms σ as₁) (substArms σ as₂))
    (fun fs₁ fs₂ _ => ∀ σ, ConvFields E (substFields σ fs₁) (substFields σ fs₂))
    (fun t σ => .refl _)
    (fun _ ih σ => .symm (ih σ))
    (fun _ _ ih₁ ih₂ σ => .trans (ih₁ σ) (ih₂ σ))
    ?_
    (fun hs σ => .step (hs.subst hE σ))
    (fun _ ih σ => .ctor (ih σ))
    (fun _ ih σ => .call (ih σ))
    (fun _ ih σ => .prim (ih σ))
    (fun _ ih σ => .lam (ih _))
    (fun _ _ ih₁ ih₂ σ => .app (ih₁ σ) (ih₂ σ))
    (fun _ _ ih₁ ih₂ σ => .letIn (ih₁ σ) (ih₂ _))
    (fun _ _ _ ih₁ ih₂ ih₃ σ => .if_ (ih₁ σ) (ih₂ σ) (ih₃ σ))
    (fun _ _ ih₁ ih₂ σ => .match_ (ih₁ σ) (ih₂ σ))
    (fun _ ih σ => .recClosed (ih σ))
    (fun _ => .nil)
    (fun _ _ ih₁ ih₂ σ => .cons (ih₁ σ) (ih₂ σ))
    (fun _ => .nil)
    (fun _ _ ih₁ ih₂ σ => .cons (ih₁ _) (ih₂ σ))
    (fun _ => .nil)
    (fun _ _ ih₁ ih₂ σ => .cons (ih₁ σ) (ih₂ σ))
    t₁ t₂ h
  intro t₁ t₂ ha σ
  refine .alpha (eraseNames_alpha_eq.mpr ?_)
  rw [eraseNames_subst, eraseNames_subst, eraseNames_alpha_eq.mp ha]

private theorem ren_eq_subst (ξ : Nat → Nat) (t : Term) :
    t.ren ξ = t.subst fun i => .var (ξ i) := by
  rw [← Term.subst_var (t.ren ξ), Term.ren_subst]

private theorem liftSubst_conv {E : Env} (hE : E.Closed) {σ τ : Nat → Term}
    (h : ∀ i, Conv E (σ i) (τ i)) (k i : Nat) :
    Conv E (liftSubst k σ i) (liftSubst k τ i) := by
  simp only [liftSubst]
  split
  · exact .refl _
  · simp only [Term.shift, ren_eq_subst]
    exact (h _).subst hE _

mutual
  /-- **Conversion is a congruence for substitution**: convertible terms may stand
  for the variables of any term, under its binders too. -/
  theorem Conv.subst_conv {E : Env} (hE : E.Closed) {σ τ : Nat → Term}
      (h : ∀ i, Conv E (σ i) (τ i)) (t : Term) : Conv E (t.subst σ) (t.subst τ) := by
    cases t with
    | var i => exact h i
    | sym _ | chr _ | int _ => exact .refl _
    | ctor c args => exact .ctor (ConvList.subst_conv hE h args)
    | call n args => exact .call (ConvList.subst_conv hE h args)
    | prim op args => exact .prim (ConvList.subst_conv hE h args)
    | lam hint d b => exact .lam (Conv.subst_conv hE (liftSubst_conv hE h 1) b)
    | app f a => exact .app (Conv.subst_conv hE h f) (Conv.subst_conv hE h a)
    | letIn hint v b =>
      exact .letIn (Conv.subst_conv hE h v) (Conv.subst_conv hE (liftSubst_conv hE h 1) b)
    | if_ c y e =>
      exact .if_ (Conv.subst_conv hE h c) (Conv.subst_conv hE h y) (Conv.subst_conv hE h e)
    | match_ s arms => exact .match_ (Conv.subst_conv hE h s) (ConvArms.subst_conv hE h arms)
    | recClosed fs => exact .recClosed (ConvFields.subst_conv hE h fs)

  theorem ConvList.subst_conv {E : Env} (hE : E.Closed) {σ τ : Nat → Term}
      (h : ∀ i, Conv E (σ i) (τ i)) (ts : List Term) :
      ConvList E (substList σ ts) (substList τ ts) := by
    cases ts with
    | nil => exact .nil
    | cons t ts => exact .cons (Conv.subst_conv hE h t) (ConvList.subst_conv hE h ts)

  theorem ConvArms.subst_conv {E : Env} (hE : E.Closed) {σ τ : Nat → Term}
      (h : ∀ i, Conv E (σ i) (τ i)) (arms : List (Pat × Term)) :
      ConvArms E (substArms σ arms) (substArms τ arms) := by
    cases arms with
    | nil => exact .nil
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      exact .cons (Conv.subst_conv hE (liftSubst_conv hE h p.binds) b)
        (ConvArms.subst_conv hE h rest)

  theorem ConvFields.subst_conv {E : Env} (hE : E.Closed) {σ τ : Nat → Term}
      (h : ∀ i, Conv E (σ i) (τ i)) (fs : List (String × Term)) :
      ConvFields E (substFields σ fs) (substFields τ fs) := by
    cases fs with
    | nil => exact .nil
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      exact .cons (Conv.subst_conv hE h t) (ConvFields.subst_conv hE h rest)
end

end Flick.TypeIndex
