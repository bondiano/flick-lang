import Formal.TypeIndex.Syntax.Alpha

namespace Flick.TypeIndex

mutual
  theorem eraseNamesPat_idem (p : Pat) : eraseNamesPat (eraseNamesPat p) = eraseNamesPat p := by
    cases p with
    | any | var _ | sym _ | chr _ | int _ => rfl
    | or l r => simp [eraseNamesPat, eraseNamesPat_idem l, eraseNamesPat_idem r]
    | ctor tag fs => simp [eraseNamesPat, eraseNamesPatList_idem fs]

  theorem eraseNamesPatList_idem (ps : List Pat) :
      eraseNamesPatList (eraseNamesPatList ps) = eraseNamesPatList ps := by
    cases ps with
    | nil => rfl
    | cons p ps => simp [eraseNamesPatList, eraseNamesPat_idem p, eraseNamesPatList_idem ps]
end

mutual
  theorem eraseNames_idem (t : Term) : eraseNames (eraseNames t) = eraseNames t := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [eraseNames, eraseNamesList_idem args]
    | call n args => simp [eraseNames, eraseNamesList_idem args]
    | prim op args => simp [eraseNames, eraseNamesList_idem args]
    | lam _ d b => simp [eraseNames, eraseNames_idem b]
    | app f a => simp [eraseNames, eraseNames_idem f, eraseNames_idem a]
    | letIn _ v b => simp [eraseNames, eraseNames_idem v, eraseNames_idem b]
    | if_ c y n => simp [eraseNames, eraseNames_idem c, eraseNames_idem y, eraseNames_idem n]
    | match_ s arms => simp [eraseNames, eraseNames_idem s, eraseNamesArms_idem arms]
    | recClosed fs => simp [eraseNames, eraseNamesFields_idem fs]

  theorem eraseNamesList_idem (ts : List Term) :
      eraseNamesList (eraseNamesList ts) = eraseNamesList ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [eraseNamesList, eraseNames_idem t, eraseNamesList_idem ts]

  theorem eraseNamesArms_idem (arms : List (Pat × Term)) :
      eraseNamesArms (eraseNamesArms arms) = eraseNamesArms arms := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [eraseNamesArms, eraseNamesPat_idem p, eraseNames_idem b, eraseNamesArms_idem rest]

  theorem eraseNamesFields_idem (fs : List (String × Term)) :
      eraseNamesFields (eraseNamesFields fs) = eraseNamesFields fs := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [eraseNamesFields, eraseNames_idem t, eraseNamesFields_idem rest]
end

mutual
  theorem eraseNames_ren (ξ : Nat → Nat) (t : Term) :
      eraseNames (t.ren ξ) = (eraseNames t).ren ξ := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [Term.ren, eraseNames, eraseNamesList_ren]
    | call n args => simp [Term.ren, eraseNames, eraseNamesList_ren]
    | prim op args => simp [Term.ren, eraseNames, eraseNamesList_ren]
    | lam _ d b => simp [Term.ren, eraseNames, eraseNames_ren]
    | app f a => simp [Term.ren, eraseNames, eraseNames_ren]
    | letIn _ v b => simp [Term.ren, eraseNames, eraseNames_ren]
    | if_ c y n => simp [Term.ren, eraseNames, eraseNames_ren]
    | match_ s arms => simp [Term.ren, eraseNames, eraseNames_ren, eraseNamesArms_ren]
    | recClosed fs => simp [Term.ren, eraseNames, eraseNamesFields_ren]

  theorem eraseNamesList_ren (ξ : Nat → Nat) (ts : List Term) :
      eraseNamesList (renList ξ ts) = renList ξ (eraseNamesList ts) := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [renList, eraseNamesList, eraseNames_ren, eraseNamesList_ren]

  theorem eraseNamesArms_ren (ξ : Nat → Nat) (arms : List (Pat × Term)) :
      eraseNamesArms (renArms ξ arms) = renArms ξ (eraseNamesArms arms) := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [renArms, eraseNamesArms, eraseNames_ren, eraseNamesArms_ren]

  theorem eraseNamesFields_ren (ξ : Nat → Nat) (fs : List (String × Term)) :
      eraseNamesFields (renFields ξ fs) = renFields ξ (eraseNamesFields fs) := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [renFields, eraseNamesFields, eraseNames_ren, eraseNamesFields_ren]
end

theorem eraseNames_liftSubst (k : Nat) (σ : Nat → Term) :
    (fun i => eraseNames (liftSubst k σ i)) = liftSubst k (fun i => eraseNames (σ i)) := by
  funext i
  simp only [liftSubst, Term.shift]
  split
  · rfl
  · exact eraseNames_ren (· + k) (σ (i - k))

mutual
  theorem eraseNames_subst (σ : Nat → Term) (t : Term) :
      eraseNames (t.subst σ) = (eraseNames t).subst (fun i => eraseNames (σ i)) := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [Term.subst, eraseNames, eraseNamesList_subst]
    | call n args => simp [Term.subst, eraseNames, eraseNamesList_subst]
    | prim op args => simp [Term.subst, eraseNames, eraseNamesList_subst]
    | lam _ d b => simp [Term.subst, eraseNames, eraseNames_subst, eraseNames_liftSubst]
    | app f a => simp [Term.subst, eraseNames, eraseNames_subst]
    | letIn _ v b => simp [Term.subst, eraseNames, eraseNames_subst, eraseNames_liftSubst]
    | if_ c y n => simp [Term.subst, eraseNames, eraseNames_subst]
    | match_ s arms => simp [Term.subst, eraseNames, eraseNames_subst, eraseNamesArms_subst]
    | recClosed fs => simp [Term.subst, eraseNames, eraseNamesFields_subst]

  theorem eraseNamesList_subst (σ : Nat → Term) (ts : List Term) :
      eraseNamesList (substList σ ts) = substList (fun i => eraseNames (σ i)) (eraseNamesList ts) := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [substList, eraseNamesList, eraseNames_subst, eraseNamesList_subst]

  theorem eraseNamesArms_subst (σ : Nat → Term) (arms : List (Pat × Term)) :
      eraseNamesArms (substArms σ arms) =
        substArms (fun i => eraseNames (σ i)) (eraseNamesArms arms) := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [substArms, eraseNamesArms, eraseNames_subst, eraseNames_liftSubst, eraseNamesArms_subst]

  theorem eraseNamesFields_subst (σ : Nat → Term) (fs : List (String × Term)) :
      eraseNamesFields (substFields σ fs) =
        substFields (fun i => eraseNames (σ i)) (eraseNamesFields fs) := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [substFields, eraseNamesFields, eraseNames_subst, eraseNamesFields_subst]
end

theorem eraseNamesList_eq_map (ts : List Term) : eraseNamesList ts = ts.map eraseNames := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [eraseNamesList, ih]

theorem eraseNames_envSubst (vals : List Term) :
    (fun i => eraseNames (envSubst vals i)) = envSubst (eraseNamesList vals) := by
  funext i
  rw [eraseNamesList_eq_map]
  simp only [envSubst, List.getElem?_map, List.length_map]
  cases vals[i]? <;> rfl

/-! ## Ordered Three-Valued Pattern Matching and Stability of Apartness -/

/-- Three-valued pattern match outcome (`docs/formal/type-level.md`). -/
inductive Matched (α : Type) where
  | yes (val : α)
  | apart
  | unknown
  deriving DecidableEq, Repr

def Matched.map (f : α → β) : Matched α → Matched β
  | .yes v => .yes (f v)
  | .apart => .apart
  | .unknown => .unknown

/-- Core's `BEq Int` and its `LawfulBEq` come from a linear-order package whose
proofs use `Classical.choice`; matching integer literals by decidable equality
keeps apartness constructive. -/
local instance : BEq Int := instBEqOfDecidableEq

local instance : LawfulBEq Int where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

mutual
  /-- Matches `p` against `t`. Returns `.apart` only when `t` has a rigid head
  constructor, literal, record, or lambda incompatible with `p`; neutral and
  unreduced terms return `.unknown`. -/
  def matchPat : Pat → Term → Matched (List Term)
    | .any, _ => .yes []
    | .var _, t => .yes [t]
    | .or p₁ p₂, t =>
      match matchPat p₁ t, matchPat p₂ t with
      | .yes _, _ => .yes []
      | _, .yes _ => .yes []
      | .apart, .apart => .apart
      | _, _ => .unknown
    | .ctor tag fs, .ctor c args =>
      if c.tag == tag && fs.length == args.length then
        matchPatList fs args
      else
        .apart
    | .ctor _ _, .sym _ | .ctor _ _, .chr _ | .ctor _ _, .int _
    | .ctor _ _, .recClosed _ | .ctor _ _, .lam _ _ _ => .apart
    | .ctor _ _, _ => .unknown
    | .sym s, .sym s' => if s == s' then .yes [] else .apart
    | .sym _, .ctor _ _ | .sym _, .chr _ | .sym _, .int _
    | .sym _, .recClosed _ | .sym _, .lam _ _ _ => .apart
    | .sym _, _ => .unknown
    | .chr c, .chr c' => if c == c' then .yes [] else .apart
    | .chr _, .ctor _ _ | .chr _, .sym _ | .chr _, .int _
    | .chr _, .recClosed _ | .chr _, .lam _ _ _ => .apart
    | .chr _, _ => .unknown
    | .int n, .int n' => if n == n' then .yes [] else .apart
    | .int _, .ctor _ _ | .int _, .sym _ | .int _, .chr _
    | .int _, .recClosed _ | .int _, .lam _ _ _ => .apart
    | .int _, _ => .unknown

  def matchPatList : List Pat → List Term → Matched (List Term)
    | [], [] => .yes []
    | p :: ps, t :: ts =>
      match matchPat p t, matchPatList ps ts with
      | .apart, _ => .apart
      | _, .apart => .apart
      | .yes b₁, .yes b₂ => .yes (b₁ ++ b₂)
      | _, _ => .unknown
    | _, _ => .apart
end

mutual
  theorem matchPat_binds_length :
      ∀ {p : Pat} {t : Term} {bs : List Term},
        matchPat p t = .yes bs → bs.length = p.binds
    | .any, _, _, h => by simp [matchPat] at h; subst h; rfl
    | .var _, _, _, h => by simp [matchPat] at h; subst h; rfl
    | .or p₁ p₂, t, bs, h => by
      simp only [matchPat] at h
      cases h₁ : matchPat p₁ t <;> cases h₂ : matchPat p₂ t <;>
        simp [h₁, h₂] at h <;> subst h <;> rfl
    | .ctor tag fs, t, bs, h => by
      cases t <;> simp [matchPat] at h
      rename_i c args
      split at h
      · exact matchPatList_binds_length h
      · cases h
    | .sym s, t, bs, h => by
      cases t <;> simp [matchPat] at h
      split at h <;> cases h; rfl
    | .chr c, t, bs, h => by
      cases t <;> simp [matchPat] at h
      split at h <;> cases h; rfl
    | .int n, t, bs, h => by
      cases t <;> simp [matchPat] at h
      split at h <;> cases h; rfl

  theorem matchPatList_binds_length :
      ∀ {ps : List Pat} {ts : List Term} {bs : List Term},
        matchPatList ps ts = .yes bs → bs.length = patListBinds ps
    | [], [], bs, h => by simp [matchPatList] at h; subst h; rfl
    | p :: ps, t :: ts, bs, h => by
      simp only [matchPatList] at h
      cases hp : matchPat p t <;> cases hps : matchPatList ps ts <;>
        simp [hp, hps] at h
      subst h
      simp [patListBinds, matchPat_binds_length hp, matchPatList_binds_length hps]
    | [], _ :: _, _, h => by simp [matchPatList] at h
    | _ :: _, [], _, h => by simp [matchPatList] at h
end

theorem eraseNamesList_append (xs ys : List Term) :
    eraseNamesList (xs ++ ys) = eraseNamesList xs ++ eraseNamesList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eraseNamesList, ih]

mutual
  theorem eraseNames_matchPat (p : Pat) (t : Term) :
      matchPat (eraseNamesPat p) (eraseNames t) = (matchPat p t).map eraseNamesList := by
    cases p with
    | any => rfl
    | var _ => rfl
    | or p₁ p₂ =>
      simp only [eraseNamesPat, matchPat, eraseNames_matchPat p₁ t, eraseNames_matchPat p₂ t]
      cases matchPat p₁ t <;> cases matchPat p₂ t <;> rfl
    | ctor tag fs =>
      cases t with
      | ctor c args =>
        simp only [eraseNamesPat, eraseNames, matchPat, eraseNamesPatList_length,
          eraseNamesList_length]
        split
        · exact eraseNames_matchPatList fs args
        · rfl
      | sym _ | chr _ | int _ | recClosed _ | lam _ _ _ => rfl
      | var _ | call _ _ | prim _ _ | app _ _ | letIn _ _ _ | if_ _ _ _ | match_ _ _ => rfl
    | sym s =>
      cases t <;> simp only [eraseNamesPat, eraseNames, matchPat] <;> try rfl
      rename_i s'
      split <;> rfl
    | chr c =>
      cases t <;> simp only [eraseNamesPat, eraseNames, matchPat] <;> try rfl
      rename_i c'
      split <;> rfl
    | int n =>
      cases t <;> simp only [eraseNamesPat, eraseNames, matchPat] <;> try rfl
      rename_i n'
      split <;> rfl

  theorem eraseNames_matchPatList (ps : List Pat) (ts : List Term) :
      matchPatList (eraseNamesPatList ps) (eraseNamesList ts) =
        (matchPatList ps ts).map eraseNamesList := by
    cases ps with
    | nil =>
      cases ts <;> rfl
    | cons p ps =>
      cases ts with
      | nil => rfl
      | cons t ts =>
        simp only [eraseNamesPatList, eraseNamesList, matchPatList,
          eraseNames_matchPat p t, eraseNames_matchPatList ps ts]
        cases matchPat p t <;> cases matchPatList ps ts <;>
          simp [Matched.map, eraseNamesList_append]
end

private theorem matchPatList_apart_right (m : Matched (List Term)) :
    (match m, (Matched.apart : Matched (List Term)) with
     | .apart, _ => Matched.apart
     | _, .apart => Matched.apart
     | .yes b₁, .yes b₂ => Matched.yes (b₁ ++ b₂)
     | _, _ => Matched.unknown) = .apart := by
  cases m <;> rfl

mutual
  /-- **Stability of apartness under substitution**: if `p` is apart from `t`,
  then `p` remains apart from `t.subst σ` for every parallel substitution `σ`. -/
  theorem apart_subst_stable (σ : Nat → Term) :
      ∀ {p : Pat} {t : Term}, matchPat p t = .apart → matchPat p (t.subst σ) = .apart
    | .any, _, h => by simp [matchPat] at h
    | .var _, _, h => by simp [matchPat] at h
    | .or p₁ p₂, t, h => by
      simp only [matchPat] at h
      have ⟨h₁, h₂⟩ : matchPat p₁ t = .apart ∧ matchPat p₂ t = .apart := by
        cases hm₁ : matchPat p₁ t <;> cases hm₂ : matchPat p₂ t <;>
          simp [hm₁, hm₂] at h
        exact ⟨rfl, rfl⟩
      simp [matchPat, apart_subst_stable σ h₁, apart_subst_stable σ h₂]
    | .ctor tag fs, t, h => by
      cases t with
      | ctor c args =>
        simp only [matchPat] at h
        by_cases hcond : (c.tag == tag && fs.length == args.length) = true
        · rw [ite_eq_left hcond] at h
          simp only [Term.subst, matchPat, substList_length, hcond, ↓reduceIte]
          exact apart_subst_stable_list σ h
        · simp [Term.subst, matchPat, substList_length, hcond]
      | sym _ | chr _ | int _ | recClosed _ | lam _ _ _ => rfl
      | var _ | call _ _ | prim _ _ | app _ _ | letIn _ _ _ | if_ _ _ _
      | match_ _ _ => simp [matchPat] at h
    | .sym s, t, h => by
      cases t with
      | sym s' =>
        simp only [matchPat] at h
        by_cases hs : (s == s') = true
        · simp [hs] at h
        · simp [Term.subst, matchPat, hs]
      | ctor _ _ | chr _ | int _ | recClosed _ | lam _ _ _ => rfl
      | var _ | call _ _ | prim _ _ | app _ _ | letIn _ _ _ | if_ _ _ _
      | match_ _ _ => simp [matchPat] at h
    | .chr c, t, h => by
      cases t with
      | chr c' =>
        simp only [matchPat] at h
        by_cases hc : (c == c') = true
        · simp [hc] at h
        · simp [Term.subst, matchPat, hc]
      | ctor _ _ | sym _ | int _ | recClosed _ | lam _ _ _ => rfl
      | var _ | call _ _ | prim _ _ | app _ _ | letIn _ _ _ | if_ _ _ _
      | match_ _ _ => simp [matchPat] at h
    | .int n, t, h => by
      cases t with
      | int n' =>
        simp only [matchPat] at h
        by_cases hn : (n == n') = true
        · simp [hn] at h
        · simp [Term.subst, matchPat, hn]
      | ctor _ _ | sym _ | chr _ | recClosed _ | lam _ _ _ => rfl
      | var _ | call _ _ | prim _ _ | app _ _ | letIn _ _ _ | if_ _ _ _
      | match_ _ _ => simp [matchPat] at h

  theorem apart_subst_stable_list (σ : Nat → Term) :
      ∀ {ps : List Pat} {ts : List Term},
        matchPatList ps ts = .apart → matchPatList ps (substList σ ts) = .apart
    | [], [], h => by simp [matchPatList] at h
    | [], _ :: _, _ => rfl
    | _ :: _, [], _ => rfl
    | p :: ps, t :: ts, h => by
      simp only [matchPatList] at h
      have hdisj : matchPat p t = .apart ∨ matchPatList ps ts = .apart := by
        cases hp : matchPat p t <;> cases hps : matchPatList ps ts <;>
          simp [hp, hps] at h <;> simp
      rcases hdisj with hp | hps
      · simp [substList, matchPatList, apart_subst_stable σ hp]
      · simp only [substList, matchPatList, apart_subst_stable_list σ hps]
        exact matchPatList_apart_right (matchPat p (t.subst σ))
end

end Flick.TypeIndex
