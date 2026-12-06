import Formal.TypeIndex.Kinding

/-!
# Higher-Order Index Reduction, Declarative Conversion, and NbE Quotation Bridge

Mechanizes the operational and equational metatheory of the higher-order index
fragment (`docs/formal/type-level.md`):
- Primitive reduction (`evalPrimStep`) over exact 128-bit `TypeLiterals` and
  UTF-16 canonical closed structural records (`canonicalFields`).
- Declarative reduction (`Step`) and equational conversion (`Conv`), with kind
  preservation (`Step.preserves_kind`) under matchability subkinding
  (`Arrow <= Fun`).
- Fuel-bounded NbE / closure-and-thunk evaluator (`Val`, `ThunkVal`, `Neutral`,
  `evalTraced`, `normTraced`) with lazy arguments, single-force ordered
  three-valued matching, and distinct domain and budget stops.
- Quotation bridge (`evalTraced_quote_conv`, `normTraced_conv`,
  `quoteNeutral_isNeutral`) and determinism (`normTraced_fuel_det`,
  `normTraced_alpha_det`).
-/

namespace Flick.TypeIndex

/-! ## Canonical Closed Record Ordering and Primitive Reduction -/

/-- UTF-16 code-unit representation of a Unicode scalar. -/
def charUtf16 (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x10000 then
    [n]
  else
    let u := n - 0x10000
    [0xD800 + u / 1024, 0xDC00 + u % 1024]

/-- UTF-16 code-unit sequence of `s`. -/
def stringUtf16 (s : String) : List Nat :=
  s.toList.foldr (fun c acc => charUtf16 c ++ acc) []

/-- Strict lexicographic comparison on `List Nat`. -/
def lexLtNat : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if y < x then false
    else lexLtNat xs ys

/-- Strict canonical UTF-16 label order (`flick-model/src/type_let/prims.rs`). -/
def utf16Lt (a b : String) : Bool :=
  lexLtNat (stringUtf16 a) (stringUtf16 b)

/-- Inserts `(l, t)` into a UTF-16-ordered field list, replacing any duplicate label. -/
def insertField (entry : String × Term) : List (String × Term) → List (String × Term)
  | [] => [entry]
  | (l', t') :: rest =>
    if entry.1 == l' then
      entry :: rest
    else if utf16Lt entry.1 l' then
      entry :: (l', t') :: rest
    else
      (l', t') :: insertField entry rest

/-- Sorts closed record fields into canonical UTF-16 label order. -/
def canonicalFields : List (String × Term) → List (String × Term)
  | [] => []
  | f :: fs => insertField f (canonicalFields fs)

theorem insertField_preserves_kind {E : Env} {Γ : List IndexKind}
    {l : String} {t : Term} {fs : List (String × Term)}
    (ht : HasKind E Γ t .type) (hfs : HasKindFields E Γ fs) :
    HasKindFields E Γ (insertField (l, t) fs) := by
  induction fs with
  | nil => exact .cons ht .nil
  | cons hd rest ih =>
    obtain ⟨l', t'⟩ := hd
    cases hfs with
    | cons ht' hrest =>
      simp only [insertField]
      split
      · exact .cons ht hrest
      · split
        · exact .cons ht (.cons ht' hrest)
        · exact .cons ht' (ih hrest)

theorem canonicalFields_preserves_kind {E : Env} {Γ : List IndexKind}
    {fs : List (String × Term)} (hfs : HasKindFields E Γ fs) :
    HasKindFields E Γ (canonicalFields fs) := by
  induction fs with
  | nil => exact .nil
  | cons hd rest ih =>
    obtain ⟨l, t⟩ := hd
    cases hfs with
    | cons ht hrest =>
      exact insertField_preserves_kind ht (ih hrest)

theorem findField_preserves_kind {E : Env} {Γ : List IndexKind}
    {fs : List (String × Term)} {pred : String × Term → Bool} {l : String} {t : Term}
    (hfs : HasKindFields E Γ fs)
    (hfind : fs.find? pred = some (l, t)) :
    HasKind E Γ t .type := by
  induction fs with
  | nil => cases hfind
  | cons hd rest ih =>
    obtain ⟨l', t'⟩ := hd
    cases hfs with
    | cons ht' hrest =>
      simp only [List.find?] at hfind
      split at hfind
      · simp only [Option.some.injEq, Prod.mk.injEq] at hfind
        obtain ⟨_, rfl⟩ := hfind
        exact ht'
      · exact ih hrest hfind

theorem mapTypesFields_preserves_kind {E : Env} {Γ : List IndexKind}
    {fn : Term} {fs : List (String × Term)}
    (hfn : HasKind E Γ fn (.fun .type .type))
    (hfs : HasKindFields E Γ fs) :
    HasKindFields E Γ (fs.map fun (l, ft) => (l, .app fn ft)) := by
  induction fs with
  | nil => exact .nil
  | cons hd rest ih =>
    obtain ⟨l, ft⟩ := hd
    cases hfs with
    | cons hft hrest =>
      exact .cons (.app hfn hft) (ih hrest)

theorem eraseNames_insertField (l : String) (t : Term) (fs : List (String × Term)) :
    eraseNamesFields (insertField (l, t) fs) =
      insertField (l, eraseNames t) (eraseNamesFields fs) := by
  induction fs with
  | nil => rfl
  | cons hd rest ih =>
    obtain ⟨l', t'⟩ := hd
    simp only [insertField, eraseNamesFields]
    split
    · rfl
    · split
      · rfl
      · simp [eraseNamesFields, ih]

theorem eraseNames_canonicalFields (fs : List (String × Term)) :
    eraseNamesFields (canonicalFields fs) = canonicalFields (eraseNamesFields fs) := by
  induction fs with
  | nil => rfl
  | cons hd rest ih =>
    obtain ⟨l, t⟩ := hd
    simp [canonicalFields, eraseNamesFields, eraseNames_insertField, ih]

/-- Whether `t` has a neutral/unreduced head rather than a rigid value head. -/
def isNeutralHead : Term → Bool
  | .var _ | .call _ _ | .prim _ _ | .app _ _ | .letIn _ _ _ | .if_ _ _ _ | .match_ _ _ => true
  | _ => false

/-- Whether a `Nat` argument is waiting on a neutral inner spine. -/
def isNatWaiting : Term → Bool
  | .ctor .succ [u] => isNatWaiting u
  | u => isNeutralHead u

@[simp] theorem eraseNames_isNeutralHead (t : Term) :
    isNeutralHead (eraseNames t) = isNeutralHead t := by
  cases t <;> rfl

theorem eraseNames_toNat? : ∀ t : Term, toNat? (eraseNames t) = toNat? t
  | .ctor .zero [] => rfl
  | .ctor .succ [u] => by
    have ih := eraseNames_toNat? u
    simp only [eraseNames, eraseNamesList, toNat?] at ih ⊢
    rw [ih]
  | .ctor .zero (_ :: _) | .ctor .succ [] | .ctor .succ (_ :: _ :: _)
  | .ctor (.nil _) _ | .ctor (.cons _) _ | .ctor (.pair _ _) _
  | .ctor (.some _) _ | .ctor (.none _) _ | .ctor .yes _ | .ctor .no _
  | .ctor (.named _) _
  | .var _ | .call _ _ | .prim _ _ | .lam _ _ _ | .app _ _ | .letIn _ _ _
  | .if_ _ _ _ | .match_ _ _ | .sym _ | .chr _ | .int _ | .recClosed _ => rfl

theorem eraseNames_isNatWaiting : ∀ t : Term, isNatWaiting (eraseNames t) = isNatWaiting t
  | .ctor .succ [u] => by
    simp [eraseNames, eraseNamesList, isNatWaiting, eraseNames_isNatWaiting u]
  | .ctor .succ [] | .ctor .succ (_ :: _ :: _)
  | .ctor .zero _ | .ctor (.nil _) _ | .ctor (.cons _) _ | .ctor (.pair _ _) _
  | .ctor (.some _) _ | .ctor (.none _) _ | .ctor .yes _ | .ctor .no _
  | .ctor (.named _) _
  | .var _ | .call _ _ | .prim _ _ | .lam _ _ _ | .app _ _ | .letIn _ _ _
  | .if_ _ _ _ | .match_ _ _ | .sym _ | .chr _ | .int _ | .recClosed _ => rfl

/-- Result of attempting a saturated primitive step. -/
inductive PrimStepRes where
  | ok (res : Term)
  | stuck
  | domainErr
  deriving DecidableEq, Repr

def PrimStepRes.map (f : Term → Term) : PrimStepRes → PrimStepRes
  | .ok t => .ok (f t)
  | .stuck => .stuck
  | .domainErr => .domainErr

/-- Evaluates a saturated primitive call on evaluated argument terms. -/
def evalPrimStep (op : PrimOp) (args : List Term) : PrimStepRes :=
  match op, args with
  | .symbolUncons, [t] =>
    match t with
    | .sym s =>
      match Flick.TypeLiterals.uncons s with
      | none => .ok (.ctor (.none (.tuple .char .symbol)) [])
      | some (c, rest) =>
        .ok (.ctor (.some (.tuple .char .symbol))
          [.ctor (.pair .char .symbol) [.chr c, .sym rest]])
    | _ => if isNeutralHead t then .stuck else .domainErr
  | .symbolCons, [t1, t2] =>
    match t1, t2 with
    | .chr c, .sym s => .ok (.sym (Flick.TypeLiterals.cons c s))
    | _, _ =>
      if isNeutralHead t1 || (match t1 with | .chr _ => isNeutralHead t2 | _ => false) then
        .stuck
      else
        .domainErr
  | .symbolAppend, [t1, t2] =>
    match t1, t2 with
    | .sym a, .sym b => .ok (.sym (a ++ b))
    | _, _ =>
      if isNeutralHead t1 || (match t1 with | .sym _ => isNeutralHead t2 | _ => false) then
        .stuck
      else
        .domainErr
  | .rowLabels, [t] =>
    match t with
    | .recClosed fs =>
      .ok (ofList .symbol ((canonicalFields fs).map fun (l, _) => .sym l.toList))
    | _ => if isNeutralHead t then .stuck else .domainErr
  | .rowHasKey, [tk, tr] =>
    match tk, tr with
    | .sym k, .recClosed fs =>
      if (canonicalFields fs).any (fun (l, _) => l == String.ofList k) then
        .ok (.ctor .yes [])
      else
        .ok (.ctor .no [])
    | _, _ =>
      if isNeutralHead tk || (match tk with | .sym _ => isNeutralHead tr | _ => false) then
        .stuck
      else
        .domainErr
  | .rowLookup, [tk, tr] =>
    match tk, tr with
    | .sym k, .recClosed fs =>
      match (canonicalFields fs).find? (fun (l, _) => l == String.ofList k) with
      | some (_, ft) => .ok (.ctor (.some .type) [ft])
      | none => .ok (.ctor (.none .type) [])
    | _, _ =>
      if isNeutralHead tk || (match tk with | .sym _ => isNeutralHead tr | _ => false) then
        .stuck
      else
        .domainErr
  | .rowMapTypes, [tf, tr] =>
    match tr with
    | .recClosed fs =>
      .ok (.recClosed ((canonicalFields fs).map fun (l, ft) => (l, .app tf ft)))
    | _ => if isNeutralHead tr then .stuck else .domainErr
  | .natSub, [t1, t2] =>
    match toNat? t1, toNat? t2 with
    | some a, some b =>
      match Flick.TypeLiterals.natSub a b with
      | some c => .ok (ofNat c)
      | none => .domainErr
    | _, _ =>
      if isNatWaiting t1 || isNatWaiting t2 then .stuck else .domainErr
  | .intDiv, [t1, t2] =>
    match t1, t2 with
    | .int a, .int b =>
      match Flick.TypeLiterals.divRem a b with
      | some (q, _) =>
        match Flick.TypeLiterals.exact q with
        | some q' => .ok (.int q')
        | none => .domainErr
      | none => .domainErr
    | _, _ =>
      if isNeutralHead t1 || (match t1 with | .int _ => isNeutralHead t2 | _ => false) then
        .stuck
      else
        .domainErr
  | _, _ => .domainErr

theorem evalPrimStep_preserves_kind {E : Env} {Γ : List IndexKind}
    {op : PrimOp} {args : List Term} {res : Term}
    (hArgs : HasKindList E Γ args op.paramKinds)
    (hEval : evalPrimStep op args = .ok res) :
    HasKind E Γ res op.retKind := by
  cases op with
  | symbolUncons =>
    cases hArgs with
    | @cons _ t1 rest1 _ _ _ hrest1 =>
      cases hrest1 with
      | nil =>
        cases t1 with
        | sym s =>
          simp only [evalPrimStep] at hEval
          cases hu : Flick.TypeLiterals.uncons s with
          | none =>
            simp only [hu, PrimStepRes.ok.injEq] at hEval
            subst hEval
            exact HasKind.ctor (c := .none (.tuple .char .symbol)) (args := [])
              (fks := []) (rk := .option (.tuple .char .symbol)) rfl (Nat.le_refl 0) .nil
          | some pair =>
            obtain ⟨ch, tl⟩ := pair
            simp only [hu, PrimStepRes.ok.injEq] at hEval
            subst hEval
            have hPair : HasKind E Γ (.ctor (.pair .char .symbol) [.chr ch, .sym tl])
                (.tuple .char .symbol) :=
              HasKind.ctor (c := .pair .char .symbol) (args := [.chr ch, .sym tl])
                (fks := [.char, .symbol]) (rk := .tuple .char .symbol)
                rfl (Nat.le_refl 2) (.cons (.chr ch) (.cons (.sym tl) .nil))
            exact HasKind.ctor (c := .some (.tuple .char .symbol))
              (args := [.ctor (.pair .char .symbol) [.chr ch, .sym tl]])
              (fks := [.tuple .char .symbol]) (rk := .option (.tuple .char .symbol))
              rfl (Nat.le_refl 1) (.cons hPair .nil)
        | _ =>
          simp only [evalPrimStep] at hEval
          split at hEval <;> cases hEval
  | symbolCons =>
    cases hArgs with
    | @cons _ t1 rest1 _ _ _ hrest1 =>
      cases hrest1 with
      | @cons _ t2 rest2 _ _ _ hrest2 =>
        cases hrest2 with
        | nil =>
          cases t1 with
          | chr c =>
            cases t2 with
            | sym s =>
              simp only [evalPrimStep, PrimStepRes.ok.injEq] at hEval
              subst hEval
              exact .sym _
            | _ =>
              simp only [evalPrimStep] at hEval
              split at hEval <;> cases hEval
          | _ =>
            simp only [evalPrimStep] at hEval
            split at hEval <;> cases hEval
  | symbolAppend =>
    cases hArgs with
    | @cons _ t1 rest1 _ _ _ hrest1 =>
      cases hrest1 with
      | @cons _ t2 rest2 _ _ _ hrest2 =>
        cases hrest2 with
        | nil =>
          cases t1 with
          | sym a =>
            cases t2 with
            | sym b =>
              simp only [evalPrimStep, PrimStepRes.ok.injEq] at hEval
              subst hEval
              exact .sym _
            | _ =>
              simp only [evalPrimStep] at hEval
              split at hEval <;> cases hEval
          | _ =>
            simp only [evalPrimStep] at hEval
            split at hEval <;> cases hEval
  | rowLabels =>
    cases hArgs with
    | @cons _ t1 rest1 _ _ _ hrest1 =>
      cases hrest1 with
      | nil =>
        cases t1 with
        | recClosed fs =>
          simp only [evalPrimStep, PrimStepRes.ok.injEq] at hEval
          subst hEval
          refine ofList_hasKind ?_
          intro u hu
          obtain ⟨⟨l, _⟩, _, rfl⟩ := List.mem_map.mp hu
          exact .sym _
        | _ =>
          simp only [evalPrimStep] at hEval
          split at hEval <;> cases hEval
  | rowHasKey =>
    cases hArgs with
    | @cons _ tk rest1 _ _ _ hrest1 =>
      cases hrest1 with
      | @cons _ tr rest2 _ _ _ hrest2 =>
        cases hrest2 with
        | nil =>
          cases tk with
          | sym k =>
            cases tr with
            | recClosed fs =>
              simp only [evalPrimStep] at hEval
              split at hEval <;> simp only [PrimStepRes.ok.injEq] at hEval <;> subst hEval
              · exact HasKind.ctor (c := .yes) (args := []) (fks := []) (rk := .truth)
                  rfl (Nat.le_refl 0) .nil
              · exact HasKind.ctor (c := .no) (args := []) (fks := []) (rk := .truth)
                  rfl (Nat.le_refl 0) .nil
            | _ =>
              simp only [evalPrimStep] at hEval
              split at hEval <;> cases hEval
          | _ =>
            simp only [evalPrimStep] at hEval
            split at hEval <;> cases hEval
  | rowLookup =>
    cases hArgs with
    | @cons _ tk rest1 _ _ _ hrest1 =>
      cases hrest1 with
      | @cons _ tr rest2 _ _ htr hrest2 =>
        cases hrest2 with
        | nil =>
          cases tk with
          | sym k =>
            cases tr with
            | recClosed fs =>
              simp only [evalPrimStep] at hEval
              obtain ⟨hfs, _⟩ := HasKind.inv_recClosed htr
              have hcan := canonicalFields_preserves_kind hfs
              cases hfind : List.find? (fun x => x.1 == String.ofList k) (canonicalFields fs) with
              | none =>
                simp only [hfind, PrimStepRes.ok.injEq] at hEval
                subst hEval
                exact HasKind.ctor (c := .none .type) (args := []) (fks := [])
                  (rk := .option .type) rfl (Nat.le_refl 0) .nil
              | some pair =>
                obtain ⟨l, ft⟩ := pair
                simp only [hfind, PrimStepRes.ok.injEq] at hEval
                subst hEval
                have hft := findField_preserves_kind hcan hfind
                exact HasKind.ctor (c := .some .type) (args := [ft]) (fks := [.type])
                  (rk := .option .type) rfl (Nat.le_refl 1) (.cons hft .nil)
            | _ =>
              simp only [evalPrimStep] at hEval
              split at hEval <;> cases hEval
          | _ =>
            simp only [evalPrimStep] at hEval
            split at hEval <;> cases hEval
  | rowMapTypes =>
    cases hArgs with
    | @cons _ tf rest1 _ _ htf hrest1 =>
      cases hrest1 with
      | @cons _ tr rest2 _ _ htr hrest2 =>
        cases hrest2 with
        | nil =>
          cases tr with
          | recClosed fs =>
            simp only [evalPrimStep, PrimStepRes.ok.injEq] at hEval
            subst hEval
            obtain ⟨hfs, _⟩ := HasKind.inv_recClosed htr
            have hcan := canonicalFields_preserves_kind hfs
            exact .recClosed (mapTypesFields_preserves_kind htf hcan)
          | _ =>
            simp only [evalPrimStep] at hEval
            split at hEval <;> cases hEval
  | natSub =>
    cases hArgs with
    | @cons _ t1 rest1 _ _ _ hrest1 =>
      cases hrest1 with
      | @cons _ t2 rest2 _ _ _ hrest2 =>
        cases hrest2 with
        | nil =>
          simp only [evalPrimStep] at hEval
          cases hn1 : toNat? t1 <;> cases hn2 : toNat? t2 <;> simp [hn1, hn2] at hEval
          · split at hEval <;> cases hEval
          · split at hEval <;> cases hEval
          · split at hEval <;> cases hEval
          · rename_i a b
            cases hsub : Flick.TypeLiterals.natSub a b <;> simp [hsub] at hEval
            subst hEval
            exact ofNat_hasKind E Γ _
  | intDiv =>
    cases hArgs with
    | @cons _ t1 rest1 _ _ _ hrest1 =>
      cases hrest1 with
      | @cons _ t2 rest2 _ _ _ hrest2 =>
        cases hrest2 with
        | nil =>
          cases t1 with
          | int a =>
            cases t2 with
            | int b =>
              simp only [evalPrimStep] at hEval
              cases hdiv : Flick.TypeLiterals.divRem a b with
              | none => simp [hdiv] at hEval
              | some qr =>
                simp only [hdiv] at hEval
                cases hex : Flick.TypeLiterals.exact qr.1 with
                | none => simp [hex] at hEval
                | some q' =>
                  simp only [hex, PrimStepRes.ok.injEq] at hEval
                  subst hEval
                  exact .int _
            | _ =>
              simp only [evalPrimStep] at hEval
              split at hEval <;> cases hEval
          | _ =>
            simp only [evalPrimStep] at hEval
            split at hEval <;> cases hEval


end Flick.TypeIndex
