import Formal.TypeIndex.Reduce.Prims

namespace Flick.TypeIndex

private theorem eraseNames_ofNat : ∀ n : Nat, eraseNames (ofNat n) = ofNat n
  | 0 => rfl
  | n + 1 => by simp [ofNat, eraseNames, eraseNamesList, eraseNames_ofNat n]

private theorem eraseNames_ofList_sym (k : IndexKind) :
    ∀ fs : List (String × Term),
      eraseNames (ofList k (fs.map fun (l, _) => Term.sym l.toList)) =
        ofList k (fs.map fun (l, _) => Term.sym l.toList)
  | [] => rfl
  | (l, _) :: rest => by
    simp [ofList, eraseNames, eraseNamesList, eraseNames_ofList_sym k rest]

private theorem any_eraseNamesFields (k : List Char) :
    ∀ fs : List (String × Term),
      (eraseNamesFields fs).any (fun (l, _) => l == String.ofList k) =
        fs.any (fun (l, _) => l == String.ofList k)
  | [] => rfl
  | (l, _) :: rest => by
    simp [eraseNamesFields, List.any, any_eraseNamesFields k rest]

private theorem find_eraseNamesFields (k : List Char) :
    ∀ fs : List (String × Term),
      (eraseNamesFields fs).find? (fun (l, _) => l == String.ofList k) =
        (fs.find? (fun (l, _) => l == String.ofList k)).map (fun (l, ft) => (l, eraseNames ft))
  | [] => rfl
  | (l, ft) :: rest => by
    simp only [eraseNamesFields, List.find?]
    split
    · rfl
    · exact find_eraseNamesFields k rest

private theorem mapTypes_eraseNamesFields (tf : Term) :
    ∀ fs : List (String × Term),
      (eraseNamesFields fs).map (fun (l, ft) => (l, Term.app (eraseNames tf) ft)) =
        eraseNamesFields (fs.map (fun (l, ft) => (l, Term.app tf ft)))
  | [] => rfl
  | (l, ft) :: rest => by
    simp [eraseNamesFields, eraseNames, mapTypes_eraseNamesFields tf rest]

private theorem map_ite_stuck_domain (b : Bool) :
    PrimStepRes.map eraseNames (if b then PrimStepRes.stuck else PrimStepRes.domainErr) =
      (if b then PrimStepRes.stuck else PrimStepRes.domainErr) := by
  cases b <;> rfl

theorem evalPrimStep_eraseNames (op : PrimOp) (args : List Term) :
    evalPrimStep op (eraseNamesList args) = (evalPrimStep op args).map eraseNames := by
  cases op with
  | symbolUncons =>
    cases args with
    | nil => rfl
    | cons t1 rest1 =>
      cases rest1 with
      | cons _ _ => rfl
      | nil =>
        cases t1 with
        | sym s =>
          simp only [eraseNamesList, eraseNames, evalPrimStep]
          cases Flick.TypeLiterals.uncons s with
          | none => rfl
          | some pair =>
            obtain ⟨c, tl⟩ := pair
            rfl
        | _ =>
          simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
  | symbolCons =>
    cases args with
    | nil => rfl
    | cons t1 rest1 =>
      cases rest1 with
      | nil => rfl
      | cons t2 rest2 =>
        cases rest2 with
        | cons _ _ => rfl
        | nil =>
          cases t1 with
          | chr c =>
            cases t2 with
            | sym s => rfl
            | _ =>
              simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
          | _ =>
            simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
  | symbolAppend =>
    cases args with
    | nil => rfl
    | cons t1 rest1 =>
      cases rest1 with
      | nil => rfl
      | cons t2 rest2 =>
        cases rest2 with
        | cons _ _ => rfl
        | nil =>
          cases t1 with
          | sym a =>
            cases t2 with
            | sym b => rfl
            | _ =>
              simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
          | _ =>
            simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
  | rowLabels =>
    cases args with
    | nil => rfl
    | cons t1 rest1 =>
      cases rest1 with
      | cons _ _ => rfl
      | nil =>
        cases t1 with
        | recClosed fs =>
          simp only [eraseNamesList, eraseNames, evalPrimStep, PrimStepRes.map,
            ← eraseNames_canonicalFields]
          have hmap :
              ((eraseNamesFields (canonicalFields fs)).map fun (l, _) => Term.sym l.toList) =
                ((canonicalFields fs).map fun (l, _) => Term.sym l.toList) := by
            induction canonicalFields fs with
            | nil => rfl
            | cons hd tl ih =>
              obtain ⟨l, _⟩ := hd
              simp [eraseNamesFields, ih]
          rw [hmap, eraseNames_ofList_sym]
        | _ =>
          simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
  | rowHasKey =>
    cases args with
    | nil => rfl
    | cons tk rest1 =>
      cases rest1 with
      | nil => rfl
      | cons tr rest2 =>
        cases rest2 with
        | cons _ _ => rfl
        | nil =>
          cases tk with
          | sym k =>
            cases tr with
            | recClosed fs =>
              simp only [eraseNamesList, eraseNames, evalPrimStep, ← eraseNames_canonicalFields,
                any_eraseNamesFields]
              split <;> rfl
            | _ =>
              simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
          | _ =>
            simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
  | rowLookup =>
    cases args with
    | nil => rfl
    | cons tk rest1 =>
      cases rest1 with
      | nil => rfl
      | cons tr rest2 =>
        cases rest2 with
        | cons _ _ => rfl
        | nil =>
          cases tk with
          | sym k =>
            cases tr with
            | recClosed fs =>
              simp only [eraseNamesList, eraseNames, evalPrimStep, ← eraseNames_canonicalFields,
                find_eraseNamesFields]
              cases List.find? (fun (l, _) => l == String.ofList k) (canonicalFields fs) with
              | none => rfl
              | some pair =>
                obtain ⟨l, ft⟩ := pair
                rfl
            | _ =>
              simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
          | _ =>
            simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
  | rowMapTypes =>
    cases args with
    | nil => rfl
    | cons tf rest1 =>
      cases rest1 with
      | nil => rfl
      | cons tr rest2 =>
        cases rest2 with
        | cons _ _ => rfl
        | nil =>
          cases tr with
          | recClosed fs =>
            simp only [eraseNamesList, eraseNames, evalPrimStep, PrimStepRes.map,
              ← eraseNames_canonicalFields, mapTypes_eraseNamesFields]
          | _ =>
            simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
  | natSub =>
    cases args with
    | nil => rfl
    | cons t1 rest1 =>
      cases rest1 with
      | nil => rfl
      | cons t2 rest2 =>
        cases rest2 with
        | cons _ _ => rfl
        | nil =>
          simp only [eraseNamesList, evalPrimStep, eraseNames_toNat?, eraseNames_isNatWaiting]
          cases toNat? t1 <;> cases toNat? t2 <;>
            simp only [map_ite_stuck_domain]
          rename_i a b
          cases Flick.TypeLiterals.natSub a b with
          | none => rfl
          | some c => simp [PrimStepRes.map, eraseNames_ofNat]
  | intDiv =>
    cases args with
    | nil => rfl
    | cons t1 rest1 =>
      cases rest1 with
      | nil => rfl
      | cons t2 rest2 =>
        cases rest2 with
        | cons _ _ => rfl
        | nil =>
          cases t1 with
          | int a =>
            cases t2 with
            | int b =>
              simp only [eraseNamesList, eraseNames, evalPrimStep]
              cases Flick.TypeLiterals.divRem a b with
              | none => rfl
              | some qr =>
                obtain ⟨q, _⟩ := qr
                dsimp only
                cases Flick.TypeLiterals.exact q <;> rfl
            | _ =>
              simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]
          | _ =>
            simp [eraseNamesList, eraseNames, evalPrimStep, isNeutralHead, PrimStepRes.map]


end Flick.TypeIndex
