import Formal.TypeIndex.Positivity.Strict

namespace Flick.TypeIndex

/-- Direct dependency test: does `d` mention `.named target` in any constructor field? -/
def declMentions (d : KindDecl) (target : String) : Bool :=
  d.ctors.any fun (_, fs) => fs.any (mentionsKind (· == .named target))

/-- Bounded reachability in the declaration reference graph (`fuel` steps, `≥ 1`). -/
def reachesIn (decls : List KindDecl) : Nat → String → String → Bool
  | 0, _, _ => false
  | n + 1, src, dst =>
    match decls.find? (fun d => d.name == src) with
    | none => false
    | some d =>
      declMentions d dst ||
        decls.any (fun mid => declMentions d mid.name && reachesIn decls n mid.name dst)

/-- Mutual recursion group predicate for `root` in `decls`. -/
def inRecGroup (decls : List KindDecl) (root : String) : IndexKind → Bool
  | .named candidate =>
    reachesIn decls (decls.length + 1) root candidate &&
      reachesIn decls (decls.length + 1) candidate root
  | _ => false

/-- Looks up parameter `idx` of container `cname` in a positivity flag table. -/
def lookupPosFlag (table : List (String × List Bool)) (cname : String) (idx : Nat) : Bool :=
  match table.find? (fun e => e.1 == cname) with
  | some (_, flags) => flags[idx]?.getD false
  | none => false

/-- Checks whether parameter `paramName` is strictly positive across all fields of `d`. -/
def paramOkInDecl (table : List (String × List Bool)) (d : KindDecl) (paramName : String) : Bool :=
  d.ctors.all fun (_, fs) =>
    fs.all (strictlyPos (lookupPosFlag table) (· == .kvar paramName))

/-- One monotone refinement pass over the parameter positivity table. -/
def refinePosStep (decls : List KindDecl) (table : List (String × List Bool)) :
    List (String × List Bool) :=
  decls.map fun d =>
    let curFlags := match table.find? (fun e => e.1 == d.name) with
      | some (_, fs) => fs
      | none => List.replicate d.params.length true
    let nextFlags := (d.params.zip curFlags).map fun (p, flag) =>
      flag && paramOkInDecl table d p
    (d.name, nextFlags)

/-- Computes parameter positivity flags by iterating `refinePosStep`. -/
def inferParamPos (decls : List KindDecl) : List (String × List Bool) :=
  let init := decls.map fun d => (d.name, List.replicate d.params.length true)
  let totalParams := decls.foldl (fun acc d => acc + d.params.length) 0
  Nat.repeat (refinePosStep decls) (totalParams + 1) init

/-- Verifies that every `true` flag in `table` is genuinely strictly positive in its declaration. -/
def posTableValid (decls : List KindDecl) (table : List (String × List Bool)) : Bool :=
  decls.all fun d =>
    (List.range d.params.length).all fun idx =>
      match d.params[idx]? with
      | some p => !lookupPosFlag table d.name idx || paramOkInDecl table d p
      | none => true

/-- Decidable strict-positivity checker for a sequence of `kind` declarations. -/
def checkKindDecls (decls : List KindDecl) : Bool :=
  let table := inferParamPos decls
  posTableValid decls table &&
    decls.all fun d =>
      d.ctors.all fun (_, fs) =>
        fs.all (strictlyPos (lookupPosFlag table) (inRecGroup decls d.name))

/-- **Soundness of strict-positivity checking (`checkKindDecls_sound`)**:
if `checkKindDecls decls = true`, then for every declaration `d ∈ decls`:
1. Every parameter position `idx` marked positive in `inferParamPos decls`
   occurs only strictly positively across all constructor fields of `d`; and
2. Every constructor field of `d` uses `d`'s mutual recursion group only strictly
   positively (`StrictlyPos`). -/
theorem checkKindDecls_sound {decls : List KindDecl} (h : checkKindDecls decls = true) :
    let table := inferParamPos decls
    (∀ d ∈ decls, ∀ idx p, d.params[idx]? = some p →
      lookupPosFlag table d.name idx = true →
      ∀ cname fs, (cname, fs) ∈ d.ctors → ∀ f ∈ fs,
        StrictlyPos (lookupPosFlag table) (fun x => (x == .kvar p) = true) f) ∧
    (∀ d ∈ decls, ∀ cname fs, (cname, fs) ∈ d.ctors → ∀ f ∈ fs,
      StrictlyPos (lookupPosFlag table) (fun x => inRecGroup decls d.name x = true) f) := by
  simp only [checkKindDecls, Bool.and_eq_true] at h
  obtain ⟨htab, hrec⟩ := h
  refine ⟨?_, ?_⟩
  · intro d hd idx p hp hflag cname fs hctor f hf
    simp only [posTableValid, List.all_eq_true] at htab
    have hlt : idx < d.params.length :=
      if hlt : idx < d.params.length then hlt
      else False.elim (by
        have hnone : d.params[idx]? = none := List.getElem?_eq_none (by omega)
        rw [hp] at hnone
        cases hnone)
    have hidx := htab d hd idx (List.mem_range.mpr hlt)
    simp only [hp, hflag, Bool.not_true, Bool.false_or, paramOkInDecl, List.all_eq_true] at hidx
    have hsp := hidx (cname, fs) hctor f hf
    exact strictlyPos_sound _ _ f hsp
  · intro d hd cname fs hctor f hf
    simp only [List.all_eq_true] at hrec
    have hsp := hrec d hd (cname, fs) hctor f hf
    exact strictlyPos_sound _ _ f hsp

/-! ## Structural Recursion Admission and Descent (`admitsRec_sound`) -/

/-- Structural descent provenance tag of a local binder (`flick-model/src/type_let/admit.rs`). -/
inductive SizeTag where
  | param
  | below
  | itself
  | unknown
  deriving DecidableEq, Repr

/-- Tags assigned to outer-to-inner bindings of `p` when matching a scrutinee with `scrutTag`. -/
def patBindTags (scrutTag : SizeTag) : Pat → List SizeTag
  | .var _ => [scrutTag]
  | .ctor _ fs =>
    let subTag := match scrutTag with
      | .param | .below => .below
      | _ => .unknown
    List.replicate (patListBinds fs) subTag
  | .any | .or _ _ | .sym _ | .chr _ | .int _ => []

@[simp] theorem patBindTags_length (scrutTag : SizeTag) (p : Pat) :
    (patBindTags scrutTag p).length = p.binds := by
  cases p <;> simp [patBindTags, Pat.binds]

/-- Tags assigned to an arm of `match (Symbol.Uncons x)` when `x` has `scrutTag`. -/
def unconsArmTags (scrutTag : SizeTag) (p : Pat) : List SizeTag :=
  let canDescend := scrutTag == .param || scrutTag == .below
  if canDescend then
    match p with
    | .ctor .some [.ctor .pair [.var _, .var _]] => [.unknown, .below]
    | .ctor .some [.ctor .pair [.any, .var _]] => [.below]
    | _ => List.replicate p.binds .unknown
  else
    List.replicate p.binds .unknown

theorem unconsArmTags_length (scrutTag : SizeTag) (p : Pat) :
    (unconsArmTags scrutTag p).length = p.binds := by
  simp only [unconsArmTags]
  split
  · cases p with
    | ctor tag fs =>
      cases tag <;> simp [Pat.binds]
      cases fs with
      | nil => rfl
      | cons f1 r1 =>
        cases r1 with
        | cons _ _ => simp [patListBinds]
        | nil =>
          cases f1 with
          | ctor tag2 fs2 =>
            cases tag2 <;> simp [Pat.binds, patListBinds]
            cases fs2 with
            | nil => rfl
            | cons q1 qr1 =>
              cases qr1 with
              | nil => simp [patListBinds]
              | cons q2 qr2 =>
                cases qr2 with
                | cons _ _ => simp [patListBinds]
                | nil =>
                  cases q1 <;> cases q2 <;> simp [Pat.binds, patListBinds]
          | _ => simp [Pat.binds, patListBinds]
    | _ => simp [Pat.binds]
  · simp

/-- Whether `args[paramIdx]?` is a de Bruijn variable tagged `.below` in `tags`. -/
def isBelowVar (tags : List SizeTag) (args : List Term) (paramIdx : Nat) : Bool :=
  match args[paramIdx]? with
  | some (.var i) => tags[i]? == some .below
  | _ => false

/-- Tag inferred for the bound value of `let x = val in ...`. -/
def letValTag (selfName : String) (tags : List SizeTag) : Term → SizeTag
  | .var i => tags[i]?.getD .unknown
  | .call name [] => if name == selfName then .itself else .unknown
  | _ => .unknown

mutual
  /-- Checks structural recursion of `selfName` (at `arity` and decreasing parameter
  `paramIdx`) on `t` when applied to `pending` outer arguments. -/
  def admitsExpr (selfName : String) (arity paramIdx : Nat)
      (tags : List SizeTag) (pending : List Term) : Term → Bool
    | .var i =>
      if tags[i]? == some .itself then
        pending.length == arity && isBelowVar tags pending paramIdx
      else
        true
    | .ctor _ args => admitsList selfName arity paramIdx tags args
    | .call name args =>
      let fullArgs := args ++ pending
      let selfOk :=
        if name == selfName then
          fullArgs.length == arity && isBelowVar tags fullArgs paramIdx
        else
          true
      selfOk && admitsList selfName arity paramIdx tags args
    | .prim _ args => admitsList selfName arity paramIdx tags args
    | .lam _ _ body =>
      pending.isEmpty && admitsExpr selfName arity paramIdx (.unknown :: tags) [] body
    | .app fn arg =>
      admitsExpr selfName arity paramIdx tags [] arg &&
        admitsExpr selfName arity paramIdx tags (arg :: pending) fn
    | .letIn _ val body =>
      let valOk :=
        match val with
        | .call name [] => if name == selfName then true else admitsExpr selfName arity paramIdx tags [] val
        | _ => admitsExpr selfName arity paramIdx tags [] val
      let vTag := letValTag selfName tags val
      pending.isEmpty && valOk &&
        admitsExpr selfName arity paramIdx (vTag :: tags) [] body
    | .if_ c y n =>
      pending.isEmpty &&
        admitsExpr selfName arity paramIdx tags [] c &&
        admitsExpr selfName arity paramIdx tags [] y &&
        admitsExpr selfName arity paramIdx tags [] n
    | .match_ scrut arms =>
      let scrutTag :=
        match scrut with
        | .var i => tags[i]?.getD .unknown
        | _ => .unknown
      let isUncons :=
        match scrut with
        | .prim .symbolUncons [.var i] => tags[i]?.getD .unknown
        | _ => .unknown
      pending.isEmpty &&
        admitsExpr selfName arity paramIdx tags [] scrut &&
        admitsArms selfName arity paramIdx tags scrutTag isUncons arms
    | .sym _ | .chr _ | .int _ => true
    | .recClosed fs => admitsFields selfName arity paramIdx tags fs

  def admitsList (selfName : String) (arity paramIdx : Nat)
      (tags : List SizeTag) : List Term → Bool
    | [] => true
    | t :: ts =>
      admitsExpr selfName arity paramIdx tags [] t &&
        admitsList selfName arity paramIdx tags ts

  def admitsArms (selfName : String) (arity paramIdx : Nat)
      (tags : List SizeTag) (scrutTag unconsTag : SizeTag) : List (Pat × Term) → Bool
    | [] => true
    | (p, b) :: rest =>
      let bTags :=
        if unconsTag == .param || unconsTag == .below then
          unconsArmTags unconsTag p
        else
          patBindTags scrutTag p
      admitsExpr selfName arity paramIdx (bTags.reverse ++ tags) [] b &&
        admitsArms selfName arity paramIdx tags scrutTag unconsTag rest

  def admitsFields (selfName : String) (arity paramIdx : Nat)
      (tags : List SizeTag) : List (String × Term) → Bool
    | [] => true
    | (_, t) :: rest =>
      admitsExpr selfName arity paramIdx tags [] t &&
        admitsFields selfName arity paramIdx tags rest
end

/-- Initial outer-to-inner parameter tag environment with `paramIdx` marked `.param`. -/
def initParamTags (arity paramIdx : Nat) : List SizeTag :=
  (List.range arity).map fun idx => if idx == paramIdx then .param else .unknown

/-- Checks whether `body` is structurally recursive on parameter `paramIdx < arity`. -/
def admitsRecOn (selfName : String) (arity paramIdx : Nat) (body : Term) : Bool :=
  paramIdx < arity && 0 < arity &&
    admitsExpr selfName arity paramIdx (initParamTags arity paramIdx).reverse [] body

/-- Checks whether `body` is structurally recursive on at least one parameter `< arity`. -/
def admitsRec (selfName : String) (arity : Nat) (body : Term) : Bool :=
  (List.range arity).any fun paramIdx => admitsRecOn selfName arity paramIdx body

/-- Semantic soundness invariant relating `tags` to closed runtime values `vals`
relative to the initial recursive parameter value `paramVal`. -/
structure EnvSound (paramVal : Term) (tags : List SizeTag) (vals : List Term) : Prop where
  len_eq : tags.length = vals.length
  param_le : ∀ (i : Nat), tags[i]? = some SizeTag.param →
    ∃ v, vals[i]? = some v ∧ termSize v ≤ termSize paramVal
  below_lt : ∀ (i : Nat), tags[i]? = some SizeTag.below →
    ∃ v, vals[i]? = some v ∧ termSize v < termSize paramVal


end Flick.TypeIndex
