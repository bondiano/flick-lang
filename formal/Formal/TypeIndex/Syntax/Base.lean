import Formal.TypeLiterals

/-!
# Syntax, Substitution, α-Equivalence, and Pattern Matching for Type-Level Indices

Models the higher-order static index fragment admitted by `type let`
(`docs/formal/type-level.md`):
- Index kinds (`IndexKind`), separating matchable constructor arrows (`arrow`)
  from applicable function arrows (`fun`).
- De Bruijn index terms (`Term`) with surface binder hints on `lam`, `letIn`,
  and `Pat.var`, so α-equivalence (`AlphaEquiv`) coincides with equality of
  binder-erased terms (`eraseNames_alpha_eq`).
- Parallel de Bruijn renaming and substitution with composition laws
  (`Term.subst_comp`, `subst_liftSubst_envSubst`).
- Ordered three-valued pattern matching (`Matched`, `matchPat`), with stability
  of apartness under arbitrary parallel substitution (`apart_subst_stable`).
-/

namespace Flick.TypeIndex

/-- Kinds of the type-level index calculus (`docs/formal/type-level.md`). -/
inductive IndexKind where
  | type
  | nat
  | int
  | char
  | symbol
  | constraint
  | truth
  | row (k : IndexKind)
  | list (k : IndexKind)
  | tuple (k1 k2 : IndexKind)
  | option (k : IndexKind)
  | named (name : String)
  | app (f a : IndexKind)
  | kvar (name : String)
  /-- Matchable type/index constructor arrow `k -> l`. -/
  | arrow (dom cod : IndexKind)
  /-- Applicable (unmatchable) type-level function arrow `k ~> l`. -/
  | fun (dom cod : IndexKind)
  deriving DecidableEq, Repr

/-- Constructor tags erased of kind parameters, as matched by patterns. -/
inductive CtorTag where
  | zero
  | succ
  | nil
  | cons
  | pair
  | some
  | none
  | yes
  | no
  | named (name : String)
  deriving DecidableEq, Repr

/-- Rigid index and type constructors, carrying built-in kind instantiations. -/
inductive Ctor where
  | zero
  | succ
  | nil (elem : IndexKind)
  | cons (elem : IndexKind)
  | pair (left right : IndexKind)
  | some (elem : IndexKind)
  | none (elem : IndexKind)
  | yes
  | no
  | named (name : String)
  deriving DecidableEq, Repr

/-- Underlying constructor tag of `c`. -/
def Ctor.tag : Ctor → CtorTag
  | .zero => .zero
  | .succ => .succ
  | .nil _ => .nil
  | .cons _ => .cons
  | .pair _ _ => .pair
  | .some _ => .some
  | .none _ => .none
  | .yes => .yes
  | .no => .no
  | .named name => .named name

/-- Patterns of `match`, `fun`, `let`, and `type let` parameters. -/
inductive Pat where
  | any
  | var (hint : String)
  | or (left right : Pat)
  | ctor (tag : CtorTag) (fields : List Pat)
  | sym (s : List Char)
  | chr (c : Char)
  | int (n : Int)
  deriving Repr

mutual
  def patEq : Pat → Pat → Bool
    | .any, p₂ => match p₂ with | .any => true | _ => false
    | .var h₁, p₂ => match p₂ with | .var h₂ => h₁ == h₂ | _ => false
    | .or l₁ r₁, p₂ => match p₂ with | .or l₂ r₂ => patEq l₁ l₂ && patEq r₁ r₂ | _ => false
    | .ctor t₁ fs₁, p₂ => match p₂ with | .ctor t₂ fs₂ => t₁ == t₂ && patListEq fs₁ fs₂ | _ => false
    | .sym s₁, p₂ => match p₂ with | .sym s₂ => s₁ == s₂ | _ => false
    | .chr c₁, p₂ => match p₂ with | .chr c₂ => c₁ == c₂ | _ => false
    | .int n₁, p₂ => match p₂ with | .int n₂ => n₁ == n₂ | _ => false

  def patListEq : List Pat → List Pat → Bool
    | [], ps₂ => match ps₂ with | [] => true | _ => false
    | p₁ :: ps₁, ps₂ => match ps₂ with | p₂ :: ps₂ => patEq p₁ p₂ && patListEq ps₁ ps₂ | _ => false
end

mutual
  theorem patEq_refl (p : Pat) : patEq p p = true := by
    cases p with
    | any => rfl
    | var h => simp [patEq]
    | or l r => simp [patEq, patEq_refl l, patEq_refl r]
    | ctor t fs => simp [patEq, patListEq_refl fs]
    | sym s => simp [patEq]
    | chr c => simp [patEq]
    | int n => simp [patEq]

  theorem patListEq_refl (ps : List Pat) : patListEq ps ps = true := by
    cases ps with
    | nil => rfl
    | cons p ps => simp [patListEq, patEq_refl p, patListEq_refl ps]
end

mutual
  theorem patEq_eq (p₁ p₂ : Pat) (h : patEq p₁ p₂ = true) : p₁ = p₂ := by
    cases p₁ with
    | any => cases p₂ <;> simp [patEq] at h <;> rfl
    | var h₁ => cases p₂ <;> simp [patEq] at h; rw [h]
    | or l₁ r₁ =>
      cases p₂ <;> simp [patEq] at h
      rename_i l₂ r₂
      rw [patEq_eq l₁ l₂ h.1, patEq_eq r₁ r₂ h.2]
    | ctor t₁ fs₁ =>
      cases p₂ <;> simp [patEq] at h
      rename_i t₂ fs₂
      rw [h.1, patListEq_eq fs₁ fs₂ h.2]
    | sym s₁ => cases p₂ <;> simp [patEq] at h; rw [h]
    | chr c₁ => cases p₂ <;> simp [patEq] at h; rw [h]
    | int n₁ => cases p₂ <;> simp [patEq] at h; rw [h]

  theorem patListEq_eq (ps₁ ps₂ : List Pat) (h : patListEq ps₁ ps₂ = true) : ps₁ = ps₂ := by
    cases ps₁ with
    | nil => cases ps₂ <;> simp [patListEq] at h <;> rfl
    | cons p₁ r₁ =>
      cases ps₂ <;> simp [patListEq] at h
      rename_i p₂ r₂
      rw [patEq_eq p₁ p₂ h.1, patListEq_eq r₁ r₂ h.2]
end

theorem patEq_iff {p₁ p₂ : Pat} : patEq p₁ p₂ = true ↔ p₁ = p₂ :=
  ⟨patEq_eq p₁ p₂, fun h => h ▸ patEq_refl p₁⟩

instance : DecidableEq Pat := fun p₁ p₂ =>
  if h : patEq p₁ p₂ = true then isTrue (patEq_iff.mp h)
  else isFalse (fun heq => h (patEq_iff.mpr heq))

mutual
  /-- Number of variables bound by `p` (`or` binds none). -/
  def Pat.binds : Pat → Nat
    | .var _ => 1
    | .ctor _ fs => patListBinds fs
    | .any | .or _ _ | .sym _ | .chr _ | .int _ => 0

  def patListBinds : List Pat → Nat
    | [] => 0
    | p :: ps => p.binds + patListBinds ps
end

/-- Core-library type-level primitives on symbols, closed structural records, and numbers. -/
inductive PrimOp where
  | symbolUncons
  | symbolCons
  | symbolAppend
  | rowLabels
  | rowHasKey
  | rowLookup
  | rowMapTypes
  | natSub
  | intDiv
  deriving DecidableEq, Repr

/-- Required argument count before a primitive call reduces. -/
def PrimOp.arity : PrimOp → Nat
  | .symbolUncons => 1
  | .symbolCons => 2
  | .symbolAppend => 2
  | .rowLabels => 1
  | .rowHasKey => 2
  | .rowLookup => 2
  | .rowMapTypes => 2
  | .natSub => 2
  | .intDiv => 2

/-- Checked type-level expressions using de Bruijn indices (`0` innermost). -/
inductive Term where
  | var (i : Nat)
  | ctor (c : Ctor) (args : List Term)
  | call (name : String) (args : List Term)
  | prim (op : PrimOp) (args : List Term)
  | lam (hint : String) (dom : IndexKind) (body : Term)
  | app (fn arg : Term)
  | letIn (hint : String) (val body : Term)
  | if_ (cond yes no : Term)
  | match_ (scrut : Term) (arms : List (Pat × Term))
  | sym (s : List Char)
  | chr (c : Char)
  | int (n : Int)
  | recClosed (fields : List (String × Term))
  deriving Repr

mutual
  def termEq : Term → Term → Bool
    | .var i₁, t₂ => match t₂ with | .var i₂ => i₁ == i₂ | _ => false
    | .ctor c₁ a₁, t₂ => match t₂ with | .ctor c₂ a₂ => c₁ == c₂ && termListEq a₁ a₂ | _ => false
    | .call n₁ a₁, t₂ => match t₂ with | .call n₂ a₂ => n₁ == n₂ && termListEq a₁ a₂ | _ => false
    | .prim o₁ a₁, t₂ => match t₂ with | .prim o₂ a₂ => o₁ == o₂ && termListEq a₁ a₂ | _ => false
    | .lam h₁ d₁ b₁, t₂ =>
      match t₂ with | .lam h₂ d₂ b₂ => h₁ == h₂ && d₁ == d₂ && termEq b₁ b₂ | _ => false
    | .app f₁ a₁, t₂ => match t₂ with | .app f₂ a₂ => termEq f₁ f₂ && termEq a₁ a₂ | _ => false
    | .letIn h₁ v₁ b₁, t₂ =>
      match t₂ with | .letIn h₂ v₂ b₂ => h₁ == h₂ && termEq v₁ v₂ && termEq b₁ b₂ | _ => false
    | .if_ c₁ y₁ n₁, t₂ =>
      match t₂ with | .if_ c₂ y₂ n₂ => termEq c₁ c₂ && termEq y₁ y₂ && termEq n₁ n₂ | _ => false
    | .match_ s₁ arms₁, t₂ =>
      match t₂ with | .match_ s₂ arms₂ => termEq s₁ s₂ && armsEq arms₁ arms₂ | _ => false
    | .sym s₁, t₂ => match t₂ with | .sym s₂ => s₁ == s₂ | _ => false
    | .chr c₁, t₂ => match t₂ with | .chr c₂ => c₁ == c₂ | _ => false
    | .int n₁, t₂ => match t₂ with | .int n₂ => n₁ == n₂ | _ => false
    | .recClosed fs₁, t₂ => match t₂ with | .recClosed fs₂ => fieldsEq fs₁ fs₂ | _ => false
  termination_by structural t₁ => t₁

  def termListEq : List Term → List Term → Bool
    | [], ts₂ => match ts₂ with | [] => true | _ => false
    | t₁ :: ts₁, ts₂ => match ts₂ with | t₂ :: ts₂ => termEq t₁ t₂ && termListEq ts₁ ts₂ | _ => false
  termination_by structural ts₁ => ts₁

  def armsEq : List (Pat × Term) → List (Pat × Term) → Bool
    | [], a₂ => match a₂ with | [] => true | _ => false
    | (p₁, b₁) :: r₁, a₂ =>
      match a₂ with | (p₂, b₂) :: r₂ => patEq p₁ p₂ && termEq b₁ b₂ && armsEq r₁ r₂ | _ => false
  termination_by structural a₁ => a₁

  def fieldsEq : List (String × Term) → List (String × Term) → Bool
    | [], f₂ => match f₂ with | [] => true | _ => false
    | (l₁, t₁) :: r₁, f₂ =>
      match f₂ with | (l₂, t₂) :: r₂ => l₁ == l₂ && termEq t₁ t₂ && fieldsEq r₁ r₂ | _ => false
  termination_by structural f₁ => f₁
end

mutual
  theorem termEq_refl (t : Term) : termEq t t = true := by
    cases t with
    | var i => simp [termEq]
    | ctor c args => simp [termEq, termListEq_refl args]
    | call n args => simp [termEq, termListEq_refl args]
    | prim o args => simp [termEq, termListEq_refl args]
    | lam h d b => simp [termEq, termEq_refl b]
    | app f a => simp [termEq, termEq_refl f, termEq_refl a]
    | letIn h v b => simp [termEq, termEq_refl v, termEq_refl b]
    | if_ c y n => simp [termEq, termEq_refl c, termEq_refl y, termEq_refl n]
    | match_ s arms => simp [termEq, termEq_refl s, armsEq_refl arms]
    | sym s => simp [termEq]
    | chr c => simp [termEq]
    | int n => simp [termEq]
    | recClosed fs => simp [termEq, fieldsEq_refl fs]

  theorem termListEq_refl (ts : List Term) : termListEq ts ts = true := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [termListEq, termEq_refl t, termListEq_refl ts]

  theorem armsEq_refl (arms : List (Pat × Term)) : armsEq arms arms = true := by
    cases arms with
    | nil => rfl
    | cons a r =>
      obtain ⟨p, b⟩ := a
      simp [armsEq, patEq_refl p, termEq_refl b, armsEq_refl r]

  theorem fieldsEq_refl (fs : List (String × Term)) : fieldsEq fs fs = true := by
    cases fs with
    | nil => rfl
    | cons f r =>
      obtain ⟨l, t⟩ := f
      simp [fieldsEq, termEq_refl t, fieldsEq_refl r]
end

mutual
  theorem termEq_eq (t₁ t₂ : Term) (h : termEq t₁ t₂ = true) : t₁ = t₂ := by
    cases t₁ with
    | var i₁ => cases t₂ <;> simp [termEq] at h; rw [h]
    | ctor c₁ a₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i c₂ a₂
      rw [h.1, termListEq_eq a₁ a₂ h.2]
    | call n₁ a₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i n₂ a₂
      rw [h.1, termListEq_eq a₁ a₂ h.2]
    | prim o₁ a₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i o₂ a₂
      rw [h.1, termListEq_eq a₁ a₂ h.2]
    | lam h₁ d₁ b₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i h₂ d₂ b₂
      rw [h.1.1, h.1.2, termEq_eq b₁ b₂ h.2]
    | app f₁ a₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i f₂ a₂
      rw [termEq_eq f₁ f₂ h.1, termEq_eq a₁ a₂ h.2]
    | letIn h₁ v₁ b₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i h₂ v₂ b₂
      rw [h.1.1, termEq_eq v₁ v₂ h.1.2, termEq_eq b₁ b₂ h.2]
    | if_ c₁ y₁ n₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i c₂ y₂ n₂
      rw [termEq_eq c₁ c₂ h.1.1, termEq_eq y₁ y₂ h.1.2, termEq_eq n₁ n₂ h.2]
    | match_ s₁ arms₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i s₂ arms₂
      rw [termEq_eq s₁ s₂ h.1, armsEq_eq arms₁ arms₂ h.2]
    | sym s₁ => cases t₂ <;> simp [termEq] at h; rw [h]
    | chr c₁ => cases t₂ <;> simp [termEq] at h; rw [h]
    | int n₁ => cases t₂ <;> simp [termEq] at h; rw [h]
    | recClosed fs₁ =>
      cases t₂ <;> simp [termEq] at h
      rename_i fs₂
      rw [fieldsEq_eq fs₁ fs₂ h]
  termination_by structural t₁

  theorem termListEq_eq (ts₁ ts₂ : List Term) (h : termListEq ts₁ ts₂ = true) : ts₁ = ts₂ := by
    cases ts₁ with
    | nil => cases ts₂ <;> simp [termListEq] at h <;> rfl
    | cons t₁ r₁ =>
      cases ts₂ <;> simp [termListEq] at h
      rename_i t₂ r₂
      rw [termEq_eq t₁ t₂ h.1, termListEq_eq r₁ r₂ h.2]
  termination_by structural ts₁

  theorem armsEq_eq (a₁ a₂ : List (Pat × Term)) (h : armsEq a₁ a₂ = true) : a₁ = a₂ := by
    cases a₁ with
    | nil => cases a₂ <;> simp [armsEq] at h <;> rfl
    | cons x₁ r₁ =>
      obtain ⟨p₁, b₁⟩ := x₁
      cases a₂ with
      | nil => simp [armsEq] at h
      | cons x₂ r₂ =>
        obtain ⟨p₂, b₂⟩ := x₂
        simp only [armsEq, Bool.and_eq_true] at h
        rw [patEq_eq p₁ p₂ h.1.1, termEq_eq b₁ b₂ h.1.2, armsEq_eq r₁ r₂ h.2]
  termination_by structural a₁

  theorem fieldsEq_eq (f₁ f₂ : List (String × Term)) (h : fieldsEq f₁ f₂ = true) : f₁ = f₂ := by
    cases f₁ with
    | nil => cases f₂ <;> simp [fieldsEq] at h <;> rfl
    | cons x₁ r₁ =>
      obtain ⟨l₁, t₁⟩ := x₁
      cases f₂ with
      | nil => simp [fieldsEq] at h
      | cons x₂ r₂ =>
        obtain ⟨l₂, t₂⟩ := x₂
        simp only [fieldsEq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, termEq_eq t₁ t₂ h.1.2, fieldsEq_eq r₁ r₂ h.2]
  termination_by structural f₁
end

theorem termEq_iff {t₁ t₂ : Term} : termEq t₁ t₂ = true ↔ t₁ = t₂ :=
  ⟨termEq_eq t₁ t₂, fun h => by rw [← h]; exact termEq_refl t₁⟩

instance : DecidableEq Term := fun t₁ t₂ =>
  if h : termEq t₁ t₂ = true then isTrue (termEq_iff.mp h)
  else isFalse (fun heq => h (termEq_iff.mpr heq))

/-- Embeds a `Nat` as a `Zero`/`Succ` constructor spine. -/
def ofNat : Nat → Term
  | 0 => .ctor .zero []
  | n + 1 => .ctor .succ [ofNat n]

/-- Extracts a closed `Nat` from a `Zero`/`Succ` constructor spine. -/
def toNat? : Term → Option Nat
  | .ctor .zero [] => some 0
  | .ctor .succ [rest] => (toNat? rest).map (· + 1)
  | _ => none

@[simp] theorem toNat?_ofNat (n : Nat) : toNat? (ofNat n) = some n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [ofNat, toNat?, ih]

/-- Embeds a list of index terms at element kind `k`. -/
def ofList (k : IndexKind) : List Term → Term
  | [] => .ctor (.nil k) []
  | x :: xs => .ctor (.cons k) [x, ofList k xs]


end Flick.TypeIndex
